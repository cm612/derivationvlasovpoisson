module

public import RieszChaos.ProofsB.MicLag
public import RieszChaos.Setting.Linearised
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Asymptotics.Defs

/-!
# `eq:lag` under weak time regularity (M4, weak form)

Hypotheses on a time-dependent kernel `p : ℝ → Phase → Phase → ℝ`:

* (i) for each `s ∈ [0,T+1]`, `p s` is differentiable in the phase pair `(z,z')`, and the
  phase gradient is jointly continuous on `[0,T+1] × Phase × Phase`;
* (ii) along independent Vlasov characteristics `Φ`, the map `r ↦ p r (Φ r s z) (Φ r s z')`
  has derivative `D₀ s z z'` at `r = s` within `[0,T+1]`.

No time derivative of `p` itself is assumed.  The proof uses a uniform mean-value estimate
on a small ball in phase space (`mic_mv_hasDerivWithinAt`) for the two curves
`r ↦ (S_{r-s}Z_i, S_{r-s}Z_j)` and `r ↦ (Φ_{r,s} z_i, Φ_{r,s} z_j)`, whose difference has
derivative `(0,Δ_i; 0,Δ_j)` at `r = s`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Asymptotics
open scoped InnerProduct InnerProductSpace

namespace RieszChaos.ProofsB

open RieszChaos

/-- Uniform differentiability along two curves. If `G r` is differentiable for each `r`
and the partial gradient `(r,w) ↦ D_w G r w` is continuous at `(s,w0)` within `I × univ`,
then `r ↦ G r (a r) - G r (b r)` has derivative `D_w G s w0 (a' - b')` at `s` within `I`. -/
lemma mic_mv_hasDerivWithinAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {I : Set ℝ} {s : ℝ} (hs : s ∈ I) {G : ℝ → E → ℝ}
    (hG : ∀ r ∈ I, ∀ w : E, DifferentiableAt ℝ (G r) w) {w0 : E}
    (hcont : ContinuousWithinAt (fun q : ℝ × E => fderiv ℝ (G q.1) q.2) (I ×ˢ univ) (s, w0))
    {a b : ℝ → E} {a' b' : E}
    (ha : HasDerivWithinAt a a' I s) (hb : HasDerivWithinAt b b' I s)
    (ha0 : a s = w0) (hb0 : b s = w0) :
    HasDerivWithinAt (fun r => G r (a r) - G r (b r)) (fderiv ℝ (G s) w0 (a' - b')) I s := by
  obtain ⟨L, hL⟩ : ∃ L : E →L[ℝ] ℝ, L = fderiv ℝ (G s) w0 := ⟨_, rfl⟩
  rw [← hL]
  obtain ⟨d, hd⟩ : ∃ d : E, d = a' - b' := ⟨_, rfl⟩
  rw [← hd]
  have hab : HasDerivWithinAt (fun r => a r - b r) d I s := by
    rw [hd]; exact ha.sub hb
  have hg0 : (fun r => a r - b r - (r - s) • d) =o[𝓝[I] s] (fun r => r - s) := by
    have h := hasDerivWithinAt_iff_isLittleO.mp hab
    simp only [ha0, hb0, sub_self, sub_zero] at h
    exact h
  have hF0 : G s (a s) - G s (b s) = 0 := by rw [ha0, hb0, sub_self]
  refine hasDerivWithinAt_iff_isLittleO.mpr ?_
  simp only [hF0, sub_zero]
  refine isLittleO_iff.mpr fun c hc => ?_
  set K : ℝ := ‖L‖ with hK
  have hK0 : 0 ≤ K := norm_nonneg _
  set η : ℝ := c / (2 * (K + 1)) with hη_def
  have hη : 0 < η := by rw [hη_def]; positivity
  set ε : ℝ := c / (2 * (‖d‖ + η + 1)) with hε_def
  have hε : 0 < ε := by rw [hε_def]; positivity
  have hηc : K * η ≤ c / 2 := by
    rw [hη_def, ← mul_div_assoc, div_le_iff₀ (by positivity)]
    nlinarith
  have hεc : ε * (η + ‖d‖) ≤ c / 2 := by
    rw [hε_def, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith [norm_nonneg d]
  obtain ⟨δ, hδ0, hδ⟩ := Metric.continuousWithinAt_iff.mp hcont ε hε
  have hη_ev := isLittleO_iff.mp hg0 hη
  have hA : ∀ᶠ r in 𝓝[I] s, dist (a r) w0 < δ := by
    have h := Metric.tendsto_nhds.mp ha.continuousWithinAt δ hδ0
    rw [ha0] at h
    exact h
  have hB : ∀ᶠ r in 𝓝[I] s, dist (b r) w0 < δ := by
    have h := Metric.tendsto_nhds.mp hb.continuousWithinAt δ hδ0
    rw [hb0] at h
    exact h
  have hR : ∀ᶠ r in 𝓝[I] s, dist r s < δ := by
    have h := Metric.tendsto_nhds.mp
      ((continuous_id.tendsto s).mono_left (nhdsWithin_le_nhds (s := I))) δ hδ0
    simpa using h
  filter_upwards [hη_ev, hA, hB, hR, self_mem_nhdsWithin] with r hηr hAr hBr hRr hrI
  -- uniform bound on the derivative of `G r` near `w0`
  have hbound : ∀ x ∈ Metric.ball w0 δ, ‖fderiv ℝ (G r) x - L‖ ≤ ε := by
    intro x hx
    have hpair : dist ((r, x) : ℝ × E) (s, w0) < δ := by
      rw [Prod.dist_eq]
      exact max_lt hRr (by simpa [Metric.mem_ball] using hx)
    have h := hδ (show (r, x) ∈ I ×ˢ (univ : Set E) from ⟨hrI, mem_univ _⟩) hpair
    have h' : dist (fderiv ℝ (G r) x) (fderiv ℝ (G s) w0) < ε := h
    rw [hL, ← dist_eq_norm]
    exact h'.le
  have hMV : ‖(G r (a r) - L (a r)) - (G r (b r) - L (b r))‖ ≤ ε * ‖a r - b r‖ :=
    Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
      (f := fun w => G r w - L w) (f' := fun w => fderiv ℝ (G r) w - L)
      (s := Metric.ball w0 δ)
      (fun x _ => ((hG r hrI x).hasFDerivAt.sub L.hasFDerivAt).hasFDerivWithinAt)
      hbound (convex_ball w0 δ)
      (Metric.mem_ball.mpr hBr) (Metric.mem_ball.mpr hAr)
  -- decomposition of the increment
  set g : E := a r - b r - (r - s) • d with hg_def
  have hsplit : G r (a r) - G r (b r) - (r - s) • (L d) =
      ((G r (a r) - L (a r)) - (G r (b r) - L (b r))) + L g := by
    rw [hg_def, map_sub, map_sub, map_smul, smul_eq_mul]
    ring
  have hnorm_ab : ‖a r - b r‖ ≤ (η + ‖d‖) * ‖r - s‖ := by
    have h1 : a r - b r = g + (r - s) • d := by rw [hg_def]; abel
    rw [h1]
    calc ‖g + (r - s) • d‖ ≤ ‖g‖ + ‖(r - s) • d‖ := norm_add_le _ _
      _ = ‖g‖ + ‖r - s‖ * ‖d‖ := by rw [norm_smul, Real.norm_eq_abs, ← Real.norm_eq_abs]
      _ ≤ η * ‖r - s‖ + ‖r - s‖ * ‖d‖ := by
          have := hηr
          rw [hg_def] at this ⊢
          linarith
      _ = (η + ‖d‖) * ‖r - s‖ := by ring
  have hLg : ‖L g‖ ≤ K * (η * ‖r - s‖) :=
    (L.le_opNorm g).trans (mul_le_mul_of_nonneg_left hηr hK0)
  have hM : ‖(G r (a r) - L (a r)) - (G r (b r) - L (b r))‖ ≤ ε * ((η + ‖d‖) * ‖r - s‖) :=
    hMV.trans (mul_le_mul_of_nonneg_left hnorm_ab hε.le)
  rw [hsplit]
  refine (norm_add_le _ _).trans ?_
  have hfin : ε * ((η + ‖d‖) * ‖r - s‖) + K * (η * ‖r - s‖) ≤ c * ‖r - s‖ := by
    have h1 : ε * (η + ‖d‖) * ‖r - s‖ ≤ c / 2 * ‖r - s‖ :=
      mul_le_mul_of_nonneg_right hεc (norm_nonneg _)
    have h2 : K * η * ‖r - s‖ ≤ c / 2 * ‖r - s‖ :=
      mul_le_mul_of_nonneg_right hηc (norm_nonneg _)
    nlinarith
  exact le_trans (add_le_add hM hLg) hfin

/-- Splitting of the joint Fréchet derivative of `q ↦ G q.1 q.2` into the two partial
derivatives at `(zi, zj)`. -/
lemma mic_joint_fderiv_split {G : Phase → Phase → ℝ} {zi zj : Phase}
    (hG : DifferentiableAt ℝ (fun q : Phase × Phase => G q.1 q.2) (zi, zj)) (u v : Phase) :
    fderiv ℝ (fun q : Phase × Phase => G q.1 q.2) (zi, zj) (u, v) =
      fderiv ℝ (fun y : Phase => G y zj) zi u + fderiv ℝ (fun y : Phase => G zi y) zj v := by
  have hc1 : HasFDerivAt (fun y : Phase => ((y, zj) : Phase × Phase))
      ((ContinuousLinearMap.id ℝ Phase).prod 0) zi :=
    (hasFDerivAt_id zi).prodMk (hasFDerivAt_const zj zi)
  have hc2 : HasFDerivAt (fun y : Phase => ((zi, y) : Phase × Phase))
      ((0 : Phase →L[ℝ] Phase).prod (ContinuousLinearMap.id ℝ Phase)) zj :=
    (hasFDerivAt_const zi zj).prodMk (hasFDerivAt_id zj)
  have h1 := hG.hasFDerivAt.comp zi hc1
  have h2 := hG.hasFDerivAt.comp zj hc2
  have e1 : fderiv ℝ (fun y : Phase => G y zj) zi u =
      fderiv ℝ (fun q : Phase × Phase => G q.1 q.2) (zi, zj) (u, 0) := by
    have : (fun y : Phase => G y zj) =
        (fun q : Phase × Phase => G q.1 q.2) ∘ (fun y : Phase => ((y, zj) : Phase × Phase)) :=
      rfl
    rw [this, h1.fderiv]
    simp
  have e2 : fderiv ℝ (fun y : Phase => G zi y) zj v =
      fderiv ℝ (fun q : Phase × Phase => G q.1 q.2) (zi, zj) (0, v) := by
    have : (fun y : Phase => G zi y) =
        (fun q : Phase × Phase => G q.1 q.2) ∘ (fun y : Phase => ((zi, y) : Phase × Phase)) :=
      rfl
    rw [this, h2.fderiv]
    simp
  rw [e1, e2, ← map_add]
  congr 1
  simp

/-- Derivative of one summand `r ↦ p r (S_{r-s}Z_i) (S_{r-s}Z_j)` at `r = s` under the weak
hypotheses (i), (ii). -/
theorem mic_weak_pair_hasDerivWithinAt {α T : ℝ} {f : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} (hframe : IsVlasovFrame α T f Φ) {N : ℕ}
    {S : ℝ → Config N → Config N} (hS : IsRieszParticleFlow α S)
    (p : ℝ → Phase → Phase → ℝ) (D₀ : ℝ → Phase → Phase → ℝ)
    (hdiff : ∀ s ∈ profileTimeInterval T, ∀ w : Phase × Phase,
      DifferentiableAt ℝ (fun q : Phase × Phase => p s q.1 q.2) w)
    (hgrad : ContinuousOn (fun w : ℝ × Phase × Phase =>
        fderiv ℝ (fun q : Phase × Phase => p w.1 q.1 q.2) w.2)
      (profileTimeInterval T ×ˢ (univ : Set (Phase × Phase))))
    (hchar : ∀ s ∈ profileTimeInterval T, ∀ z z' : Phase,
      HasDerivWithinAt (fun r => p r (Φ r s z) (Φ r s z')) (D₀ s z z')
        (profileTimeInterval T) s)
    {s : ℝ} (hs : s ∈ profileTimeInterval T) {Z : Config N} (hZ : IsCollisionFree Z)
    (i j : Fin N) :
    HasDerivWithinAt (fun r => p r (S (r - s) Z i) (S (r - s) Z j))
      (D₀ s (Z i) (Z j) + micForcePair α f p s Z i j) (profileTimeInterval T) s := by
  set I := profileTimeInterval T with hI
  have hf := mic_flow_hasDerivAt hS hZ (α := α) (s := s)
  have hai : HasDerivAt (fun t : ℝ => S (t - s) Z i) (rieszParticleField α Z i) s :=
    (hasDerivAt_pi.mp hf) i
  have haj : HasDerivAt (fun t : ℝ => S (t - s) Z j) (rieszParticleField α Z j) s :=
    (hasDerivAt_pi.mp hf) j
  have ha : HasDerivWithinAt (fun r : ℝ => ((S (r - s) Z i, S (r - s) Z j) : Phase × Phase))
      ((rieszParticleField α Z i, rieszParticleField α Z j) : Phase × Phase) I s :=
    (hai.prodMk haj).hasDerivWithinAt
  have hb1 : HasDerivWithinAt (fun r : ℝ => Φ r s (Z i)) (vlasovField α f s (Z i)) I s := by
    have h := hframe.characteristics.deriv s hs s hs (Z i)
    rwa [hframe.characteristics.identity s hs] at h
  have hb2 : HasDerivWithinAt (fun r : ℝ => Φ r s (Z j)) (vlasovField α f s (Z j)) I s := by
    have h := hframe.characteristics.deriv s hs s hs (Z j)
    rwa [hframe.characteristics.identity s hs] at h
  have hb : HasDerivWithinAt (fun r : ℝ => ((Φ r s (Z i), Φ r s (Z j)) : Phase × Phase))
      ((vlasovField α f s (Z i), vlasovField α f s (Z j)) : Phase × Phase) I s :=
    hb1.prodMk hb2
  have ha0 : (fun r : ℝ => ((S (r - s) Z i, S (r - s) Z j) : Phase × Phase)) s = (Z i, Z j) := by
    simp only [sub_self, hS.zero]
  have hb0 : (fun r : ℝ => ((Φ r s (Z i), Φ r s (Z j)) : Phase × Phase)) s = (Z i, Z j) := by
    simp only [hframe.characteristics.identity s hs]
  have hG : ∀ r ∈ I, ∀ w : Phase × Phase,
      DifferentiableAt ℝ (fun q : Phase × Phase => p r q.1 q.2) w :=
    fun r hr w => hdiff r hr w
  have hcont : ContinuousWithinAt (fun q : ℝ × (Phase × Phase) =>
      fderiv ℝ (fun q' : Phase × Phase => p q.1 q'.1 q'.2) q.2) (I ×ˢ univ) (s, (Z i, Z j)) :=
    hgrad.continuousWithinAt ⟨hs, mem_univ _⟩
  have hmv := mic_mv_hasDerivWithinAt (G := fun r (w : Phase × Phase) => p r w.1 w.2) hs
    hG hcont ha hb ha0 hb0
  have hbG : HasDerivWithinAt (fun r => p r (Φ r s (Z i)) (Φ r s (Z j))) (D₀ s (Z i) (Z j))
      I s := hchar s hs (Z i) (Z j)
  -- the derivative of the difference of the two curves
  have e1 : rieszParticleField α Z i - vlasovField α f s (Z i) =
      (0, rieszAcceleration α Z i - rieszField α f s (position (Z i))) := by
    rw [mic_particleField_split f s Z i, add_sub_cancel_left]
  have e2 : rieszParticleField α Z j - vlasovField α f s (Z j) =
      (0, rieszAcceleration α Z j - rieszField α f s (position (Z j))) := by
    rw [mic_particleField_split f s Z j, add_sub_cancel_left]
  have hd : fderiv ℝ ((fun r (w : Phase × Phase) => p r w.1 w.2) s) (Z i, Z j)
      ((rieszParticleField α Z i, rieszParticleField α Z j) -
        (vlasovField α f s (Z i), vlasovField α f s (Z j))) = micForcePair α f p s Z i j := by
    rw [Prod.mk_sub_mk, e1, e2]
    exact mic_joint_fderiv_split (G := p s) (hdiff s hs (Z i, Z j)) _ _
  have hsum := hmv.add hbG
  rw [hd] at hsum
  convert hsum using 1
  · funext r
    simp only [Pi.add_apply, Pi.sub_apply]
    ring_nf
  · ring


/-- **`eq:lag` under weak time regularity.** For a kernel family satisfying (i) and (ii),
the pair average along the Newton flow is transport differentiable, and at each collision-free
configuration its transport derivative is the free characteristic pair average of `D₀` plus
the velocity-force sum of `eq:lag`. -/
theorem mic_lagWeak_transport {α T : ℝ} {f : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} (hT : 0 < T) (hframe : IsVlasovFrame α T f Φ) {N : ℕ}
    {S : ℝ → Config N → Config N} (hS : IsRieszParticleFlow α S)
    (p : ℝ → Phase → Phase → ℝ) (D₀ : ℝ → Phase → Phase → ℝ)
    (hdiff : ∀ s ∈ profileTimeInterval T, ∀ w : Phase × Phase,
      DifferentiableAt ℝ (fun q : Phase × Phase => p s q.1 q.2) w)
    (hgrad : ContinuousOn (fun w : ℝ × Phase × Phase =>
        fderiv ℝ (fun q : Phase × Phase => p w.1 q.1 q.2) w.2)
      (profileTimeInterval T ×ˢ (univ : Set (Phase × Phase))))
    (hchar : ∀ s ∈ profileTimeInterval T, ∀ z z' : Phase,
      HasDerivWithinAt (fun r => p r (Φ r s z) (Φ r s z')) (D₀ s z z')
        (profileTimeInterval T) s) :
    TransportDifferentiable T S (fun r W => pairKernelAverage (p r) W) ∧
    ∀ {s : ℝ}, s ∈ profileTimeInterval T → ∀ {Z : Config N}, IsCollisionFree Z →
      particleTransportDerivative T S (fun r W => pairKernelAverage (p r) W) s Z =
        pairKernelAverage (D₀ s) Z +
          (N : ℝ)⁻¹ * ∑ i : Fin N, ∑ j : Fin N,
            (if i < j then micForcePair α f p s Z i j else 0) := by
  have hsumD : ∀ s ∈ profileTimeInterval T, ∀ Z : Config N, IsCollisionFree Z →
      HasDerivWithinAt (fun r => pairKernelAverage (p r) (S (r - s) Z))
        (pairKernelAverage (D₀ s) Z +
          (N : ℝ)⁻¹ * ∑ i : Fin N, ∑ j : Fin N,
            (if i < j then micForcePair α f p s Z i j else 0))
        (profileTimeInterval T) s := by
    intro s hs Z hZ
    have hpair : ∀ i j : Fin N, HasDerivWithinAt
        (fun r => if i < j then p r (S (r - s) Z i) (S (r - s) Z j) else 0)
        (if i < j then D₀ s (Z i) (Z j) + micForcePair α f p s Z i j else 0)
        (profileTimeInterval T) s := by
      intro i j
      split_ifs with h
      · exact mic_weak_pair_hasDerivWithinAt hframe hS p D₀ hdiff hgrad hchar hs hZ i j
      · exact hasDerivWithinAt_const _ _ _
    have hsum := (HasDerivWithinAt.fun_sum (u := (Finset.univ : Finset (Fin N)))
      (fun i _ => HasDerivWithinAt.fun_sum (u := (Finset.univ : Finset (Fin N)))
        (fun j _ => hpair i j))).const_mul ((N : ℝ)⁻¹)
    have key : ∀ i j : Fin N,
        (if i < j then D₀ s (Z i) (Z j) + micForcePair α f p s Z i j else 0) =
          (if i < j then D₀ s (Z i) (Z j) else 0) +
            (if i < j then micForcePair α f p s Z i j else 0) := by
      intro i j
      split_ifs <;> simp
    have hval : (N : ℝ)⁻¹ * ∑ i : Fin N, ∑ j : Fin N,
          (if i < j then D₀ s (Z i) (Z j) + micForcePair α f p s Z i j else 0) =
        pairKernelAverage (D₀ s) Z +
          (N : ℝ)⁻¹ * ∑ i : Fin N, ∑ j : Fin N,
            (if i < j then micForcePair α f p s Z i j else 0) := by
      simp only [pairKernelAverage, key, Finset.sum_add_distrib, mul_add]
    exact hsum.congr_deriv hval
  refine ⟨?_, fun {s} hs {Z} hZ => ?_⟩
  · intro s hs Z hZ
    exact (hsumD s hs Z hZ).differentiableWithinAt
  · have hderiv := (hsumD s hs Z hZ).derivWithin
      (uniqueDiffOn_Icc (by linarith [hs.1, hs.2, hT] : (0 : ℝ) < T + 1) s hs)
    unfold particleTransportDerivative
    exact hderiv

end RieszChaos.ProofsB
