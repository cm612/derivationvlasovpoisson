module

public import RieszChaos.Setting.Linearised
public import RieszChaos.Setting.ParticleFlow

/-!
# Characteristic derivative along the particle flow (step 1a of `lemma_backward_error`)

For a collision-free `Z` and the particle flow `S`, the curve `r ↦ Φ_{0,r}(S_{r-s} Z)_i`
has, at `r = s`, the derivative `D(Φ_{0,s})(z_i)(0, δ_i)` with
`δ_i = (Riesz acceleration of i) − E_s(x_i)`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped InnerProduct InnerProductSpace

namespace RieszChaos.Proofs

/-- Chain rule along a curve `c` in the joint variables `(r, y)` of a function `F`. -/
lemma bi_char_comp {F : ℝ × Phase → Phase} {W : Set (ℝ × Phase)} {p : ℝ × Phase}
    {L : ℝ × Phase →L[ℝ] Phase} {I : Set ℝ} {s : ℝ} {c : ℝ → ℝ × Phase} {v : ℝ × Phase}
    (hF : HasFDerivWithinAt F L W p) (hc : HasDerivWithinAt c v I s) (hcs : c s = p)
    (hmap : MapsTo c I W) :
    HasDerivWithinAt (fun r => F (c r)) (L v) I s := by
  have hF' : HasFDerivWithinAt F L W (c s) := by rw [hcs]; exact hF
  exact hF'.comp_hasDerivWithinAt s hc hmap

/-- **Step 1a.** Derivative of `r ↦ Φ_{0,r}(S_{r-s} Z)_i` at `r = s` within `[0,T+1]`. -/
theorem bi_char_deriv {N : ℕ} {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hT : 0 < T) (hΦ : IsVlasovCharacteristicFamily α T f Φ)
    {S : ℝ → Config N → Config N} (hS : IsRieszParticleFlow α S)
    {s : ℝ} (hs : s ∈ profileTimeInterval T) {Z : Config N} (hZ : IsCollisionFree Z)
    (i : Fin N) :
    HasDerivWithinAt (fun r : ℝ => Φ 0 r (S (r - s) Z i))
      (fderiv ℝ (fun y : Phase => Φ 0 s y) (Z i)
        (0, rieszAcceleration α Z i - rieszField α f s (position (Z i))))
      (profileTimeInterval T) s := by
  have h0 : (0 : ℝ) ∈ profileTimeInterval T := ⟨le_rfl, by linarith⟩
  have hu : UniqueDiffWithinAt ℝ (profileTimeInterval T) s :=
    (uniqueDiffOn_Icc (by linarith : (0 : ℝ) < T + 1)) s hs
  have hmemW : (s, Z i) ∈ profileTimeInterval T ×ˢ (univ : Set Phase) := ⟨hs, mem_univ _⟩
  have hFd : HasFDerivWithinAt (fun p : ℝ × Phase => Φ 0 p.1 p.2)
      (fderivWithin ℝ (fun p : ℝ × Phase => Φ 0 p.1 p.2)
        (profileTimeInterval T ×ˢ (univ : Set Phase)) (s, Z i))
      (profileTimeInterval T ×ˢ (univ : Set Phase)) (s, Z i) :=
    ((hΦ.contDiffOn_backward.differentiableOn (by norm_num)) (s, Z i) hmemW).hasFDerivWithinAt
  set L := fderivWithin ℝ (fun p : ℝ × Phase => Φ 0 p.1 p.2)
    (profileTimeInterval T ×ˢ (univ : Set Phase)) (s, Z i) with hL
  have hid : Φ s s (Z i) = Z i := hΦ.identity s hs (Z i)
  -- the time-derivative identity `Φ_{0,r}(Φ_{r,s} z) = Φ_{0,s} z` gives `L(1, V) = 0`
  have hcurve1 : HasDerivWithinAt (fun r : ℝ => ((r, Φ r s (Z i)) : ℝ × Phase))
      (1, vlasovField α f s (Z i)) (profileTimeInterval T) s := by
    have hd := hΦ.deriv s hs s hs (Z i)
    rw [hid] at hd
    exact (hasDerivWithinAt_id s (profileTimeInterval T)).prodMk hd
  have hcs1 : (fun r : ℝ => ((r, Φ r s (Z i)) : ℝ × Phase)) s = (s, Z i) := by
    simp only [hid]
  have hmap1 : MapsTo (fun r : ℝ => ((r, Φ r s (Z i)) : ℝ × Phase)) (profileTimeInterval T)
      (profileTimeInterval T ×ˢ (univ : Set Phase)) :=
    fun r hr => ⟨hr, mem_univ _⟩
  have hcomp1 := bi_char_comp hFd hcurve1 hcs1 hmap1
  have hconst : HasDerivWithinAt (fun r : ℝ => (fun p : ℝ × Phase => Φ 0 p.1 p.2)
      ((r, Φ r s (Z i)) : ℝ × Phase)) 0 (profileTimeInterval T) s := by
    refine (hasDerivWithinAt_const s (profileTimeInterval T) (Φ 0 s (Z i))).congr ?_ ?_
    · intro r hr
      exact hΦ.composition 0 h0 r hr s hs (Z i)
    · show Φ 0 s (Φ s s (Z i)) = Φ 0 s (Z i)
      rw [hid]
  have hL1 : L (1, vlasovField α f s (Z i)) = 0 :=
    (UniqueDiffWithinAt.eq_deriv _ hu hcomp1 hconst)
  -- the second curve: `r ↦ (r, S_{r-s} Z i)`
  have hS0 : HasDerivAt (fun u : ℝ => S u Z) (rieszParticleField α Z) 0 := by
    have h := hS.deriv 0 Z hZ
    rwa [hS.zero Z] at h
  have hS0' : HasDerivAt (fun u : ℝ => S u Z) (rieszParticleField α Z) (s - s) := by
    rw [sub_self]; exact hS0
  have hS1i : HasDerivAt (fun r : ℝ => S (r - s) Z i) (rieszParticleField α Z i) s :=
    hasDerivAt_pi.mp (hS0'.comp_sub_const s s) i
  have hcurve2 : HasDerivWithinAt (fun r : ℝ => ((r, S (r - s) Z i) : ℝ × Phase))
      (1, rieszParticleField α Z i) (profileTimeInterval T) s :=
    (hasDerivWithinAt_id s (profileTimeInterval T)).prodMk hS1i.hasDerivWithinAt
  have hcs2 : (fun r : ℝ => ((r, S (r - s) Z i) : ℝ × Phase)) s = (s, Z i) := by
    simp only [sub_self, hS.zero Z]
  have hmap2 : MapsTo (fun r : ℝ => ((r, S (r - s) Z i) : ℝ × Phase)) (profileTimeInterval T)
      (profileTimeInterval T ×ˢ (univ : Set Phase)) :=
    fun r hr => ⟨hr, mem_univ _⟩
  have hcomp2 := bi_char_comp hFd hcurve2 hcs2 hmap2
  -- restriction of `L` to the slice `y ↦ Φ_{0,s} y` is the derivative of the slice
  have hslice : ∀ w : Phase, L (0, w) = fderiv ℝ (fun y : Phase => Φ 0 s y) (Z i) w := by
    intro w
    have hc : HasFDerivWithinAt (fun y : Phase => ((s, y) : ℝ × Phase))
        ((0 : Phase →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ Phase)) univ (Z i) :=
      ((hasFDerivAt_const s (Z i)).prodMk (hasFDerivAt_id (Z i))).hasFDerivWithinAt
    have hg : HasFDerivWithinAt (fun y : Phase => Φ 0 s y)
        (L.comp ((0 : Phase →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ Phase))) univ (Z i) :=
      hFd.comp (Z i) hc (fun y _ => ⟨hs, mem_univ _⟩)
    have h2 : fderiv ℝ (fun y : Phase => Φ 0 s y) (Z i)
        = L.comp ((0 : Phase →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ Phase)) := by
      rw [← fderivWithin_univ]
      exact hg.fderivWithin uniqueDiffWithinAt_univ
    rw [h2]
    simp
  have hsplit : ((1 : ℝ), rieszParticleField α Z i)
      = ((0 : ℝ), rieszParticleField α Z i - vlasovField α f s (Z i))
        + ((1 : ℝ), vlasovField α f s (Z i)) := by
    ext <;> simp
  have hcv : rieszParticleField α Z i - vlasovField α f s (Z i)
      = ((0 : Pos), rieszAcceleration α Z i - rieszField α f s (position (Z i))) := by
    ext <;> simp [rieszParticleField, vlasovField, configVelocity, velocity]
  have key : L (1, rieszParticleField α Z i) = fderiv ℝ (fun y : Phase => Φ 0 s y) (Z i)
      (0, rieszAcceleration α Z i - rieszField α f s (position (Z i))) := by
    rw [hsplit, map_add, hL1, add_zero, hslice, hcv]
  rw [key] at hcomp2
  exact hcomp2

/-- **Moving-point integral.** For `G` jointly continuous on `[0,T+1] × Phase²`, the map
`r ↦ ∫_s^r G(u, a_1 r, a_2 r) du` has derivative `G(s, a_1 s, a_2 s)` at `s`. -/
theorem bi_moving_integral {T : ℝ} {G : ℝ → Phase → Phase → ℝ}
    (hG : ContinuousOn (fun p : ℝ × (Phase × Phase) => G p.1 p.2.1 p.2.2)
      (profileTimeInterval T ×ˢ (univ : Set (Phase × Phase))))
    {s : ℝ} (hs : s ∈ profileTimeInterval T) {a1 a2 : ℝ → Phase}
    (ha1 : ContinuousWithinAt a1 (profileTimeInterval T) s)
    (ha2 : ContinuousWithinAt a2 (profileTimeInterval T) s) :
    HasDerivWithinAt (fun r => ∫ u in s..r, G u (a1 r) (a2 r))
      (G s (a1 s) (a2 s)) (profileTimeInterval T) s := by
  have hIcc : ∀ a ∈ profileTimeInterval T, ∀ b ∈ profileTimeInterval T,
      Set.uIcc a b ⊆ profileTimeInterval T :=
    fun a ha b hb => Set.uIcc_subset_Icc ha hb
  rw [hasDerivWithinAt_iff_tendsto_slope, Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨δG, hδG, hGc⟩ := Metric.continuousWithinAt_iff.mp
    (hG (s, (a1 s, a2 s)) ⟨hs, mem_univ _⟩) (ε / 2) (half_pos hε)
  obtain ⟨δ1, hδ1, h1⟩ := Metric.continuousWithinAt_iff.mp ha1 δG hδG
  obtain ⟨δ2, hδ2, h2⟩ := Metric.continuousWithinAt_iff.mp ha2 δG hδG
  refine ⟨min δG (min δ1 δ2), lt_min hδG (lt_min hδ1 hδ2), ?_⟩
  rintro r ⟨hrI, hrs⟩ hdist
  have hrs' : r - s ≠ 0 := sub_ne_zero.mpr hrs
  have hmin1 : min δG (min δ1 δ2) ≤ δG := min_le_left _ _
  have hmin2 : min δG (min δ1 δ2) ≤ δ1 := (min_le_right _ _).trans (min_le_left _ _)
  have hmin3 : min δG (min δ1 δ2) ≤ δ2 := (min_le_right _ _).trans (min_le_right _ _)
  have hd1 : dist r s < δ1 := lt_of_lt_of_le hdist hmin2
  have hd2 : dist r s < δ2 := lt_of_lt_of_le hdist hmin3
  have hdG : dist r s < δG := lt_of_lt_of_le hdist hmin1
  have ha1r : dist (a1 r) (a1 s) < δG := h1 hrI hd1
  have ha2r : dist (a2 r) (a2 s) < δG := h2 hrI hd2
  -- pointwise bound on the integrand
  have hbound : ∀ u ∈ Set.uIoc s r,
      ‖G u (a1 r) (a2 r) - G s (a1 s) (a2 s)‖ ≤ ε / 2 := by
    intro u hu
    have huI : u ∈ profileTimeInterval T :=
      hIcc s hs r hrI (Set.uIoc_subset_uIcc hu)
    have hu' : dist u s < δG := by
      rw [Real.dist_eq]
      have hus : |u - s| ≤ |r - s| := by
        rw [Set.mem_uIoc] at hu
        rcases hu with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
        · rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
        · rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
      have : |r - s| = dist r s := by rw [Real.dist_eq, abs_sub_comm]
      linarith
    have hx : dist (u, (a1 r, a2 r)) (s, (a1 s, a2 s)) < δG := by
      simp only [Prod.dist_eq]
      refine max_lt ?_ (max_lt ha1r ha2r)
      rw [Real.dist_eq]
      have : dist u s < δG := by rw [Real.dist_eq] at hu'; exact hu'
      exact this
    have := hGc (x := (u, (a1 r, a2 r))) ⟨huI, mem_univ _⟩ hx
    rw [dist_eq_norm] at this
    exact this.le
  have hcu : ContinuousOn (fun u : ℝ => G u (a1 r) (a2 r)) (profileTimeInterval T) := by
    have := hG.comp (f := fun u : ℝ => (u, (a1 r, a2 r)))
      (continuousOn_id.prodMk continuousOn_const) (fun u hu => ⟨hu, mem_univ _⟩)
    exact this
  have hint_int : IntervalIntegrable (fun u => G u (a1 r) (a2 r)) volume s r :=
    (hcu.mono (hIcc s hs r hrI)).intervalIntegrable
  have hsplit : ∫ u in s..r, (G u (a1 r) (a2 r) - G s (a1 s) (a2 s))
      = (∫ u in s..r, G u (a1 r) (a2 r)) - (r - s) * G s (a1 s) (a2 s) := by
    rw [intervalIntegral.integral_sub hint_int intervalIntegrable_const,
      intervalIntegral.integral_const, smul_eq_mul]
  have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const hbound
  rw [hsplit] at hnorm
  have hnorm' : ‖(∫ u in s..r, G u (a1 r) (a2 r)) - (r - s) * G s (a1 s) (a2 s)‖
      ≤ ε / 2 * |r - s| := by
    simpa [Real.norm_eq_abs] using hnorm
  simp only [slope_def_module, smul_eq_mul, intervalIntegral.integral_same, sub_zero]
  rw [dist_eq_norm]
  have hkey : (r - s)⁻¹ * (∫ u in s..r, G u (a1 r) (a2 r)) - G s (a1 s) (a2 s)
      = (r - s)⁻¹ * ((∫ u in s..r, G u (a1 r) (a2 r)) - (r - s) * G s (a1 s) (a2 s)) := by
    field_simp
  rw [hkey, norm_mul, Real.norm_eq_abs, abs_inv]
  have hpos : 0 < |r - s| := abs_pos.mpr hrs'
  calc |r - s|⁻¹ * ‖(∫ u in s..r, G u (a1 r) (a2 r)) - (r - s) * G s (a1 s) (a2 s)‖
      ≤ |r - s|⁻¹ * (ε / 2 * |r - s|) := by gcongr
    _ = ε / 2 := by field_simp
    _ < ε := by linarith

/-- **Pair derivative.** Along curves `a_1, a_2` with derivatives `ℓ_1, ℓ_2` at `s`, the
function `r ↦ P_r(a_1 r, a_2 r)` has derivative `G_s(a_1 s, a_2 s)` plus the derivative of
`P_s` in its phase pair, when `∂_r P = G` (integral form) and `P_s` is `C¹`. -/
theorem bi_pair_deriv {T : ℝ} {G P : ℝ → Phase → Phase → ℝ}
    (hG : ContinuousOn (fun p : ℝ × (Phase × Phase) => G p.1 p.2.1 p.2.2)
      (profileTimeInterval T ×ˢ (univ : Set (Phase × Phase))))
    (hPint : ∀ s ∈ profileTimeInterval T, ∀ r ∈ profileTimeInterval T, ∀ z z' : Phase,
      P r z z' - P s z z' = ∫ u in s..r, G u z z')
    (hPc : ∀ s ∈ profileTimeInterval T,
      ContDiff ℝ 1 (fun p : Phase × Phase => P s p.1 p.2))
    {s : ℝ} (hs : s ∈ profileTimeInterval T) {a1 a2 : ℝ → Phase} {ℓ1 ℓ2 : Phase}
    (ha1 : HasDerivWithinAt a1 ℓ1 (profileTimeInterval T) s)
    (ha2 : HasDerivWithinAt a2 ℓ2 (profileTimeInterval T) s) :
    HasDerivWithinAt (fun r => P r (a1 r) (a2 r))
      (G s (a1 s) (a2 s) + fderiv ℝ (fun p : Phase × Phase => P s p.1 p.2)
        (a1 s, a2 s) (ℓ1, ℓ2)) (profileTimeInterval T) s := by
  have hA := bi_moving_integral hG hs ha1.continuousWithinAt ha2.continuousWithinAt
  have hd : HasFDerivAt (fun p : Phase × Phase => P s p.1 p.2)
      (fderiv ℝ (fun p : Phase × Phase => P s p.1 p.2) (a1 s, a2 s)) (a1 s, a2 s) :=
    ((hPc s hs).differentiable (by norm_num) _).hasFDerivAt
  have hB0 := hd.hasFDerivWithinAt (s := univ)
    |>.comp_hasDerivWithinAt s (ha1.prodMk ha2) (mapsTo_univ _ _)
  have hB : HasDerivWithinAt (fun r => P s (a1 r) (a2 r))
      (fderiv ℝ (fun p : Phase × Phase => P s p.1 p.2) (a1 s, a2 s) (ℓ1, ℓ2))
      (profileTimeInterval T) s := hB0
  have hsum := hA.add hB
  refine hsum.congr (fun r hr => ?_) ?_
  · have := hPint s hs r hr (a1 r) (a2 r)
    show P r (a1 r) (a2 r) = (∫ u in s..r, G u (a1 r) (a2 r)) + P s (a1 r) (a2 r)
    linarith
  · have := hPint s hs s hs (a1 s) (a2 s)
    show P s (a1 s) (a2 s) = (∫ u in s..s, G u (a1 s) (a2 s)) + P s (a1 s) (a2 s)
    simp

/-- **Step 1b.** The pair statistic `N⁻¹ ∑_{i<j} P_r(Z_r i, Z_r j)` along a curve of
configurations has the derivative `N⁻¹ ∑_{i<j} [G_s(Z_s i, Z_s j) + DP_s(Z_s i, Z_s j)(ℓ_i, ℓ_j)]`. -/
theorem bi_pair_sum_deriv {N : ℕ} {T : ℝ} {G P : ℝ → Phase → Phase → ℝ}
    (hG : ContinuousOn (fun p : ℝ × (Phase × Phase) => G p.1 p.2.1 p.2.2)
      (profileTimeInterval T ×ˢ (univ : Set (Phase × Phase))))
    (hPint : ∀ s ∈ profileTimeInterval T, ∀ r ∈ profileTimeInterval T, ∀ z z' : Phase,
      P r z z' - P s z z' = ∫ u in s..r, G u z z')
    (hPc : ∀ s ∈ profileTimeInterval T,
      ContDiff ℝ 1 (fun p : Phase × Phase => P s p.1 p.2))
    {s : ℝ} (hs : s ∈ profileTimeInterval T) {Zc : ℝ → Config N} {ℓ : Config N}
    (hZ : HasDerivWithinAt Zc ℓ (profileTimeInterval T) s) :
    HasDerivWithinAt (fun r => (N : ℝ)⁻¹ * ∑ i : Fin N, ∑ j : Fin N,
        if i < j then P r (Zc r i) (Zc r j) else 0)
      ((N : ℝ)⁻¹ * ∑ i : Fin N, ∑ j : Fin N, if i < j then
        (G s (Zc s i) (Zc s j) + fderiv ℝ (fun p : Phase × Phase => P s p.1 p.2)
          (Zc s i, Zc s j) (ℓ i, ℓ j)) else 0)
      (profileTimeInterval T) s := by
  have hcomp : ∀ i : Fin N, HasDerivWithinAt (fun r => Zc r i) (ℓ i) (profileTimeInterval T) s :=
    fun i => (hasDerivWithinAt_pi.mp hZ) i
  have hterm : ∀ i j : Fin N, HasDerivWithinAt
      (fun r => if i < j then P r (Zc r i) (Zc r j) else 0)
      (if i < j then (G s (Zc s i) (Zc s j) + fderiv ℝ (fun p : Phase × Phase => P s p.1 p.2)
          (Zc s i, Zc s j) (ℓ i, ℓ j)) else 0) (profileTimeInterval T) s := by
    intro i j
    by_cases hij : i < j
    · simp only [hij, ite_true]
      exact bi_pair_deriv hG hPint hPc hs (hcomp i) (hcomp j)
    · simp only [hij, ite_false]
      exact hasDerivWithinAt_const _ _ _
  have hinner : ∀ i : Fin N, HasDerivWithinAt
      (fun r => ∑ j : Fin N, if i < j then P r (Zc r i) (Zc r j) else 0)
      (∑ j : Fin N, if i < j then (G s (Zc s i) (Zc s j) + fderiv ℝ
          (fun p : Phase × Phase => P s p.1 p.2) (Zc s i, Zc s j) (ℓ i, ℓ j)) else 0)
      (profileTimeInterval T) s :=
    fun i => HasDerivWithinAt.fun_sum (fun j _ => hterm i j)
  have hout := HasDerivWithinAt.fun_sum (u := Finset.univ) (fun i _ => hinner i)
  exact hout.const_mul _

end RieszChaos.Proofs
