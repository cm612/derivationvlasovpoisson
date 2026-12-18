module

public import CoulombCutoff.Long.S7Fluct.RepeatAux
public import CoulombCutoff.Long.S1Intro.VacuumAux
public import CoulombCutoff.Infra.VP.Transport

/-!
# Fluctuation-specific inputs of the repetition of Proposition 5 (rev3 §7)

Part of node B.7.3 (rev3 L2208-2234; plan `harness/notes/repeat_plan/PLAN.md`, Part C): the facts
on `ψ = ∇_v b_s` and `ℓ = b_s` that replace, in the ψ-generic §4 chain, the score-specific steps
of Proposition 5. Not consumed yet (the generic layer, plan Part D, will use them).

* `fluctDerivLong`: the explicit derivative
  `√N d/ds⟨𝒵_N(s), b_s⟩ = ∑_i (ψ(z_i)·ΔF_i - 𝓛_s b_s(x_i)) + N ∫ 𝓛_s b_s dμ^f_s` (L2217-2220);
* `hasDNDerivAt_fluctDerivLong` (C1): it is the derivative of `fluctSum` along every particle
  flow (chain rule for the jointly `C¹` map `(s, z) ↦ b_s(z)`, the adjoint equation, transport of
  `f` along the characteristics);
* `fluctDerivLong_add_RcalU_le` (C2, `eq:replace`): `|fluctDerivLong + 𝓡_b| ≤ C` at every
  configuration (C1, B.7.2, uniqueness of derivatives);
* `vGrad_hasDerivAt_along` (C3): `𝔇_0 ψ = -∇_x b_s` along the characteristics (L2232-2233),
  from the second-order expansion `vGrad_along_second_order` (leaf) and the continuity of
  `∇_x b` along the characteristic (`xGrad_along_continuousAt`);
* `vGrad_differentiableAt_window` (C4, leaf): joint differentiability of `ψ` on the window;
* `T1fluct`, `quadFluct`, `fluct_taylor_identity` (C5, leaf): `eq:taylor` with `ℓ = b_s`.

Differs from the paper: C1 and C2 are stated for `s ∈ [0, T]` (the paper: on the window); C3 is
proved by a difference-quotient argument which avoids the joint continuity of `∇²b` (not part
of `IsAdjointEquation`/`AdjointC2b`); C4 by the pull-back along the flow (paper: implicit).

Main declarations: `fluctDerivLong`, `hasDNDerivAt_fluctDerivLong`, `fluctDerivLong_add_RcalU_le`,
`xGrad`, `vGrad_hasDerivAt_along`, `vGrad_differentiableAt_window`, `T1fluct`, `quadFluct`,
`fluct_taylor_identity`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory Filter Topology

/-- The explicit derivative `√N d/ds⟨𝒵_N(s), b_s⟩ = ∑_i (ψ(z_i)·ΔF_i - 𝓛_s b_s(x_i)) +
N ∫ 𝓛_s b_s dμ^f_s` (rev3 L2217-2220; `𝓛_s b_s = adjointSource`, `ΔF_i = F_i - E_s(x_i)`, `F_i`
the force of `K_ε`; B.7.3). -/
noncomputable def fluctDerivLong (ω : ℝ) (f b : ℝ → Phase → ℝ) {N : ℕ} (Kε : Pos → Pos) (s : ℝ)
    (Z : Config N) : ℝ :=
  ∑ i, (inner ℝ (vGrad b s (Z i)) (particleForce Kε Z i - selfField ω f s (Z i).1) -
      adjointSource ω f b s (Z i).1) +
    (N : ℝ) * ∫ z, adjointSource ω f b s z.1 ∂(vlasovMeasure f s)

/-- One particle (B.7.3 helper; `hasDerivAt_adjoint_particle` for a general kernel): along the
particle flow `d/dr b_{s+r}(z_i(r))|_{r=0} = -A_s(x_i) + ∇_v b_s(z_i)·(F_i - E_s(x_i))`. -/
theorem hasDerivAt_adjoint_particle_long {ω T : ℝ} {f b : ℝ → Phase → ℝ}
    (hbe : IsAdjointEquation ω f T b) {N : ℕ} {Kε : Pos → Pos} {Φ : ℝ → Config N → Config N}
    (hΦ : IsParticleFlow Kε Φ) {s : ℝ} (hs : s ∈ Set.Ioo (-1 : ℝ) (T + 1)) (Z : Config N)
    (i : Fin N) :
    HasDerivAt (fun r => b (s + r) (Φ r Z i))
      (-adjointSource ω f b s (Z i).1 +
        inner ℝ (vGrad b s (Z i)) (particleForce Kε Z i - selfField ω f s (Z i).1)) 0 := by
  set B : ℝ × Phase → ℝ := fun p => b p.1 p.2 with hB
  have hs' : (s, Z i) ∈ Set.Ioo (-1 : ℝ) (T + 1) ×ˢ (Set.univ : Set Phase) := ⟨hs, trivial⟩
  have hBd : HasFDerivAt B (fderiv ℝ B (s, Z i)) (s, Z i) :=
    ((hbe.contDiffOn.differentiableOn (by norm_num)).differentiableAt
      ((isOpen_Ioo.prod isOpen_univ).mem_nhds hs')).hasFDerivAt
  set F := particleForce Kε Z i with hF
  set E := selfField ω f s (Z i).1 with hE
  have hγ : HasDerivAt (fun r : ℝ => (s + r, Φ r Z i)) ((1 : ℝ), ((Z i).2, F)) 0 := by
    have h1 := hasDerivAt_pi.1 (hΦ.deriv Z 0) i
    rw [hΦ.zero] at h1
    exact ((hasDerivAt_id (0 : ℝ)).const_add s).prodMk h1
  have hcomp := hBd.comp_hasDerivAt_of_eq (0 : ℝ) hγ (by simp [hΦ.zero])
  set L := fderiv ℝ B (s, Z i) with hL
  have hsplit : ((1 : ℝ), ((Z i).2, F)) =
      ((1 : ℝ), ((Z i).2, E)) + ((0 : ℝ), ((0 : Pos), F - E)) := by
    ext <;> simp
  have heq := hbe.equation s hs (Z i).1 (Z i).2
  simp only [Prod.mk.eta] at heq
  have hin : HasFDerivAt (fun w : Pos => (s, ((Z i).1, w)))
      ((0 : Pos →L[ℝ] ℝ).prod ((0 : Pos →L[ℝ] Pos).prod (ContinuousLinearMap.id ℝ Pos))) (Z i).2 :=
    (hasFDerivAt_const s _).prodMk ((hasFDerivAt_const _ _).prodMk (hasFDerivAt_id _))
  have hv : HasFDerivAt (fun w : Pos => b s ((Z i).1, w))
      (L.comp ((0 : Pos →L[ℝ] ℝ).prod ((0 : Pos →L[ℝ] Pos).prod (ContinuousLinearMap.id ℝ Pos))))
      (Z i).2 := by
    have := hBd.comp (Z i).2 (hin.congr_fderiv rfl)
    simpa [Function.comp_def, hB] using this
  have hvg : inner ℝ (vGrad b s (Z i)) (F - E) = L (0, (0, F - E)) := by
    unfold vGrad gradient
    rw [hv.fderiv, InnerProductSpace.toDual_symm_apply]
    simp
  have hval : L ((1 : ℝ), ((Z i).2, F)) =
      -adjointSource ω f b s (Z i).1 + inner ℝ (vGrad b s (Z i)) (F - E) := by
    rw [hsplit, map_add, hL, heq, ← hL, hvg]
  rw [← hval]
  simpa [Function.comp_def, hB] using hcomp

/-- The mean term (B.7.3 helper; `hasDerivAt_integral_adjoint` for data of `eq:data`):
`d/dr ∫ b_{s+r} dμ_{s+r}|_{r=0} = -∫ A_s(x) dμ_s`, by transport of `μ` along the characteristics
and differentiation under the integral (`|A_u| ≤ C₀ Λ`, `AdjointInput.src_abs`). -/
theorem hasDerivAt_integral_adjoint_long {ω T : ℝ} (hω : ω ∈ ({1, -1} : Set ℝ)) (hT : 0 < T)
    {W : Phase → ℝ} {n : ℝ} {fin : Phase → ℝ} (hD : IsLongDatum W n fin) {f : ℝ → Phase → ℝ}
    (hf : IsClassicalVPSolution ω f) (h0 : f 0 = fin) {b : ℝ → Phase → ℝ} {Λ : ℝ}
    (hbe : IsAdjointEquation ω f T b) (hbC : AdjointC2b T Λ b) {s : ℝ}
    (hs : s ∈ Set.Icc (0 : ℝ) T) :
    HasDerivAt (fun r => ∫ z, b (s + r) z ∂(vlasovMeasure f (s + r)))
      (-∫ z, adjointSource ω f b s z.1 ∂(vlasovMeasure f s)) 0 := by
  have hω' : ω = 1 ∨ ω = -1 := by simpa using hω
  obtain ⟨CA, Cχ, C0, CE, hI⟩ := adjointInput_long ω hω T hT W n fin hD
  obtain ⟨Cv, α, hCv⟩ := vp_bounds_long ω hω T hT W n fin hD
  obtain ⟨χ, hχ⟩ := exists_vlasovCharacteristic hω' hf
  have H := hI f hf h0 χ hχ
  have hV := hCv f hf h0 χ hχ
  have hsI : s ∈ Set.Icc (-1 : ℝ) (T + 1) := ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have := isProbabilityMeasure_vlasovMeasure_of_nonneg (hf.nonneg s) (hf.integrable s)
    (vp_mass_eq_one_of_isLongDatum hω' hD hf h0 s)
  have hLip : ∀ t ∈ Set.Icc (-1 : ℝ) (T + 1),
      LipschitzWith (Real.toNNReal Cv) (selfField ω f t) := by
    intro t ht
    refine lipschitzWith_of_nnNorm_fderiv_le
      ((hV.field_contDiff t ht).differentiable (by norm_num)) fun x => ?_
    rw [← NNReal.coe_le_coe, coe_nnNorm,
      Real.coe_toNNReal _ ((norm_nonneg _).trans (hV.fderiv_field_le t ht x))]
    exact hV.fderiv_field_le t ht x
  have hχc : ∀ a a', Continuous (χ a a') := fun a a' =>
    (IsVlasovCharacteristic.continuous hω' hf hχ).comp
      (by fun_prop : Continuous fun z : Phase => (a, a', z))
  have hmap : ∀ u ∈ Set.Icc (-1 : ℝ) (T + 1),
      vlasovMeasure f u = (vlasovMeasure f s).map (χ u s) := fun u hu =>
    (map_characteristic_eq_of_lipschitzOn hω' hf hLip hχ hu hsI).symm
  have hδ : (0 : ℝ) < 1 / 2 := by norm_num
  have hmemI : ∀ r ∈ Metric.ball (0 : ℝ) (1 / 2), s + r ∈ Set.Ioo (-1 : ℝ) (T + 1) := by
    intro r hr
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt] at hr
    exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hmemIcc : ∀ r ∈ Metric.ball (0 : ℝ) (1 / 2), s + r ∈ Set.Icc (-1 : ℝ) (T + 1) :=
    fun r hr => Set.Ioo_subset_Icc_self (hmemI r hr)
  set F : ℝ → Phase → ℝ := fun r z => b (s + r) (χ (s + r) s z) with hF
  set F' : ℝ → Phase → ℝ := fun r z => -adjointSource ω f b (s + r) (χ (s + r) s z).1 with hF'
  have heq : (fun r => ∫ z, b (s + r) z ∂(vlasovMeasure f (s + r))) =ᶠ[nhds 0]
      fun r => ∫ z, F r z ∂(vlasovMeasure f s) := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ] with r hr
    rw [hmap (s + r) (hmemIcc r hr), integral_map (hχc _ _).aemeasurable
      (hbC.contDiff (s + r) (hmemIcc r hr)).continuous.aestronglyMeasurable]
  have hderiv : ∀ r ∈ Metric.ball (0 : ℝ) (1 / 2), ∀ z,
      HasDerivAt (fun r' => F r' z) (F' r z) r := fun r hr z =>
    HasDerivAt.comp_const_add s r (f := fun u => b u (χ u s z))
      (H.hasDerivAt_along hbe s z (hmemI r hr))
  have hbound : ∀ r ∈ Metric.ball (0 : ℝ) (1 / 2), ∀ z, ‖F' r z‖ ≤ C0 * Λ := by
    intro r hr z
    rw [hF', norm_neg, Real.norm_eq_abs]
    refine H.src_abs (s + r) (hmemIcc r hr) b Λ Λ (hbC.isC2Bounded (hmemIcc r hr))
      (fun w => ?_) _
    have := hbC.bound (s + r) (hmemIcc r hr) 0 (by norm_num) w
    rwa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at this
  have hψc := continuous_vGrad_of_contDiff_two (hbC.contDiff s hsI)
  have hAm : StronglyMeasurable (adjointSource ω f b s) :=
    stronglyMeasurable_adjointSourceQ (Q := coulombKernel ω) (measurable_coulombKernel ω) hψc
      (hf.continuous_slice s)
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := vlasovMeasure f s)
    (F := F) (F' := F') (x₀ := 0) (bound := fun _ => C0 * Λ)
    (Metric.ball_mem_nhds (0 : ℝ) hδ)
    (by
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ] with r hr
      exact ((hbC.contDiff (s + r) (hmemIcc r hr)).continuous.comp
        (hχc _ _)).aestronglyMeasurable)
    (by
      refine Integrable.of_bound ((hbC.contDiff (s + 0) (by simpa using hsI)).continuous.comp
        (hχc _ _)).aestronglyMeasurable Λ (Filter.Eventually.of_forall fun z => ?_)
      have := hbC.bound (s + 0) (by simpa using hsI) 0 (by norm_num) (χ (s + 0) s z)
      rw [norm_iteratedFDeriv_zero] at this
      exact this)
    ((hAm.comp_measurable ((hχc (s + 0) s).measurable.fst)).aestronglyMeasurable.neg.congr
      (Filter.Eventually.of_forall fun z => by simp [hF', add_zero]))
    (Filter.Eventually.of_forall fun z r hr => hbound r hr z)
    (integrable_const _)
    (Filter.Eventually.of_forall fun z r hr => hderiv r hr z)
  refine (key.2.congr_of_eventuallyEq heq).congr_deriv ?_
  rw [← integral_neg]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  simp only [hF', add_zero, hχ.self]

/-- **C1**: `fluctDerivLong` is the derivative of `s ↦ fluctSum f b s Z(s)` along every particle
flow (rev3 L2208-2220; sum of `hasDerivAt_adjoint_particle_long` over `i`, minus `N` times
`hasDerivAt_integral_adjoint_long`; B.7.3). -/
theorem hasDNDerivAt_fluctDerivLong {ω T : ℝ} (hω : ω ∈ ({1, -1} : Set ℝ)) (hT : 0 < T)
    {W : Phase → ℝ} {n : ℝ} {fin : Phase → ℝ} (hD : IsLongDatum W n fin) {f : ℝ → Phase → ℝ}
    (hf : IsClassicalVPSolution ω f) (h0 : f 0 = fin) {b : ℝ → Phase → ℝ} {Λ : ℝ}
    (hbe : IsAdjointEquation ω f T b) (hbC : AdjointC2b T Λ b) {N : ℕ} {Kε : Pos → Pos}
    {Φ : ℝ → Config N → Config N} (hΦ : IsParticleFlow Kε Φ) {s : ℝ}
    (hs : s ∈ Set.Icc (0 : ℝ) T) (Z : Config N) :
    HasDNDerivAt Φ (fun s' Z' => fluctSum f b s' Z') s Z (fluctDerivLong ω f b Kε s Z) := by
  have hsI : s ∈ Set.Ioo (-1 : ℝ) (T + 1) := ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hI := hasDerivAt_integral_adjoint_long hω hT hD hf h0 hbe hbC hs
  unfold HasDNDerivAt fluctSum fluctDerivLong
  have hsum := HasDerivAt.sum (u := Finset.univ)
    (fun i _ => (hasDerivAt_adjoint_particle_long (Kε := Kε) hbe hΦ hsI Z i).sub hI)
  convert hsum using 1
  · funext r
    simp only [Finset.sum_apply, Pi.sub_apply]
  · rw [Finset.sum_congr rfl fun i _ => show
      -adjointSource ω f b s (Z i).1 +
          inner ℝ (vGrad b s (Z i)) (particleForce Kε Z i - selfField ω f s (Z i).1) -
        -∫ z, adjointSource ω f b s z.1 ∂(vlasovMeasure f s) =
      (inner ℝ (vGrad b s (Z i)) (particleForce Kε Z i - selfField ω f s (Z i).1) -
          adjointSource ω f b s (Z i).1) +
        ∫ z, adjointSource ω f b s z.1 ∂(vlasovMeasure f s) by ring,
      Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- **C2** (`eq:replace` for the fluctuation, rev3 L2220-2226): `|fluctDerivLong + 𝓡_b| ≤ C` at
every configuration, uniformly (B.7.2, C1 and uniqueness of derivatives along a particle flow,
which exists, `exists_particleFlow`; B.7.3). -/
theorem fluctDerivLong_add_RcalU_le :
    ∀ ω T β c κ : ℝ, ∀ W : Phase → ℝ, ∀ n : ℝ, ∀ fin : Phase → ℝ, ∀ ϕ : Phase → ℝ, ∀ Cg : ℝ,
    LongData ω T β c κ W n fin ϕ Cg → ∀ C₀ Λ : ℝ, ∃ C : ℝ,
    ∀ f : ℝ → Phase → ℝ, ∀ φ : ℝ → ℝ → Phase → Phase, LongSolution ω T β c fin f φ →
    ∀ b : ℝ → Phase → ℝ, IsAdjointEquation ω f T b → AdjointC2b T Λ b →
    ∀ N : ℕ, 2 ≤ N → ∀ Kε : Pos → Pos, IsCutoffKernel ω (cutoffScale β N) C₀ Kε →
    ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ Z : Config N,
      |fluctDerivLong ω f b Kε s Z + fluctRcalU (referenceDensity ϕ Cg W fin φ N) b Kε s Z| ≤
        C := by
  intro ω T β c κ W n fin ϕ Cg hdata C₀ Λ
  obtain ⟨C, hC⟩ := fluct_derivative_identity_long ω T β c κ W n fin ϕ Cg hdata C₀ Λ
  refine ⟨C, fun f φ hsol b hb hbC N hN Kε hK s hs Z => ?_⟩
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hε : 0 < cutoffScale β N := by unfold cutoffScale; positivity
  have hC₀ : 0 ≤ C₀ := (mul_nonneg_iff_of_pos_right (by positivity)).1 hK.lipConst_nonneg
  obtain ⟨Φ, hΦ⟩ := exists_particleFlow (N := N) hε hC₀ hK
  obtain ⟨d, hd, hdC⟩ := hC f φ hsol b hb hbC N hN Kε hK Φ hΦ s hs Z
  have h1 := hasDNDerivAt_fluctDerivLong hdata.sign hdata.time_pos hdata.datum hsol.solution
    hsol.initial hb hbC hΦ hs Z
  have hde : d = fluctDerivLong ω f b Kε s Z := HasDerivAt.unique hd h1
  rw [← hde]
  unfold fluctRcalU pairwiseSum
  rw [← sub_eq_add_neg]
  exact hdC

/-! ## `𝔇_0 ψ = -∇_x b_s` (C3) -/

/-- `∇_x b_s(z)` (B.7.3). -/
noncomputable def xGrad (b : ℝ → Phase → ℝ) (s : ℝ) (z : Phase) : Pos :=
  gradient (fun x : Pos => b s (x, z.2)) z.1

/-- **C3a (leaf, risk M)**: second-order expansion of `∇_v b` along a characteristic: near `s`,
`‖∇_v b_u(φ_{u,s} z) - ∇_v b_s(z) + (u - s) ∇_x b_u(φ_{u,s} z)‖ ≤ K (u - s)²`.

Informal proof (rev3 L2232-2233, without joint continuity of `∇²b`): fix `e`, `|e| = 1`, `h > 0`,
`z_h = z + h(0, e)`. (i) `m(u) = b_u(φ_{u,s} z_h) - b_u(φ_{u,s} z)` has
`m'(u) = -A_u(X_{u,s} z_h) + A_u(X_{u,s} z)` (`AdjointInput.hasDerivAt_along`), and
`|X_{u,s} z_h - X_{u,s} z| ≤ C_χ h |u - s|` (the positions agree at `u = s`, the velocities differ
by `≤ C_χ h`, `char_c2`), `‖∇A_u‖ ≤ C_A Λ` (`src_c2`), so `|m(u) - m(s)| ≤ C h (u - s)²`.
(ii) For the flow, `X_{u,s} z_h - X_{u,s} z = (u - s) h e + O(h (u - s)²)` and
`V_{u,s} z_h - V_{u,s} z = h e + O(h (u - s)²)` (integrate `Ẋ = V`, `V̇ = E(X)`, `‖∇E‖ ≤ C`).
(iii) Taylor at order 2 for `b_u` (`‖∇²b_u‖ ≤ Λ`) at `φ_{u,s} z` and for `b_s` at `z` gives
`m(u) = h[(u - s) ∇_x b_u(φ_{u,s} z)·e + ∇_v b_u(φ_{u,s} z)·e] + O(h (u - s)²) + O(h²)` and
`m(s) = h ∇_v b_s(z)·e + O(h²)`. Divide by `h`, let `h → 0`, take the sup over `e`. -/
theorem vGrad_along_second_order {ω T : ℝ} (hω : ω ∈ ({1, -1} : Set ℝ)) (hT : 0 < T)
    {W : Phase → ℝ} {n : ℝ} {fin : Phase → ℝ} (hD : IsLongDatum W n fin) {Λ : ℝ}
    {f : ℝ → Phase → ℝ} (hf : IsClassicalVPSolution ω f) (h0 : f 0 = fin)
    {φ : ℝ → ℝ → Phase → Phase} (hφ : IsVlasovCharacteristic ω f φ)
    {b : ℝ → Phase → ℝ} (hb : IsAdjointEquation ω f T b) (hbC : AdjointC2b T Λ b)
    {s : ℝ} (hs : s ∈ Set.Ioo (-1 : ℝ) (T + 1)) (z : Phase) :
    ∃ K δ : ℝ, 0 < δ ∧ ∀ u, |u - s| < δ →
      ‖vGrad b u (φ u s z) - vGrad b s z + (u - s) • xGrad b u (φ u s z)‖ ≤ K * (u - s) ^ 2 := by
  sorry

/-- **C3b**: `u ↦ ∇_x b_u(φ_{u,s} z)` is continuous at `s` (B.7.3): `b` is jointly `C¹` on the
open window (`IsAdjointEquation.contDiffOn`), so
`(u, w) ↦ D b(u, w)` is continuous there (`ContDiffOn.continuousOn_fderiv_of_isOpen`);
`∇_x b_u(w) = (toDual)⁻¹ (D b(u, w) ∘ (0, inl))` (as `gradient_slice_eq` for the velocity), and
`u ↦ (u, φ_{u,s} z)` is continuous (`IsVlasovCharacteristic.continuous`) with value `(s, z)` at
`u = s`. -/
theorem xGrad_along_continuousAt {ω T : ℝ} (hω : ω ∈ ({1, -1} : Set ℝ))
    {f : ℝ → Phase → ℝ} (hf : IsClassicalVPSolution ω f)
    {φ : ℝ → ℝ → Phase → Phase} (hφ : IsVlasovCharacteristic ω f φ)
    {b : ℝ → Phase → ℝ} (hb : IsAdjointEquation ω f T b)
    {s : ℝ} (hs : s ∈ Set.Ioo (-1 : ℝ) (T + 1)) (z : Phase) :
    ContinuousAt (fun u => xGrad b u (φ u s z)) s := by
  have hω' : ω = 1 ∨ ω = -1 := by simpa using hω
  set B : ℝ × Phase → ℝ := fun p => b p.1 p.2 with hB
  set J : Pos →L[ℝ] ℝ × Phase :=
    (0 : Pos →L[ℝ] ℝ).prod ((ContinuousLinearMap.id ℝ Pos).prod (0 : Pos →L[ℝ] Pos)) with hJ
  have hopen : IsOpen (Set.Ioo (-1 : ℝ) (T + 1) ×ˢ (Set.univ : Set Phase)) :=
    isOpen_Ioo.prod isOpen_univ
  have hγ : Continuous (fun u : ℝ => ((u, φ u s z) : ℝ × Phase)) :=
    continuous_id.prodMk ((IsVlasovCharacteristic.continuous hω' hf hφ).comp
      (by fun_prop : Continuous fun u : ℝ => (u, s, z)))
  have hfd : ContinuousOn (fun p => fderiv ℝ B p) (Set.Ioo (-1 : ℝ) (T + 1) ×ˢ Set.univ) :=
    hb.contDiffOn.continuousOn_fderiv_of_isOpen hopen le_rfl
  have hc0 : ContinuousAt (fun p => fderiv ℝ B p) ((s, φ s s z) : ℝ × Phase) :=
    hfd.continuousAt (hopen.mem_nhds
      (show ((s, φ s s z) : ℝ × Phase) ∈ Set.Ioo (-1 : ℝ) (T + 1) ×ˢ (Set.univ : Set Phase) from
        ⟨hs, trivial⟩))
  have hc1 : ContinuousAt (fun u => fderiv ℝ B (u, φ u s z)) s :=
    ContinuousAt.comp (g := fun p => fderiv ℝ B p) (f := fun u : ℝ => ((u, φ u s z) : ℝ × Phase))
      (x := s) hc0 hγ.continuousAt
  have hc2 : ContinuousAt (fun u => (InnerProductSpace.toDual ℝ Pos).symm
      ((fderiv ℝ B (u, φ u s z)).comp J)) s :=
    (InnerProductSpace.toDual ℝ Pos).symm.continuous.continuousAt.comp
      (hc1.clm_comp continuousAt_const)
  refine hc2.congr ?_
  filter_upwards [isOpen_Ioo.mem_nhds hs] with u hu
  have hu' : ((u, φ u s z) : ℝ × Phase) ∈ Set.Ioo (-1 : ℝ) (T + 1) ×ˢ (Set.univ : Set Phase) :=
    ⟨hu, trivial⟩
  have hBd : HasFDerivAt B (fderiv ℝ B (u, φ u s z)) (u, φ u s z) :=
    ((hb.contDiffOn.differentiableOn (by norm_num)).differentiableAt
      (hopen.mem_nhds hu')).hasFDerivAt
  have hin : HasFDerivAt (fun x : Pos => ((u, (x, (φ u s z).2)) : ℝ × Phase)) J (φ u s z).1 :=
    (hasFDerivAt_const u _).prodMk ((hasFDerivAt_id _).prodMk (hasFDerivAt_const _ _))
  have hx : HasFDerivAt (fun x : Pos => b u (x, (φ u s z).2))
      ((fderiv ℝ B (u, φ u s z)).comp J) (φ u s z).1 := by
    have := hBd.comp (φ u s z).1 (hin.congr_fderiv rfl)
    simpa [Function.comp_def, hB] using this
  unfold xGrad gradient
  rw [hx.fderiv]

/-- **C3** (`𝔇_0 ψ = -∇_x b_s` along the characteristics, rev3 L2232-2233; B.7.3):
`d/du ∇_v b_u(φ_{u,s} z)|_{u = s} = -∇_x b_s(z)`. From the second-order expansion (C3a) and the
continuity of `∇_x b` along the characteristic (C3b):
`ψ_u(φ_{u,s} z) - ψ_s(z) + (u - s)∇_x b_s(z) = -(u - s)(∇_x b_u(φ_{u,s} z) - ∇_x b_s(z)) + O((u-s)²)`. -/
theorem vGrad_hasDerivAt_along {ω T : ℝ} (hω : ω ∈ ({1, -1} : Set ℝ)) (hT : 0 < T)
    {W : Phase → ℝ} {n : ℝ} {fin : Phase → ℝ} (hD : IsLongDatum W n fin) {Λ : ℝ}
    {f : ℝ → Phase → ℝ} (hf : IsClassicalVPSolution ω f) (h0 : f 0 = fin)
    {φ : ℝ → ℝ → Phase → Phase} (hφ : IsVlasovCharacteristic ω f φ)
    {b : ℝ → Phase → ℝ} (hb : IsAdjointEquation ω f T b) (hbC : AdjointC2b T Λ b)
    {s : ℝ} (hs : s ∈ Set.Ioo (-1 : ℝ) (T + 1)) (z : Phase) :
    HasDerivAt (fun u => vGrad b u (φ u s z)) (-xGrad b s z) s := by
  obtain ⟨K, δ, hδ, hK⟩ := vGrad_along_second_order hω hT hD hf h0 hφ hb hbC hs z
  have hc := xGrad_along_continuousAt hω hf hφ hb hs z
  have hself : φ s s z = z := hφ.self s z
  rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  have hc' := Metric.continuousAt_iff.1 hc (ε / 2) (by positivity)
  obtain ⟨δ', hδ', hδ'c⟩ := hc'
  have hK0 : 0 ≤ |K| := abs_nonneg K
  filter_upwards [Metric.ball_mem_nhds s (lt_min hδ (lt_min hδ'
    (show (0 : ℝ) < ε / (2 * (|K| + 1)) by positivity)))] with u hu
  rw [Metric.mem_ball, Real.dist_eq, lt_min_iff, lt_min_iff] at hu
  obtain ⟨hu1, hu2, hu3⟩ := hu
  have h1 := hK u hu1
  have h2 : ‖xGrad b u (φ u s z) - xGrad b s z‖ < ε / 2 := by
    have := hδ'c (x := u) (by rwa [Real.dist_eq])
    rwa [dist_eq_norm, hself] at this
  have heq : vGrad b u (φ u s z) - vGrad b s (φ s s z) - (u - s) • -xGrad b s z =
      (vGrad b u (φ u s z) - vGrad b s z + (u - s) • xGrad b u (φ u s z)) -
        (u - s) • (xGrad b u (φ u s z) - xGrad b s z) := by
    rw [hself, smul_sub, smul_neg]; abel
  rw [heq, Real.norm_eq_abs]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul, Real.norm_eq_abs]
  have hus : |u - s| * |u - s| ≤ |u - s| * (ε / (2 * (|K| + 1))) :=
    mul_le_mul_of_nonneg_left hu3.le (abs_nonneg _)
  have hK' : K * (u - s) ^ 2 ≤ (|K| + 1) * (|u - s| * |u - s|) := by
    rw [abs_mul_abs_self, ← sq]
    exact mul_le_mul_of_nonneg_right (by linarith [le_abs_self K]) (sq_nonneg _)
  have hK'' : (|K| + 1) * (|u - s| * (ε / (2 * (|K| + 1)))) = |u - s| * (ε / 2) := by
    field_simp
  have h3 : |u - s| * ‖xGrad b u (φ u s z) - xGrad b s z‖ ≤ |u - s| * (ε / 2) :=
    mul_le_mul_of_nonneg_left h2.le (abs_nonneg _)
  have h4 := mul_le_mul_of_nonneg_left hus (show (0 : ℝ) ≤ |K| + 1 by positivity)
  linarith

/-! ## Joint differentiability of `ψ` (C4) -/

/-- **C4 (leaf, risk M)**: `ψ = ∇_v b` is jointly differentiable at every point of the window.

Informal proof (no joint continuity of `∇²b` needed): pull back by the flow,
`ψ̂(u, y) = ψ(u, φ_{u,0} y)`. Its time derivative is `-∇_x b_u(φ_{u,0} y)` (C3 with the group
law `IsVlasovCharacteristic.comp`), jointly continuous (`b` jointly `C¹`); for each `u` it is
`C¹` in `y` (`b_u ∈ C²`, `φ_{u,0} ∈ C²`, `char_c2`) with `y`-derivative continuous in `(u, y)`
(Hölder bounds of `VPBoundsLong.flow_holder`, `AdjointInput.char_init`); hence `ψ̂` is jointly
differentiable (`hasFDerivAt_uncurry_of_hasDerivAt_fst`, Infra/Flow/JointC2). Then
`ψ(u, w) = ψ̂(u, φ_{0,u} w)` with `(u, w) ↦ (u, φ_{0,u} w)` jointly `C¹`
(`IsVlasovCharacteristic.contDiff_one_initial`), and the chain rule applies. -/
theorem vGrad_differentiableAt_window {ω T : ℝ} (hω : ω ∈ ({1, -1} : Set ℝ)) (hT : 0 < T)
    {W : Phase → ℝ} {n : ℝ} {fin : Phase → ℝ} (hD : IsLongDatum W n fin) {Λ : ℝ}
    {f : ℝ → Phase → ℝ} (hf : IsClassicalVPSolution ω f) (h0 : f 0 = fin)
    {b : ℝ → Phase → ℝ} (hb : IsAdjointEquation ω f T b) (hbC : AdjointC2b T Λ b)
    {s : ℝ} (hs : s ∈ Set.Ioo (-1 : ℝ) (T + 1)) (z : Phase) :
    DifferentiableAt ℝ (fun q : ℝ × Phase => vGrad b q.1 q.2) (s, z) := by
  sorry

/-! ## The Taylor identity with `ℓ = b` (C5) -/

/-- `T_1 = ∑_i (b(z_i) - b(z̃_i) + ψ(z̃_i)·d_i)`, `d_i = ṽ_i - v_i` (`eq:taylor` with `ℓ = b_s`,
rev3 L1281, L2231; B.7.3). -/
noncomputable def T1fluct (b : ℝ → Phase → ℝ) (t : ℝ) {N : ℕ} (Z Zt : Config N) : ℝ :=
  ∑ i, (b t (Z i) - b t (Zt i) + inner ℝ (vGrad b t (Zt i)) ((Zt i).2 - (Z i).2))

/-- The quadratic remainder `∑_i ((D_vψ)(z̃_i) e_i - (D_xψ)(z̃_i) d_i)·d_i` (the second sum of
`taylorRHS` with `ψ = ∇_v b`; B.7.3). -/
noncomputable def quadFluct (b : ℝ → Phase → ℝ) (t : ℝ) {N : ℕ} (Zt : Config N)
    (dv ev : Fin N → Pos) : ℝ :=
  ∑ i, inner ℝ
    (fderiv ℝ (fun v : Pos => vGrad b t ((Zt i).1, v)) (Zt i).2 (ev i) -
      fderiv ℝ (fun x : Pos => vGrad b t (x, (Zt i).2)) (Zt i).1 (dv i))
    (dv i)

/-- **C5 (leaf, risk M)**: the Taylor identity with `ℓ = b` (rev3 L1281-1300, L2231-2234; analogue
of `taylor_identity`): along a particle trajectory `Z(s)` and a differentiable path `Z̃(s)` with
the same positions, `d/ds T_1 = fluctDerivLong(Z) - fluctDerivLong(Z̃) + quad`, i.e.
`𝓡(Z) + 𝔇_N T_1 = 𝓡(Z̃) + quad` for `𝓡 = -fluctDerivLong`.

Informal proof, `d_i = ṽ_i - v_i`, `e_i = ṽ_i' - E(x_i)`, `x̃_i = x_i`:
(i) `d/ds b_s(z_i) = -A(x_i) + ψ(z_i)·(F_i - E(x_i))` (`hasDerivAt_adjoint_particle_long`);
(ii) `d/ds b_s(z̃_i) = D b(s, z̃_i)(1, v_i, ṽ_i') = -A(x_i) - ∇_x b(z̃_i)·d_i + ψ(z̃_i)·e_i`
(chain rule, split `(1, v_i, ṽ_i') = (1, ṽ_i, E(x_i)) + (0, -d_i, e_i)`, the adjoint equation);
(iii) `d/ds ψ_s(z̃_i)·d_i = (Dψ(s, z̃_i)(1, v_i, ṽ_i'))·d_i + ψ(z̃_i)·(ṽ_i' - F_i)` with
`Dψ(s, z̃_i)(1, ṽ_i, E(x_i)) = -∇_x b_s(z̃_i)` (C3 and the chain rule along the characteristic,
using `hψ`), so `Dψ(s, z̃_i)(1, v_i, ṽ_i') = -∇_x b_s(z̃_i) - D_xψ d_i + D_vψ e_i`.
Summing (i) - (ii) + (iii): the `A(x_i)` and `∇_x b·d_i` terms cancel and
`ψ(z̃_i)·(e_i - (ṽ_i' - F_i)) = ψ(z̃_i)·(F_i - E(x_i))`; `F_i(Z̃) = F_i(Z)` since the forces
depend on positions only, and the mean terms `N ∫ A` of the two `fluctDerivLong` cancel. -/
theorem fluct_taylor_identity {ω T Λ : ℝ} (hω : ω ∈ ({1, -1} : Set ℝ)) (hT : 0 < T)
    {W : Phase → ℝ} {n : ℝ} {fin : Phase → ℝ} (hD : IsLongDatum W n fin)
    {f : ℝ → Phase → ℝ} (hf : IsClassicalVPSolution ω f) (h0 : f 0 = fin)
    {b : ℝ → Phase → ℝ} (hb : IsAdjointEquation ω f T b) (hbC : AdjointC2b T Λ b)
    {N : ℕ} {Kε : Pos → Pos} (Φ : ℝ → Config N → Config N) (hΦ : IsParticleFlow Kε Φ)
    (Z₀ : Config N) (Zt : ℝ → Config N) (t : ℝ) (ht : t ∈ Set.Ioo (-1 : ℝ) (T + 1))
    (hx : ∀ᶠ s in nhds t, ∀ i, (Zt s i).1 = (Φ s Z₀ i).1) (hZt : DifferentiableAt ℝ Zt t)
    (hψ : ∀ i, DifferentiableAt ℝ (fun p : ℝ × Phase => vGrad b p.1 p.2) (t, Zt t i)) :
    HasDerivAt (fun s => T1fluct b s (Φ s Z₀) (Zt s))
      (fluctDerivLong ω f b Kε t (Φ t Z₀) - fluctDerivLong ω f b Kε t (Zt t) +
        quadFluct b t (Zt t) (fun i => (Zt t i).2 - (Φ t Z₀ i).2)
          (fun i => deriv (fun s => (Zt s i).2) t - selfField ω f t (Zt t i).1)) t := by
  sorry

end CoulombCutoff
