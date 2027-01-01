module

public import VPFPChaos.Tracking.A4.Measurability
public import VPFPChaos.Tracking.A4.BackwardLipschitz
public import VPFPChaos.Tracking.A4.KernelLocal

/-!
# A4 support: sharp pointwise integration bound for `G = ∇_v u`

For `g(v) = u(s,(x,v))`, the uniform-in-noise velocity Lipschitz estimate for the
reference endpoint and the local Lipschitz bound `trkA4_Ja_uniform_local_bound` give,
for every direction `ξ` and every `τ ≠ 0` of sufficiently small modulus,
`|(g(v+τξ)-g(v))/τ| ≤ C (t-s) ‖ξ‖ ∫_W ( (a+|y-X_t(x,v,w)|)^{-3} + δ ) dW(w)`.
Letting `τ → 0` (and then `δ → 0`) bounds the directional derivative of `u` at any
differentiable point by the averaged cubic kernel evaluated at the *unperturbed*
endpoint.  This is the sharp pointwise form of the first `eq:back` estimate; it is
obtained without differentiating the flow or assuming `C¹` regularity of the field.
-/

@[expose] public section

namespace VPFPChaos.Tracking.A4

open CoulombCutoff MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open VPFPChaos.Tracking.Interface

/-- At time `s` the reference endpoint is the initial phase. -/
lemma trkA4_end_self {ν T : ℝ} {E : ℝ → Pos → Pos} {W : Measure C(ℝ≥0, Pos)}
    {Φ : ℝ → ℝ → Phase → C(ℝ≥0, Pos) → ℝ → Phase}
    (hΦ : trkA4_Flow ν T E W Φ) {s : ℝ} (hs : 0 ≤ s) (hsT : s ≤ T)
    (w : C(ℝ≥0, Pos)) (z : Phase) :
    trkA4_end Φ w s s z = z := by
  have h := hΦ.isRefFrom s s hs le_rfl hsT z w
  exact h.start

/-- The averaged cubic kernel at the unperturbed endpoint is `W`-integrable. -/
lemma trkA4_kernel_at_endpoint_integrable {ν T : ℝ} {E : ℝ → Pos → Pos}
    {W : Measure C(ℝ≥0, Pos)} (hW : IsWienerMeasure W)
    {Φ : ℝ → ℝ → Phase → C(ℝ≥0, Pos) → ℝ → Phase}
    (hΦ : trkA4_Flow ν T E W Φ) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (htT : t ≤ T)
    {a : ℝ} (ha : 0 < a) (y : Pos) (z : Phase) :
    Integrable (fun w : C(ℝ≥0, Pos) =>
      (a + ‖y - (trkA4_end Φ w s t z).1‖) ^ (-(3 : ℝ))) W := by
  have : IsProbabilityMeasure W := hW.isProbabilityMeasure
  have hae0 : AEMeasurable (fun w : C(ℝ≥0, Pos) => (Φ s t z w) t) W :=
    hΦ.aemeasurable s t hs hst htT z
  have hae : AEMeasurable (fun w : C(ℝ≥0, Pos) => (trkA4_end Φ w s t z).1) W := by
    have h := continuous_fst.measurable.comp_aemeasurable hae0
    simpa [trkA4_end, Function.comp_def] using h
  have hcont : Continuous (fun q : Pos => (a + ‖y - q‖) ^ (-(3 : ℝ))) := by
    have hnorm : Continuous (fun q : Pos => a + ‖y - q‖) :=
      continuous_const.add (continuous_norm.comp (continuous_const.sub continuous_id))
    exact hnorm.rpow_const (fun q => Or.inl (ne_of_gt (by
      have := norm_nonneg (y - q); linarith)))
  have hmeas : AEStronglyMeasurable (fun w : C(ℝ≥0, Pos) =>
      (a + ‖y - (trkA4_end Φ w s t z).1‖) ^ (-(3 : ℝ))) W :=
    (hcont.measurable.comp_aemeasurable hae).aestronglyMeasurable
  refine Integrable.of_bound hmeas (a ^ (-(3 : ℝ))) ?_
  refine Filter.Eventually.of_forall (fun w => ?_)
  have hbase : a ≤ a + ‖y - (trkA4_end Φ w s t z).1‖ := by
    linarith [norm_nonneg (y - (trkA4_end Φ w s t z).1)]
  have hpow : (a + ‖y - (trkA4_end Φ w s t z).1‖) ^ (-(3 : ℝ)) ≤
      a ^ (-(3 : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos ha hbase (by norm_num)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (by linarith [norm_nonneg (y - (trkA4_end Φ w s t z).1)]) _)]
  exact hpow

/-- Uniform difference-quotient bound for `u` in a direction `ξ`, with constant
depending only on `φ`, `C₀`, `T`. -/
lemma trkA4_u_difference_bound_uniform {φ : Pos → ℝ} (hφ : trkA4_Mollifier φ)
    (T C₀ : ℝ) (hT : 0 ≤ T) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (ν : ℝ), 0 ≤ ν →
      ∀ (E : ℝ → Pos → Pos),
        Measurable (fun p : ℝ × Pos => E p.1 p.2) →
        (∀ t ∈ Icc (0 : ℝ) T, ∀ x : Pos, ‖E t x‖ ≤ C₀) →
        (∀ t ∈ Icc (0 : ℝ) T, ∀ x y : Pos, ‖E t x - E t y‖ ≤ C₀ * ‖x - y‖) →
      ∀ (s t : ℝ), 0 ≤ s → s ≤ t → t ≤ T → 0 < t - s →
      ∀ (W : Measure C(ℝ≥0, Pos)), IsWienerMeasure W →
      ∀ (Φ : ℝ → ℝ → Phase → C(ℝ≥0, Pos) → ℝ → Phase),
        trkA4_Flow ν T E W Φ →
      ∀ (y : Pos) (k : Fin 3) (a : ℝ), 0 < a → ∀ (x v ξ : Pos),
      ∀ δ : ℝ, 0 < δ → ∃ τ0 : ℝ, 0 < τ0 ∧ ∀ τ : ℝ,
      0 < |τ| → |τ| < τ0 →
        |(trkA4_u φ a W Φ s t y k (x, v + τ • ξ) -
            trkA4_u φ a W Φ s t y k (x, v)) / τ| ≤
          C * (t - s) * ‖ξ‖ *
            (∫ w : C(ℝ≥0, Pos),
              ((a + ‖y - (trkA4_end Φ w s t (x, v)).1‖) ^ (-(3 : ℝ)) + δ) ∂W) := by
  obtain ⟨CJ, hCJ0, hCJ⟩ := trkA4_Ja_uniform_local_bound hφ
  obtain ⟨Cb, hCb0, hCb⟩ := trkA4_Ja_bound hφ
  let Kv : ℝ := Real.exp (C₀ * T ^ 2)
  have hKv0 : 0 ≤ Kv := (Real.exp_pos _).le
  refine ⟨CJ * Kv, mul_nonneg hCJ0 hKv0, ?_⟩
  intro ν hν E hE_meas hE_bdd hE_lip s t hs hst htT hpos W hW Φ hΦ y k a ha x v ξ δ hδ
  classical
  have : IsProbabilityMeasure W := hW.isProbabilityMeasure
  have hC₀ : 0 ≤ C₀ := (norm_nonneg (E 0 0)).trans (hE_bdd 0 ⟨le_rfl, hT⟩ 0)
  obtain ⟨ρ, hρpos, hρ⟩ := hCJ a ha y k δ hδ
  set τ0 : ℝ := ρ / (Kv * (t - s) * (‖ξ‖ + 1)) with hτ0def
  have hτ0pos : 0 < τ0 := by
    rw [hτ0def]
    have hxi1 : 0 < ‖ξ‖ + 1 := by linarith [norm_nonneg ξ]
    positivity
  refine ⟨τ0, hτ0pos, fun τ hτne hτlt => ?_⟩
  let z0 : Phase := (x, v)
  let zτ : Phase := (x, v + τ • ξ)
  let F0 : C(ℝ≥0, Pos) → ℝ := fun w =>
    trkA4_Ja φ a y ((trkA4_end Φ w s t z0).1) k
  let Fτ : C(ℝ≥0, Pos) → ℝ := fun w =>
    trkA4_Ja φ a y ((trkA4_end Φ w s t zτ).1) k
  have hF0_int : Integrable F0 W := by
    refine Integrable.of_bound
      (trkA4_u_integrand_aemeasurable hφ ha hΦ hs hst htT y k z0).aestronglyMeasurable
      (Cb * a ^ (-(2 : ℝ))) (Filter.Eventually.of_forall fun w => ?_)
    exact hCb a ha y ((trkA4_end Φ w s t z0).1) k
  have hFτ_int : Integrable Fτ W := by
    refine Integrable.of_bound
      (trkA4_u_integrand_aemeasurable hφ ha hΦ hs hst htT y k zτ).aestronglyMeasurable
      (Cb * a ^ (-(2 : ℝ))) (Filter.Eventually.of_forall fun w => ?_)
    exact hCb a ha y ((trkA4_end Φ w s t zτ).1) k
  -- quotient equals the integral of quotient integrands
  have hquot_eq : (trkA4_u φ a W Φ s t y k zτ -
      trkA4_u φ a W Φ s t y k z0) / τ =
      ∫ w : C(ℝ≥0, Pos), (Fτ w - F0 w) / τ ∂W := by
    rw [trkA4_u_apply, trkA4_u_apply]
    have hsub : (∫ w, Fτ w ∂W) - (∫ w, F0 w ∂W) =
        ∫ w, (Fτ w - F0 w) ∂W := (integral_sub hFτ_int hF0_int).symm
    rw [hsub]
    rw [div_eq_mul_inv]
    have hint_mul : (∫ w : C(ℝ≥0, Pos), (Fτ w - F0 w) ∂W) * τ⁻¹ =
        ∫ w : C(ℝ≥0, Pos), (Fτ w - F0 w) * τ⁻¹ ∂W := by
      rw [MeasureTheory.integral_mul_const]
    rw [hint_mul]
    apply integral_congr_ae
    filter_upwards with w
    rw [div_eq_mul_inv]
  -- pointwise bound on each quotient
  have hpoint : ∀ w : C(ℝ≥0, Pos),
      |(Fτ w - F0 w) / τ| ≤
        (CJ * Kv * (t - s) * ‖ξ‖) *
          ((a + ‖y - (trkA4_end Φ w s t z0).1‖) ^ (-(3 : ℝ)) + δ) := by
    intro w
    have hend := trkA4_end_velocity_lipschitz hT hν hE_meas hE_bdd hE_lip hΦ w hs hst htT
      x v (v + τ • ξ)
    have hdiff_eq : ‖(trkA4_end Φ w s t zτ).1 - (trkA4_end Φ w s t z0).1‖ ≤
        Kv * (t - s) * |τ| * ‖ξ‖ := by
      have hveq : v - (v + τ • ξ) = -(τ • ξ) := by abel
      have hnormv : ‖v - (v + τ • ξ)‖ = |τ| * ‖ξ‖ := by
        rw [hveq, norm_neg, norm_smul, Real.norm_eq_abs]
      have h := hend
      rw [hnormv] at h
      have h' : ‖(trkA4_end Φ w s t zτ).1 - (trkA4_end Φ w s t z0).1‖ ≤
          Kv * (t - s) * (|τ| * ‖ξ‖) := by
        rw [norm_sub_rev]
        simpa [Kv, zτ, z0] using h
      calc ‖(trkA4_end Φ w s t zτ).1 - (trkA4_end Φ w s t z0).1‖
          ≤ Kv * (t - s) * (|τ| * ‖ξ‖) := h'
        _ = Kv * (t - s) * |τ| * ‖ξ‖ := by ring
    have hsmall : ‖(trkA4_end Φ w s t zτ).1 - (trkA4_end Φ w s t z0).1‖ < ρ := by
      have hden : 0 < Kv * (t - s) := mul_pos (Real.exp_pos _) hpos
      have hKvne : Kv ≠ 0 := (Real.exp_pos _).ne'
      have hxi1 : 0 < ‖ξ‖ + 1 := by linarith [norm_nonneg ξ]
      have hlt1 : Kv * (t - s) * |τ| * (‖ξ‖ + 1) <
          Kv * (t - s) * τ0 * (‖ξ‖ + 1) := by
        have h := mul_lt_mul_of_pos_left hτlt (mul_pos hden hxi1)
        -- h : (Kv*(t-s)*(‖ξ‖+1))*|τ| < (Kv*(t-s)*(‖ξ‖+1))*τ0
        nlinarith [h]
      have hcancel : Kv * (t - s) * τ0 * (‖ξ‖ + 1) = ρ := by
        rw [hτ0def]
        field_simp [hden.ne', hxi1.ne', hKvne]
      calc ‖(trkA4_end Φ w s t zτ).1 - (trkA4_end Φ w s t z0).1‖
          ≤ Kv * (t - s) * |τ| * ‖ξ‖ := hdiff_eq
        _ ≤ Kv * (t - s) * |τ| * (‖ξ‖ + 1) := by
            have h0 : 0 ≤ Kv * (t - s) * |τ| := by positivity
            gcongr
            linarith
        _ < Kv * (t - s) * τ0 * (‖ξ‖ + 1) := hlt1
        _ = ρ := hcancel
    have hloc := hρ ((trkA4_end Φ w s t z0).1) ((trkA4_end Φ w s t zτ).1) hsmall
    have hloc' := hloc
    -- symmetrize and divide
    have hloc2 : |Fτ w - F0 w| ≤
        CJ * ((a + ‖y - (trkA4_end Φ w s t z0).1‖) ^ (-(3 : ℝ)) + δ) *
          ‖(trkA4_end Φ w s t zτ).1 - (trkA4_end Φ w s t z0).1‖ := by
      simpa [Fτ, F0, zτ, z0] using hloc
    have hdiv : |(Fτ w - F0 w) / τ| = |Fτ w - F0 w| / |τ| := by
      rw [abs_div]
    have hτpos : 0 < |τ| := hτne
    rw [hdiv]
    have hval_nn : 0 ≤ (a + ‖y - (trkA4_end Φ w s t z0).1‖) ^ (-(3 : ℝ)) + δ := by
      have h1 : 0 ≤ (a + ‖y - (trkA4_end Φ w s t z0).1‖) ^ (-(3 : ℝ)) :=
        Real.rpow_nonneg (by linarith [norm_nonneg (y - (trkA4_end Φ w s t z0).1)]) _
      linarith
    calc |Fτ w - F0 w| / |τ|
        ≤ (CJ * ((a + ‖y - (trkA4_end Φ w s t z0).1‖) ^ (-(3 : ℝ)) + δ) *
            ‖(trkA4_end Φ w s t zτ).1 - (trkA4_end Φ w s t z0).1‖) / |τ| := by
          exact div_le_div_of_nonneg_right hloc2 hτpos.le
      _ ≤ (CJ * ((a + ‖y - (trkA4_end Φ w s t z0).1‖) ^ (-(3 : ℝ)) + δ) *
            (Kv * (t - s) * |τ| * ‖ξ‖)) / |τ| := by
          refine div_le_div_of_nonneg_right ?_ hτpos.le
          exact mul_le_mul_of_nonneg_left hdiff_eq (mul_nonneg hCJ0 hval_nn)
      _ = (CJ * Kv * (t - s) * ‖ξ‖) *
            ((a + ‖y - (trkA4_end Φ w s t z0).1‖) ^ (-(3 : ℝ)) + δ) := by
          field_simp [hτpos.ne']
  -- integrate the pointwise bound
  let B : C(ℝ≥0, Pos) → ℝ := fun w =>
    (a + ‖y - (trkA4_end Φ w s t z0).1‖) ^ (-(3 : ℝ)) + δ
  have hB_int : Integrable B W := by
    have h1 := trkA4_kernel_at_endpoint_integrable hW hΦ hs hst htT ha y z0
    exact h1.add (integrable_const δ)
  have hB_nonneg : ∀ w, 0 ≤ B w := by
    intro w
    have h1 : 0 ≤ (a + ‖y - (trkA4_end Φ w s t z0).1‖) ^ (-(3 : ℝ)) :=
      Real.rpow_nonneg (by linarith [norm_nonneg (y - (trkA4_end Φ w s t z0).1)]) _
    dsimp [B]; linarith
  have hG_int : Integrable (fun w => |(Fτ w - F0 w) / τ|) W := by
    refine Integrable.of_bound ?_ ((CJ * Kv * (t - s) * ‖ξ‖) * (a ^ (-(3 : ℝ)) + δ)) ?_
    · have hmeasFτ : AEStronglyMeasurable (fun w => (Fτ w - F0 w) / τ) W :=
        (((trkA4_u_integrand_aemeasurable hφ ha hΦ hs hst htT y k zτ).sub
          (trkA4_u_integrand_aemeasurable hφ ha hΦ hs hst htT y k z0)).div_const τ).aestronglyMeasurable
      exact hmeasFτ.norm
    · refine Filter.Eventually.of_forall (fun w => ?_)
      rw [Real.norm_of_nonneg (abs_nonneg _)]
      have hval : (a + ‖y - (trkA4_end Φ w s t z0).1‖) ^ (-(3 : ℝ)) ≤ a ^ (-(3 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos ha
          (by linarith [norm_nonneg (y - (trkA4_end Φ w s t z0).1)]) (by norm_num)
      have hcoef_nn : 0 ≤ CJ * Kv * (t - s) * ‖ξ‖ := by
        have := norm_nonneg ξ; positivity
      calc |(Fτ w - F0 w) / τ|
          ≤ (CJ * Kv * (t - s) * ‖ξ‖) * B w := hpoint w
        _ ≤ (CJ * Kv * (t - s) * ‖ξ‖) * (a ^ (-(3 : ℝ)) + δ) := by
            gcongr
            dsimp [B]; linarith
  calc |(trkA4_u φ a W Φ s t y k zτ - trkA4_u φ a W Φ s t y k z0) / τ|
      = |∫ w, (Fτ w - F0 w) / τ ∂W| := by rw [hquot_eq]
    _ ≤ ∫ w, |(Fτ w - F0 w) / τ| ∂W := by
        have h := norm_integral_le_integral_norm
          (fun w : C(ℝ≥0, Pos) => (Fτ w - F0 w) / τ) (μ := W)
        simpa only [Real.norm_eq_abs] using h
    _ ≤ ∫ w, (CJ * Kv * (t - s) * ‖ξ‖) * B w ∂W := by
        refine integral_mono hG_int (hB_int.const_mul _) (fun w => ?_)
        exact hpoint w
    _ = (CJ * Kv * (t - s) * ‖ξ‖) * ∫ w, B w ∂W := by
        rw [integral_const_mul]
    _ = CJ * Kv * (t - s) * ‖ξ‖ *
          ∫ w, ((a + ‖y - (trkA4_end Φ w s t z0).1‖) ^ (-(3 : ℝ)) + δ) ∂W := by
        ring
    _ = (CJ * Kv) * (t - s) * ‖ξ‖ *
          ∫ w, ((a + ‖y - (trkA4_end Φ w s t z0).1‖) ^ (-(3 : ℝ)) + δ) ∂W := by
        ring

/-- Uniform sharp directional derivative bound for `u` in its velocity variable. -/
lemma trkA4_u_fderiv_le_integral_uniform {φ : Pos → ℝ} (hφ : trkA4_Mollifier φ)
    (T C₀ : ℝ) (hT : 0 ≤ T) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (ν : ℝ), 0 ≤ ν →
      ∀ (E : ℝ → Pos → Pos),
        Measurable (fun p : ℝ × Pos => E p.1 p.2) →
        (∀ t ∈ Icc (0 : ℝ) T, ∀ x : Pos, ‖E t x‖ ≤ C₀) →
        (∀ t ∈ Icc (0 : ℝ) T, ∀ x y : Pos, ‖E t x - E t y‖ ≤ C₀ * ‖x - y‖) →
      ∀ (s t : ℝ), 0 ≤ s → s ≤ t → t ≤ T → 0 < t - s →
      ∀ (W : Measure C(ℝ≥0, Pos)), IsWienerMeasure W →
      ∀ (Φ : ℝ → ℝ → Phase → C(ℝ≥0, Pos) → ℝ → Phase),
        trkA4_Flow ν T E W Φ →
      ∀ (y : Pos) (k : Fin 3) (a : ℝ), 0 < a → ∀ (x v ξ : Pos),
      |fderiv ℝ (fun v : Pos => trkA4_u φ a W Φ s t y k (x, v)) v ξ| ≤
        C * (t - s) * ‖ξ‖ *
          ∫ w : C(ℝ≥0, Pos),
            (a + ‖y - (trkA4_end Φ w s t (x, v)).1‖) ^ (-(3 : ℝ)) ∂W := by
  obtain ⟨C, hC0, hC⟩ := trkA4_u_difference_bound_uniform hφ T C₀ hT
  refine ⟨C, hC0, ?_⟩
  intro ν hν E hE_meas hE_bdd hE_lip s t hs hst htT hpos W hW Φ hΦ y k a ha x v ξ
  classical
  have : IsProbabilityMeasure W := hW.isProbabilityMeasure
  let g : Pos → ℝ := fun v => trkA4_u φ a W Φ s t y k (x, v)
  let val : C(ℝ≥0, Pos) → ℝ := fun w =>
    (a + ‖y - (trkA4_end Φ w s t (x, v)).1‖) ^ (-(3 : ℝ))
  have hval_int : Integrable val W :=
    trkA4_kernel_at_endpoint_integrable hW hΦ hs hst htT ha y (x, v)
  have hval_nn : ∀ w, 0 ≤ val w := by
    intro w
    exact Real.rpow_nonneg (by linarith [norm_nonneg (y - (trkA4_end Φ w s t (x, v)).1)]) _
  have hval_nonneg_int : 0 ≤ ∫ w, val w ∂W :=
    integral_nonneg (fun w => hval_nn w)
  let A : ℝ := C * (t - s) * ‖ξ‖ * ∫ w, val w ∂W
  have hA_nn : 0 ≤ A := by
    have hxi : 0 ≤ ‖ξ‖ := norm_nonneg ξ
    have hh : 0 ≤ t - s := hpos.le
    dsimp [A]
    positivity
  by_cases hd : DifferentiableAt ℝ g v
  · -- differentiable case: control the derivative by the difference quotients
    have hlin : HasDerivAt (fun τ : ℝ => v + τ • ξ) ξ 0 := by
      have h := (hasDerivAt_id (𝕜 := ℝ) (0 : ℝ)).smul_const ξ
      have h' := h.const_add v
      simpa using h'
    have hd' : HasFDerivAt g (fderiv ℝ g v) (v + (0 : ℝ) • ξ) := by
      simpa using hd.hasFDerivAt
    have hcomp := hd'.comp_hasDerivAt 0 hlin
    have hcomp' : HasDerivAt (fun τ : ℝ => g (v + τ • ξ)) (fderiv ℝ g v ξ) 0 := by
      simpa [Function.comp_def, g] using hcomp
    have htend := hcomp'.tendsto_slope_zero
    have htend2 : Tendsto (fun τ : ℝ => (g (v + τ • ξ) - g v) / τ)
        (𝓝[≠] (0 : ℝ)) (𝓝 (fderiv ℝ g v ξ)) := by
      simpa [smul_eq_mul, div_eq_mul_inv, sub_eq_add_neg, mul_comm] using htend
    have htend_abs : Tendsto (fun τ : ℝ => |(g (v + τ • ξ) - g v) / τ|)
        (𝓝[≠] (0 : ℝ)) (𝓝 |fderiv ℝ g v ξ|) :=
      (continuous_abs.tendsto (fderiv ℝ g v ξ)).comp htend2
    have hmain : ∀ δ : ℝ, 0 < δ →
        |fderiv ℝ g v ξ| ≤ C * (t - s) * ‖ξ‖ * (∫ w, val w ∂W + δ) := by
      intro δ hδ
      obtain ⟨τ0, hτ0pos, hτ0⟩ := hC ν hν E hE_meas hE_bdd hE_lip s t hs hst htT hpos W hW Φ hΦ y k a ha x v ξ δ hδ
      have hval_add : (∫ w, (val w + δ) ∂W) = (∫ w, val w ∂W) + δ := by
        rw [integral_add hval_int (integrable_const δ), integral_const, smul_eq_mul,
          probReal_univ, one_mul]
      have hbound_event : ∀ᶠ τ : ℝ in 𝓝[≠] (0 : ℝ),
          |(g (v + τ • ξ) - g v) / τ| ≤
            C * (t - s) * ‖ξ‖ * (∫ w, val w ∂W + δ) := by
        have hopen : ∀ᶠ τ : ℝ in 𝓝[≠] (0 : ℝ), |τ| < τ0 := by
          refine eventually_nhdsWithin_of_eventually_nhds ?_
          exact (isOpen_lt continuous_abs continuous_const).mem_nhds (by
            simpa using hτ0pos)
        have hnonzero : ∀ᶠ τ : ℝ in 𝓝[≠] (0 : ℝ), 0 < |τ| := by
          filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := {x | x ≠ 0})] with τ hτ
          exact abs_pos.mpr hτ
        filter_upwards [hopen, hnonzero] with τ hτlt hτpos
        have h := hτ0 τ hτpos hτlt
        have h' : |(trkA4_u φ a W Φ s t y k (x, v + τ • ξ) -
            trkA4_u φ a W Φ s t y k (x, v)) / τ| ≤
            C * (t - s) * ‖ξ‖ * (∫ w, (val w + δ) ∂W) := by
          simpa [val] using h
        calc |(g (v + τ • ξ) - g v) / τ|
            = |(trkA4_u φ a W Φ s t y k (x, v + τ • ξ) -
                trkA4_u φ a W Φ s t y k (x, v)) / τ| := rfl
          _ ≤ C * (t - s) * ‖ξ‖ * (∫ w, (val w + δ) ∂W) := h'
          _ = C * (t - s) * ‖ξ‖ * (∫ w, val w ∂W + δ) := by rw [hval_add]
      exact le_of_tendsto htend_abs hbound_event
    -- send `δ → 0`
    apply le_of_forall_pos_le_add
    intro ε hε
    have hden_pos : 0 < C * (t - s) * ‖ξ‖ + 1 := by
      have hxi : 0 ≤ ‖ξ‖ := norm_nonneg ξ
      have hh : 0 ≤ t - s := hpos.le
      positivity
    set δ : ℝ := ε / (C * (t - s) * ‖ξ‖ + 1) with hδdef
    have hδpos : 0 < δ := by positivity
    have hle := hmain δ hδpos
    have hfrac : C * (t - s) * ‖ξ‖ * δ ≤ ε := by
      rw [hδdef]
      have hcoef : 0 ≤ C * (t - s) * ‖ξ‖ := by
        have hxi : 0 ≤ ‖ξ‖ := norm_nonneg ξ
        have hh : 0 ≤ t - s := hpos.le
        positivity
      rw [mul_div_assoc', div_le_iff₀ hden_pos]
      nlinarith
    calc |fderiv ℝ g v ξ| ≤ C * (t - s) * ‖ξ‖ * (∫ w, val w ∂W + δ) := hle
      _ = A + C * (t - s) * ‖ξ‖ * δ := by
          dsimp [A]; ring
      _ ≤ A + ε := by linarith
  · -- non-differentiable case: `fderiv` is zero
    have hzero : fderiv ℝ g v = 0 := fderiv_zero_of_not_differentiableAt hd
    rw [hzero]
    simp only [zero_apply, abs_zero]
    simpa only [A] using hA_nn

/-- Uniform pointwise gradient bound for `G = ∇_v u` against the averaged cubic
kernel at the unperturbed reference endpoint, with constant depending only on
`φ`, `C₀`, `T`. -/
lemma trkA4_G_norm_le_kernel_integral_uniform {φ : Pos → ℝ} (hφ : trkA4_Mollifier φ)
    (T C₀ : ℝ) (hT : 0 ≤ T) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (ν : ℝ), 0 ≤ ν →
      ∀ (E : ℝ → Pos → Pos),
        Measurable (fun p : ℝ × Pos => E p.1 p.2) →
        (∀ t ∈ Icc (0 : ℝ) T, ∀ x : Pos, ‖E t x‖ ≤ C₀) →
        (∀ t ∈ Icc (0 : ℝ) T, ∀ x y : Pos, ‖E t x - E t y‖ ≤ C₀ * ‖x - y‖) →
      ∀ (s t : ℝ), 0 ≤ s → s ≤ t → t ≤ T → 0 < t - s →
      ∀ (W : Measure C(ℝ≥0, Pos)), IsWienerMeasure W →
      ∀ (Φ : ℝ → ℝ → Phase → C(ℝ≥0, Pos) → ℝ → Phase),
        trkA4_Flow ν T E W Φ →
      ∀ (y : Pos) (k : Fin 3) (a : ℝ), 0 < a → ∀ z : Phase,
        ‖trkA4_G φ a W Φ s t y k z‖ ≤
          C * (t - s) *
            ∫ w : C(ℝ≥0, Pos),
              (a + ‖y - (trkA4_end Φ w s t z).1‖) ^ (-(3 : ℝ)) ∂W := by
  obtain ⟨C, hC0, hC⟩ := trkA4_u_fderiv_le_integral_uniform hφ T C₀ hT
  refine ⟨C, hC0, ?_⟩
  intro ν hν E hE_meas hE_bdd hE_lip s t hs hst htT hpos W hW Φ hΦ y k a ha z
  let g : Pos → ℝ := fun v => trkA4_u φ a W Φ s t y k (z.1, v)
  let I : ℝ := ∫ w : C(ℝ≥0, Pos),
    (a + ‖y - (trkA4_end Φ w s t z).1‖) ^ (-(3 : ℝ)) ∂W
  have hI_nn : 0 ≤ I := by
    dsimp [I]
    refine integral_nonneg (fun w => ?_)
    exact Real.rpow_nonneg (by linarith [norm_nonneg (y - (trkA4_end Φ w s t z).1)]) _
  have hK_nn : 0 ≤ C * (t - s) * I := by
    have hxi : 0 ≤ t - s := hpos.le
    positivity
  have hop : ‖fderiv ℝ g z.2‖ ≤ C * (t - s) * I := by
    refine ContinuousLinearMap.opNorm_le_bound _ hK_nn (fun ξ => ?_)
    rw [Real.norm_eq_abs]
    have h := hC ν hν E hE_meas hE_bdd hE_lip s t hs hst htT hpos W hW Φ hΦ y k a ha z.1 z.2 ξ
    have h' : |fderiv ℝ g z.2 ξ| ≤ C * (t - s) * ‖ξ‖ * I := by
      simpa [g, I] using h
    have h2 : C * (t - s) * ‖ξ‖ * I = C * (t - s) * I * ‖ξ‖ := by ring
    simpa [h2] using h'
  have hgrad : ‖trkA4_G φ a W Φ s t y k z‖ = ‖gradient g z.2‖ := rfl
  rw [hgrad, trkA4_norm_gradient_eq]
  simpa [g, I] using hop

end VPFPChaos.Tracking.A4
