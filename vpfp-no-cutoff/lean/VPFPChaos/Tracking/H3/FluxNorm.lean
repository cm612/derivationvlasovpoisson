module

public import VPFPChaos.Tracking.H3.FluxLq

/-!
# M6: norm bounds for the H3 flux representative

This file proves the `c`-part norm bound from the stopped bound `|c_i| ≤ B`
and sets up the projection/exchangeability reduction for the exterior `A`-part.
-/

@[expose] public section

namespace VPFPChaos.Tracking.H3

open CoulombCutoff MeasureTheory Set
open scoped NNReal ENNReal
open VPFPChaos.Tracking.Interface
open VPFPChaos.Tracking.Support

/-- Integrability of a nonnegative measurable function from finiteness of its
lower Lebesgue integral. -/
lemma trkH3_m6_integrable_of_lintegral_ofReal_ne_top
    {X : Type*} [MeasureSpace X] {f : X → ℝ}
    (hm : Measurable f) (hnn : ∀ x, 0 ≤ f x)
    (hfin : (∫⁻ x, ENNReal.ofReal (f x) ∂(volume : Measure X)) ≠ ⊤) :
    Integrable f (volume : Measure X) :=
  ⟨hm.aestronglyMeasurable,
    (MeasureTheory.hasFiniteIntegral_iff_ofReal
      (Filter.Eventually.of_forall hnn)).2 (lt_top_iff_ne_top.mpr hfin)⟩


/-- For a nonnegative measurable real function, `ofReal` of its Bochner
integral is at most the lower Lebesgue integral. -/
lemma trkH3_m6_ofReal_integral_le_lintegral
    {X : Type*} [MeasureSpace X] {f : X → ℝ}
    (hm : Measurable f) (hnn : ∀ x, 0 ≤ f x) :
    ENNReal.ofReal (∫ x, f x ∂(volume : Measure X)) ≤
      ∫⁻ x, ENNReal.ofReal (f x) ∂(volume : Measure X) := by
  by_cases hInt : Integrable f (volume : Measure X)
  · rw [MeasureTheory.ofReal_integral_eq_lintegral_ofReal hInt
      (Filter.Eventually.of_forall hnn)]
  · have hzero : ∫ x, f x ∂(volume : Measure X) = 0 := integral_undef hInt
    rw [hzero]
    simp

/-- The `c`-part of the canonical flux satisfies the exact `B Y_k` bound. -/
lemma trkH3_m6_fluxNorm_c_bound
    {φ : Pos → ℝ} (hφ : trkH3_Mollifier φ) {m : ℝ} {N : ℕ} (hN : 1 ≤ N)
    {b M0 T : ℝ} {E : ℝ → Pos → Pos} {n : ℕ} (k : ℕ) (hk : k ≤ n) {α : ℝ}
    {u : ℝ → Phase → ℝ} {Gfun : ℝ → Phase → Pos} {mfun : ℝ → ℝ}
    {fIn : Phase → ℝ} {W : Measure C(ℝ≥0, Pos)}
    {Z : Config n × Noise n → ℝ → Config n} {t s : ℝ} {q : ℕ} (hq2 : 2 ≤ q)
    (lam : ℝ → ℝ) {J : (Fin k → Phase) → Pos}
    (hJm : Measurable J)
    (hJbound : ∀ᵐ z ∂(volume : Measure (Fin k → Phase)),
      ‖J z‖ ≤ trkH3_B b N *
        trkH3_hdens φ m N b M0 T E k hk α u Gfun mfun fIn W Z t s z)
    (hYfin : (∫⁻ z : Fin k → Phase,
      ENNReal.ofReal ((Real.exp (lam s * trkH3_Hk φ N k z) *
        trkH3_hdens φ m N b M0 T E k hk α u Gfun mfun fIn W Z t s z) ^ q *
        trkH3_Wcal m q k z) ∂(volume : Measure (Fin k → Phase))) ≠ ⊤)
    (hB_nn : 0 ≤ trkH3_B b N) :
    trkH3_fluxNorm φ m N q lam s k J ≤
      trkH3_B b N *
        trkH3_Y φ m N b M0 T E k hk q α u Gfun mfun fIn W Z lam t s := by
  classical
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by norm_num : 0 < 2) hq2)
  let hd : (Fin k → Phase) → ℝ :=
    trkH3_hdens φ m N b M0 T E k hk α u Gfun mfun fIn W Z t s
  have hd_nn : ∀ z, 0 ≤ hd z := fun z => trkSupport_trkH3_hdens_nonneg φ m N b M0 T E
    k hk α u Gfun mfun fIn W Z t s z
  have hd_meas : Measurable hd :=
    trkSupport_trkH3_hdens_measurable φ m N b M0 T E k hk α u Gfun mfun fIn W Z t s
  have hHk_meas : Measurable (trkH3_Hk φ N k) := trkSupport_trkH3_Hk_measurable hφ hN k
  let Efac : (Fin k → Phase) → ℝ := fun z => Real.exp (lam s * trkH3_Hk φ N k z)
  have hEfac_meas : Measurable Efac :=
    Real.continuous_exp.measurable.comp (measurable_const.mul hHk_meas)
  let FJ : (Fin k → Phase) → ℝ := fun z => (Efac z * ‖J z‖) ^ q * trkH3_Wcal m q k z
  let FY : (Fin k → Phase) → ℝ := fun z => (Efac z * hd z) ^ q * trkH3_Wcal m q k z
  have hFY_nn : ∀ z, 0 ≤ FY z := fun z =>
    mul_nonneg (pow_nonneg (mul_nonneg (Real.exp_pos _).le (hd_nn z)) q)
      (trkH3_m6_Wcal_nonneg m q k z)
  have hFY_meas : Measurable FY := by
    have hW : Measurable (trkH3_Wcal m q k) := trkH3_m6_Wcal_measurable m q k
    exact ((hEfac_meas.mul hd_meas).pow_const q).mul hW
  have hFY_int : Integrable FY (volume : Measure (Fin k → Phase)) :=
    trkH3_m6_integrable_of_lintegral_ofReal_ne_top hFY_meas hFY_nn (by simpa [FY, Efac, hd] using hYfin)
  have hFJ_le : ∀ᵐ z ∂(volume : Measure (Fin k → Phase)),
      FJ z ≤ (trkH3_B b N) ^ q * FY z := by
    filter_upwards [hJbound] with z hz
    have hE_nn : 0 ≤ Efac z := (Real.exp_pos _).le
    have h1 : Efac z * ‖J z‖ ≤ trkH3_B b N * (Efac z * hd z) := by
      calc Efac z * ‖J z‖ ≤ Efac z * (trkH3_B b N * hd z) :=
            mul_le_mul_of_nonneg_left hz hE_nn
        _ = trkH3_B b N * (Efac z * hd z) := by ring
    have h2 : (Efac z * ‖J z‖) ^ q ≤
        (trkH3_B b N * (Efac z * hd z)) ^ q :=
      pow_le_pow_left₀ (mul_nonneg hE_nn (norm_nonneg _)) h1 q
    have h3 : (trkH3_B b N * (Efac z * hd z)) ^ q =
        (trkH3_B b N) ^ q * (Efac z * hd z) ^ q := mul_pow _ _ q
    calc FJ z = (Efac z * ‖J z‖) ^ q * trkH3_Wcal m q k z := rfl
      _ ≤ (trkH3_B b N) ^ q * ((Efac z * hd z) ^ q * trkH3_Wcal m q k z) := by
            rw [h3] at h2
            nlinarith [mul_le_mul_of_nonneg_right h2 (trkH3_m6_Wcal_nonneg m q k z)]
      _ = (trkH3_B b N) ^ q * FY z := by ring
  have hFJ_meas : Measurable FJ := by
    have hW : Measurable (trkH3_Wcal m q k) := trkH3_m6_Wcal_measurable m q k
    exact ((hEfac_meas.mul (continuous_norm.measurable.comp hJm)).pow_const q).mul hW
  have hFJ_nn : ∀ z, 0 ≤ FJ z := fun z =>
    mul_nonneg (pow_nonneg (mul_nonneg (Real.exp_pos _).le (norm_nonneg _)) q)
      (trkH3_m6_Wcal_nonneg m q k z)
  have hBJ_int : Integrable (fun z => (trkH3_B b N) ^ q * FY z)
      (volume : Measure (Fin k → Phase)) := hFY_int.const_mul _
  have hFJ_int : Integrable FJ (volume : Measure (Fin k → Phase)) := by
    refine Integrable.mono' hBJ_int hFJ_meas.aestronglyMeasurable ?_
    filter_upwards [hFJ_le] with z hz
    rw [Real.norm_of_nonneg (hFJ_nn z)]
    exact hz
  have hint_le : (∫ z, FJ z ∂(volume : Measure (Fin k → Phase))) ≤
      (∫ z, (trkH3_B b N) ^ q * FY z ∂(volume : Measure (Fin k → Phase))) :=
    integral_mono_ae hFJ_int hBJ_int hFJ_le
  have hint_nnFJ : 0 ≤ ∫ z, FJ z ∂(volume : Measure (Fin k → Phase)) :=
    integral_nonneg hFJ_nn
  have hint_nnFY : 0 ≤ ∫ z, FY z ∂(volume : Measure (Fin k → Phase)) :=
    integral_nonneg hFY_nn
  have hstep : (∫ z, FJ z ∂(volume : Measure (Fin k → Phase))) ^ (1 / (q : ℝ) : ℝ) ≤
      (trkH3_B b N) * (∫ z, FY z ∂(volume : Measure (Fin k → Phase))) ^ (1 / (q : ℝ) : ℝ) := by
    calc (∫ z, FJ z ∂(volume : Measure (Fin k → Phase))) ^ (1 / (q : ℝ) : ℝ)
        ≤ ((trkH3_B b N) ^ q *
            ∫ z, FY z ∂(volume : Measure (Fin k → Phase))) ^ (1 / (q : ℝ) : ℝ) := by
          refine Real.rpow_le_rpow hint_nnFJ ?_ (by positivity)
          simpa [integral_const_mul] using hint_le
      _ = ((trkH3_B b N) ^ q) ^ (1 / (q : ℝ) : ℝ) *
            (∫ z, FY z ∂(volume : Measure (Fin k → Phase))) ^ (1 / (q : ℝ) : ℝ) := by
          rw [Real.mul_rpow (pow_nonneg hB_nn q) hint_nnFY]
      _ = trkH3_B b N *
            (∫ z, FY z ∂(volume : Measure (Fin k → Phase))) ^ (1 / (q : ℝ) : ℝ) := by
          congr 1
          rw [← Real.rpow_natCast (trkH3_B b N) q, ← Real.rpow_mul hB_nn]
          rw [show (q : ℝ) * (1 / (q : ℝ)) = 1 by field_simp]
          rw [Real.rpow_one]
  have hfluxJ : trkH3_fluxNorm φ m N q lam s k J =
      (∫ z, FJ z ∂(volume : Measure (Fin k → Phase))) ^ (1 / (q : ℝ) : ℝ) := rfl
  have hYeq : trkH3_Y φ m N b M0 T E k hk q α u Gfun mfun fIn W Z lam t s =
      (∫ z, FY z ∂(volume : Measure (Fin k → Phase))) ^ (1 / (q : ℝ) : ℝ) := rfl
  rw [hfluxJ, hYeq]
  exact hstep

end VPFPChaos.Tracking.H3
