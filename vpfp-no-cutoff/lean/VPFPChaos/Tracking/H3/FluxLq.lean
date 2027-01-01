module

public import VPFPChaos.Tracking.H3.FluxH3
public import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-!
# M6: real `L^q` calculus for the H3 flux norms
-/

@[expose] public section

namespace VPFPChaos.Tracking.H3

open CoulombCutoff MeasureTheory Set
open scoped NNReal ENNReal
open VPFPChaos.Tracking.Interface
open VPFPChaos.Tracking.Support

/-- The spatial-weight measure `Wcal m q k · volume`. -/
noncomputable def trkH3_m6_weightMeasure (m : ℝ) (q k : ℕ) :
    Measure (Fin k → Phase) :=
  (volume : Measure (Fin k → Phase)).withDensity
    (fun z => ENNReal.ofReal (trkH3_Wcal m q k z))

lemma trkH3_m6_Wcal_nonneg (m : ℝ) (q k : ℕ) (z : Fin k → Phase) :
    0 ≤ trkH3_Wcal m q k z := by
  unfold trkH3_Wcal
  exact Finset.prod_nonneg fun i _ => Real.rpow_nonneg (by positivity) _

lemma trkH3_m6_Wcal_measurable (m : ℝ) (q k : ℕ) :
    Measurable (trkH3_Wcal m q k) :=
  (trkH3_Wcal_continuous m q k).measurable

/-- `ofReal (trkH3_fluxNorm ... J)` equals the `eLpNorm'` of
`z ↦ exp (λ(s) 𝔥_k(z)) ‖J z‖` with respect to `Wcal m q k · volume`. -/
lemma trkH3_m6_ofReal_fluxNorm_eq_eLpNorm'
    {φ : Pos → ℝ} (hφ : trkH3_Mollifier φ) {m : ℝ} {N : ℕ} (hN : 1 ≤ N)
    {q : ℕ} (hq2 : 2 ≤ q) (lam s : ℝ) (k : ℕ) {J : (Fin k → Phase) → Pos}
    (hJm : Measurable J)
    (hInt : Integrable (fun z : Fin k → Phase =>
      (Real.exp (lam * trkH3_Hk φ N k z) * ‖J z‖) ^ q *
        trkH3_Wcal m q k z) (volume : Measure (Fin k → Phase))) :
    ENNReal.ofReal (trkH3_fluxNorm φ m N q (fun _ : ℝ => lam) s k J) =
      eLpNorm' (fun z : Fin k → Phase =>
        Real.exp (lam * trkH3_Hk φ N k z) * ‖J z‖) (q : ℝ)
        (trkH3_m6_weightMeasure m q k) := by
  classical
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by norm_num : 0 < 2) hq2)
  let F : (Fin k → Phase) → ℝ := fun z =>
    Real.exp (lam * trkH3_Hk φ N k z) * ‖J z‖
  let W : (Fin k → Phase) → ℝ := fun z => trkH3_Wcal m q k z
  have hW_nn : ∀ z, 0 ≤ W z := trkH3_m6_Wcal_nonneg m q k
  have hW_meas : Measurable W := trkH3_m6_Wcal_measurable m q k
  have hF_nn : ∀ z, 0 ≤ F z := fun z => mul_nonneg (Real.exp_pos _).le (norm_nonneg _)
  have hHk_meas : Measurable (trkH3_Hk φ N k) :=
    trkSupport_trkH3_Hk_measurable hφ hN k
  have hF_meas : Measurable F :=
    (Real.continuous_exp.measurable.comp
      ((measurable_const.mul hHk_meas))).mul
      (continuous_norm.measurable.comp hJm)
  have hInt' : Integrable (fun z => F z ^ q * W z) (volume : Measure (Fin k → Phase)) := by
    simpa [F, W] using hInt
  have hFqW_nn : ∀ z, 0 ≤ F z ^ q * W z := fun z =>
    mul_nonneg (pow_nonneg (hF_nn z) q) (hW_nn z)
  have hint_nn : 0 ≤ ∫ z, F z ^ q * W z ∂(volume : Measure (Fin k → Phase)) :=
    integral_nonneg hFqW_nn
  have hLHS : ENNReal.ofReal (trkH3_fluxNorm φ m N q (fun _ : ℝ => lam) s k J) =
      (∫⁻ z, ENNReal.ofReal (F z ^ q * W z)
        ∂(volume : Measure (Fin k → Phase))) ^ (1 / (q : ℝ) : ℝ) := by
    unfold trkH3_fluxNorm
    change ENNReal.ofReal ((∫ z, F z ^ q * W z
      ∂(volume : Measure (Fin k → Phase))) ^ (1 / (q : ℝ) : ℝ)) = _
    rw [← ENNReal.ofReal_rpow_of_nonneg hint_nn (by positivity)]
    rw [MeasureTheory.ofReal_integral_eq_lintegral_ofReal hInt'
      (Filter.Eventually.of_forall hFqW_nn)]
  rw [hLHS, eLpNorm'_eq_lintegral_eNorm]
  congr 1
  change (∫⁻ z, ENNReal.ofReal (F z ^ q * W z) ∂(volume : Measure (Fin k → Phase))) =
    ∫⁻ z, ‖F z‖ₑ ^ (q : ℝ) ∂((volume : Measure (Fin k → Phase)).withDensity
      (fun z => ENNReal.ofReal (W z)))
  rw [lintegral_withDensity_eq_lintegral_mul (μ := (volume : Measure (Fin k → Phase)))
    (f := fun z => ENNReal.ofReal (W z)) (by measurability) (by measurability)]
  refine lintegral_congr fun z => ?_
  have h1 : ‖F z‖ₑ = ENNReal.ofReal (F z) := by
    rw [← ofReal_norm (F z), Real.norm_of_nonneg (hF_nn z)]
  change ENNReal.ofReal (F z ^ q * W z) =
    ENNReal.ofReal (W z) * ‖F z‖ₑ ^ (q : ℝ)
  have hpow : (ENNReal.ofReal (F z)) ^ (q : ℝ) = ENNReal.ofReal (F z ^ q) := by
    rw [ENNReal.ofReal_rpow_of_nonneg (hF_nn z) (by positivity), Real.rpow_natCast]
  rw [h1, hpow, ← ENNReal.ofReal_mul (hW_nn z)]
  congr 1
  ring



/-- Function-`lam` form of `trkH3_m6_ofReal_fluxNorm_eq_eLpNorm'`. -/
lemma trkH3_m6_ofReal_fluxNorm_eq_eLpNorm_fun
    {φ : Pos → ℝ} (hφ : trkH3_Mollifier φ) {m : ℝ} {N : ℕ} (hN : 1 ≤ N)
    {q : ℕ} (hq2 : 2 ≤ q) (lam : ℝ → ℝ) (s : ℝ) (k : ℕ)
    {J : (Fin k → Phase) → Pos} (hJm : Measurable J)
    (hInt : Integrable (fun z : Fin k → Phase =>
      (Real.exp (lam s * trkH3_Hk φ N k z) * ‖J z‖) ^ q *
        trkH3_Wcal m q k z) (volume : Measure (Fin k → Phase))) :
    ENNReal.ofReal (trkH3_fluxNorm φ m N q lam s k J) =
      eLpNorm' (fun z : Fin k → Phase =>
        Real.exp (lam s * trkH3_Hk φ N k z) * ‖J z‖) (q : ℝ)
        (trkH3_m6_weightMeasure m q k) :=
  trkH3_m6_ofReal_fluxNorm_eq_eLpNorm' hφ hN hq2 (lam s) s k hJm hInt

/-- Direct lower-Lebesgue-integral form of `trkH3_fluxNorm`. -/
lemma trkH3_m6_ofReal_fluxNorm_eq_lintegral
    {φ : Pos → ℝ} {m : ℝ} {N : ℕ} {q : ℕ} (hq2 : 2 ≤ q)
    (lam s : ℝ) (k : ℕ) {J : (Fin k → Phase) → Pos}
    (hInt : Integrable (fun z : Fin k → Phase =>
      (Real.exp (lam * trkH3_Hk φ N k z) * ‖J z‖) ^ q *
        trkH3_Wcal m q k z) (volume : Measure (Fin k → Phase))) :
    ENNReal.ofReal (trkH3_fluxNorm φ m N q (fun _ : ℝ => lam) s k J) =
      (∫⁻ z : Fin k → Phase, ENNReal.ofReal
        ((Real.exp (lam * trkH3_Hk φ N k z) * ‖J z‖) ^ q *
          trkH3_Wcal m q k z) ∂(volume : Measure (Fin k → Phase))) ^
        (1 / (q : ℝ) : ℝ) := by
  classical
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by norm_num : 0 < 2) hq2)
  let F : (Fin k → Phase) → ℝ := fun z =>
    Real.exp (lam * trkH3_Hk φ N k z) * ‖J z‖
  let W : (Fin k → Phase) → ℝ := fun z => trkH3_Wcal m q k z
  have hW_nn : ∀ z, 0 ≤ W z := trkH3_m6_Wcal_nonneg m q k
  have hF_nn : ∀ z, 0 ≤ F z := fun z => mul_nonneg (Real.exp_pos _).le (norm_nonneg _)
  have hInt' : Integrable (fun z => F z ^ q * W z) (volume : Measure (Fin k → Phase)) := by
    simpa [F, W] using hInt
  have hFqW_nn : ∀ z, 0 ≤ F z ^ q * W z := fun z =>
    mul_nonneg (pow_nonneg (hF_nn z) q) (hW_nn z)
  have hint_nn : 0 ≤ ∫ z, F z ^ q * W z ∂(volume : Measure (Fin k → Phase)) :=
    integral_nonneg hFqW_nn
  unfold trkH3_fluxNorm
  change ENNReal.ofReal ((∫ z, F z ^ q * W z
    ∂(volume : Measure (Fin k → Phase))) ^ (1 / (q : ℝ) : ℝ)) = _
  rw [← ENNReal.ofReal_rpow_of_nonneg hint_nn (by positivity)]
  rw [MeasureTheory.ofReal_integral_eq_lintegral_ofReal hInt'
    (Filter.Eventually.of_forall hFqW_nn)]


/-- Function-`lam` form of `trkH3_m6_ofReal_fluxNorm_eq_lintegral`. -/
lemma trkH3_m6_ofReal_fluxNorm_eq_lintegral_fun
    {φ : Pos → ℝ} {m : ℝ} {N : ℕ} {q : ℕ} (hq2 : 2 ≤ q)
    (lam : ℝ → ℝ) (s : ℝ) (k : ℕ) {J : (Fin k → Phase) → Pos}
    (hInt : Integrable (fun z : Fin k → Phase =>
      (Real.exp (lam s * trkH3_Hk φ N k z) * ‖J z‖) ^ q *
        trkH3_Wcal m q k z) (volume : Measure (Fin k → Phase))) :
    ENNReal.ofReal (trkH3_fluxNorm φ m N q lam s k J) =
      (∫⁻ z : Fin k → Phase, ENNReal.ofReal
        ((Real.exp (lam s * trkH3_Hk φ N k z) * ‖J z‖) ^ q *
          trkH3_Wcal m q k z) ∂(volume : Measure (Fin k → Phase))) ^
        (1 / (q : ℝ) : ℝ) := by
  exact trkH3_m6_ofReal_fluxNorm_eq_lintegral (φ := φ) (m := m) (N := N) (q := q)
    hq2 (lam s) s k (J := J) hInt

/-- The exact triangle inequality for `trkH3_fluxNorm` with coefficient one. -/
lemma trkH3_m6_fluxNorm_add_le
    {φ : Pos → ℝ} (hφ : trkH3_Mollifier φ) {m : ℝ} {N : ℕ} (hN : 1 ≤ N)
    {q : ℕ} (hq2 : 2 ≤ q) (lam : ℝ → ℝ) (s : ℝ) (k : ℕ)
    {J1 J2 : (Fin k → Phase) → Pos}
    (hJ1m : Measurable J1) (hJ2m : Measurable J2)
    (hInt1 : Integrable (fun z : Fin k → Phase =>
      (Real.exp (lam s * trkH3_Hk φ N k z) * ‖J1 z‖) ^ q *
        trkH3_Wcal m q k z) (volume : Measure (Fin k → Phase)))
    (hInt2 : Integrable (fun z : Fin k → Phase =>
      (Real.exp (lam s * trkH3_Hk φ N k z) * ‖J2 z‖) ^ q *
        trkH3_Wcal m q k z) (volume : Measure (Fin k → Phase)))
    (hIntSum : Integrable (fun z : Fin k → Phase =>
      (Real.exp (lam s * trkH3_Hk φ N k z) * ‖J1 z + J2 z‖) ^ q *
        trkH3_Wcal m q k z) (volume : Measure (Fin k → Phase))) :
    trkH3_fluxNorm φ m N q lam s k (fun z => J1 z + J2 z) ≤
      trkH3_fluxNorm φ m N q lam s k J1 + trkH3_fluxNorm φ m N q lam s k J2 := by
  classical
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (le_trans (by norm_num : 1 ≤ 2) hq2)
  let μW : Measure (Fin k → Phase) := trkH3_m6_weightMeasure m q k
  let F1 : (Fin k → Phase) → ℝ := fun z =>
    Real.exp (lam s * trkH3_Hk φ N k z) * ‖J1 z‖
  let F2 : (Fin k → Phase) → ℝ := fun z =>
    Real.exp (lam s * trkH3_Hk φ N k z) * ‖J2 z‖
  let Fsum : (Fin k → Phase) → ℝ := fun z =>
    Real.exp (lam s * trkH3_Hk φ N k z) * ‖J1 z + J2 z‖
  have hHk_meas : Measurable (trkH3_Hk φ N k) := trkSupport_trkH3_Hk_measurable hφ hN k
  have hExp_meas : Measurable (fun z : Fin k → Phase =>
      Real.exp (lam s * trkH3_Hk φ N k z)) :=
    Real.continuous_exp.measurable.comp (measurable_const.mul hHk_meas)
  have hF1_meas : Measurable F1 := hExp_meas.mul (continuous_norm.measurable.comp hJ1m)
  have hF2_meas : Measurable F2 := hExp_meas.mul (continuous_norm.measurable.comp hJ2m)
  have hFsum_meas : Measurable Fsum :=
    hExp_meas.mul (continuous_norm.measurable.comp (hJ1m.add hJ2m))
  have hle : ∀ z : Fin k → Phase, Fsum z ≤ F1 z + F2 z := by
    intro z
    unfold Fsum F1 F2
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (Real.exp_pos _).le
  have hmono : eLpNorm' Fsum (q : ℝ) μW ≤ eLpNorm' (F1 + F2) (q : ℝ) μW := by
    rw [eLpNorm'_eq_lintegral_eNorm, eLpNorm'_eq_lintegral_eNorm]
    refine ENNReal.rpow_le_rpow ?_ (by positivity)
    refine lintegral_mono fun z => ?_
    have hFsum_nn : 0 ≤ Fsum z :=
      mul_nonneg (Real.exp_pos _).le (norm_nonneg _)
    have hF12_nn : 0 ≤ F1 z + F2 z :=
      add_nonneg (mul_nonneg (Real.exp_pos _).le (norm_nonneg _))
        (mul_nonneg (Real.exp_pos _).le (norm_nonneg _))
    have hEnorm_le : ‖Fsum z‖ₑ ≤ ‖(F1 + F2) z‖ₑ := by
      change ‖Fsum z‖ₑ ≤ ‖F1 z + F2 z‖ₑ
      rw [← ofReal_norm (Fsum z), ← ofReal_norm (F1 z + F2 z),
        Real.norm_of_nonneg hFsum_nn, Real.norm_of_nonneg hF12_nn]
      exact ENNReal.ofReal_le_ofReal (hle z)
    exact ENNReal.rpow_le_rpow hEnorm_le (by positivity)
  have htri : eLpNorm' (F1 + F2) (q : ℝ) μW ≤
      eLpNorm' F1 (q : ℝ) μW + eLpNorm' F2 (q : ℝ) μW :=
    eLpNorm'_add_le hF1_meas.aestronglyMeasurable hF2_meas.aestronglyMeasurable hq1
  have h1 := (trkH3_m6_ofReal_fluxNorm_eq_eLpNorm_fun hφ hN hq2 lam s k hJ1m hInt1).symm
  have h2 := (trkH3_m6_ofReal_fluxNorm_eq_eLpNorm_fun hφ hN hq2 lam s k hJ2m hInt2).symm
  have hs : ENNReal.ofReal (trkH3_fluxNorm φ m N q lam s k (fun z => J1 z + J2 z)) =
      eLpNorm' Fsum (q : ℝ) μW :=
    trkH3_m6_ofReal_fluxNorm_eq_eLpNorm_fun hφ hN hq2 lam s k (hJ1m.add hJ2m) hIntSum
  have hnn1 : 0 ≤ trkH3_fluxNorm φ m N q lam s k J1 := by
    unfold trkH3_fluxNorm
    exact Real.rpow_nonneg (integral_nonneg fun z => by
      exact mul_nonneg (pow_nonneg (mul_nonneg (Real.exp_pos _).le (norm_nonneg _)) q)
        (trkH3_m6_Wcal_nonneg m q k z)) _
  have hnn2 : 0 ≤ trkH3_fluxNorm φ m N q lam s k J2 := by
    unfold trkH3_fluxNorm
    exact Real.rpow_nonneg (integral_nonneg fun z => by
      exact mul_nonneg (pow_nonneg (mul_nonneg (Real.exp_pos _).le (norm_nonneg _)) q)
        (trkH3_m6_Wcal_nonneg m q k z)) _
  have hbound : ENNReal.ofReal (trkH3_fluxNorm φ m N q lam s k (fun z => J1 z + J2 z)) ≤
      ENNReal.ofReal (trkH3_fluxNorm φ m N q lam s k J1 +
        trkH3_fluxNorm φ m N q lam s k J2) := by
    rw [hs, ENNReal.ofReal_add hnn1 hnn2, ← h1, ← h2]
    exact hmono.trans htri
  exact (ENNReal.ofReal_le_ofReal_iff (add_nonneg hnn1 hnn2)).mp hbound

end VPFPChaos.Tracking.H3
