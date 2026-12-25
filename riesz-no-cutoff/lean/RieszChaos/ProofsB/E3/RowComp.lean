module

public import RieszChaos.ProofsB.E3.RowBound2

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
set_option linter.unnecessarySimpa false
set_option linter.style.haveILetI false

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology Interval InnerProduct InnerProductSpace ENNReal NNReal

namespace RieszChaos.ProofsB.SoftGrad

open RieszChaos RieszChaos.Proofs RieszChaos.ProofsB

variable {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}

lemma sq_integral_mul_le_weighted {μ : Measure Phase} [IsProbabilityMeasure μ]
    {g h : Phase → ℝ} {L : ℝ}
    (hL0 : 0 ≤ L)
    (hg_meas : AEMeasurable g μ) (hh_meas : AEMeasurable h μ)
    (hg_int : Integrable (fun x : Phase => |g x|) μ)
    (hgh2_int : Integrable (fun x : Phase => |g x| * (h x) ^ 2) μ)
    (hgL : ∫ x : Phase, |g x| ∂μ ≤ L) :
    (∫ x : Phase, g x * h x ∂μ) ^ 2 ≤ L * (∫ x : Phase, |g x| * (h x) ^ 2 ∂μ) := by
  let u : Phase → ℝ := fun x => Real.sqrt |g x|
  let v : Phase → ℝ := fun x => |h x| * Real.sqrt |g x|
  have hu_meas : AEMeasurable u μ := hg_meas.abs.sqrt
  have hv_meas : AEMeasurable v μ := hh_meas.abs.mul hu_meas
  have hu_sq : ∀ x, u x ^ 2 = |g x| := fun x => Real.sq_sqrt (abs_nonneg _)
  have hv_sq : ∀ x, v x ^ 2 = |g x| * (h x) ^ 2 := by
    intro x
    dsimp [v]
    rw [mul_pow, sq_abs, hu_sq]
    ring
  have hu2_int : Integrable (fun x => u x ^ 2) μ := by
    have heq : (fun x => u x ^ 2) = fun x => |g x| := by funext x; exact hu_sq x
    rw [heq]; exact hg_int
  have hv2_int : Integrable (fun x => v x ^ 2) μ := by
    have heq : (fun x => v x ^ 2) = fun x => |g x| * (h x) ^ 2 := by funext x; exact hv_sq x
    rw [heq]; exact hgh2_int
  have hcs := real_abs_integral_mul_le (μ := μ) hu_meas hv_meas hu2_int hv2_int
  have hu2_eq : ∫ x : Phase, u x ^ 2 ∂μ = ∫ x : Phase, |g x| ∂μ := by
    congr 1; funext x; exact hu_sq x
  have hv2_eq : ∫ x : Phase, v x ^ 2 ∂μ = ∫ x : Phase, |g x| * (h x) ^ 2 ∂μ := by
    congr 1; funext x; exact hv_sq x
  rw [hu2_eq, hv2_eq] at hcs
  have huv_pt : ∀ x : Phase, u x * v x = |g x| * |h x| := by
    intro x
    calc u x * v x = |h x| * (Real.sqrt |g x| * Real.sqrt |g x|) := by
          dsimp [u, v]; ring
      _ = |h x| * |g x| := by rw [Real.mul_self_sqrt (abs_nonneg _)]
      _ = |g x| * |h x| := mul_comm _ _
  have hint_eq : ∫ x : Phase, u x * v x ∂μ = ∫ x : Phase, |g x| * |h x| ∂μ := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => huv_pt x)
  have hnn : 0 ≤ ∫ x : Phase, u x * v x ∂μ :=
    integral_nonneg fun x => mul_nonneg (Real.sqrt_nonneg _)
      (mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _))
  have hcs' : ∫ x : Phase, u x * v x ∂μ ≤
      Real.sqrt (∫ x : Phase, |g x| ∂μ) *
        Real.sqrt (∫ x : Phase, |g x| * (h x) ^ 2 ∂μ) := by
    rw [← abs_of_nonneg hnn]
    exact hcs
  have h1 : ∫ x : Phase, |g x| * |h x| ∂μ ≤
      Real.sqrt (∫ x : Phase, |g x| ∂μ) *
        Real.sqrt (∫ x : Phase, |g x| * (h x) ^ 2 ∂μ) := by
    rw [← hint_eq]; exact hcs'
  have habs : (∫ x : Phase, g x * h x ∂μ) ^ 2 ≤
      (∫ x : Phase, |g x| * |h x| ∂μ) ^ 2 := by
    have hle : |∫ x : Phase, g x * h x ∂μ| ≤ ∫ x : Phase, |g x * h x| ∂μ := by
      calc |∫ x : Phase, g x * h x ∂μ|
          = ‖∫ x : Phase, g x * h x ∂μ‖ := (Real.norm_eq_abs _).symm
        _ ≤ ∫ x : Phase, ‖g x * h x‖ ∂μ := norm_integral_le_integral_norm _
        _ = ∫ x : Phase, |g x * h x| ∂μ := by
            refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
            simp only [Real.norm_eq_abs]
    have h1' : ∫ x : Phase, |g x * h x| ∂μ = ∫ x : Phase, |g x| * |h x| ∂μ := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      exact abs_mul _ _
    rw [h1'] at hle
    have hsq_abs : (∫ x : Phase, g x * h x ∂μ) ^ 2 = |∫ x : Phase, g x * h x ∂μ| ^ 2 := by
      rw [sq_abs]
    rw [hsq_abs]
    have hnn2 : 0 ≤ ∫ x : Phase, |g x| * |h x| ∂μ :=
      integral_nonneg fun x => mul_nonneg (abs_nonneg _) (abs_nonneg _)
    exact pow_le_pow_left₀ (abs_nonneg _) hle 2
  have hmul : (∫ x : Phase, |g x| * |h x| ∂μ) ^ 2 ≤
      (Real.sqrt (∫ x : Phase, |g x| ∂μ) *
        Real.sqrt (∫ x : Phase, |g x| * (h x) ^ 2 ∂μ)) ^ 2 :=
    pow_le_pow_left₀ (integral_nonneg fun x => mul_nonneg (abs_nonneg _) (abs_nonneg _)) h1 2
  have hsq_eq : (Real.sqrt (∫ x : Phase, |g x| ∂μ) *
        Real.sqrt (∫ x : Phase, |g x| * (h x) ^ 2 ∂μ)) ^ 2 =
      (∫ x : Phase, |g x| ∂μ) * (∫ x : Phase, |g x| * (h x) ^ 2 ∂μ) := by
    rw [mul_pow, Real.sq_sqrt (integral_nonneg fun x => abs_nonneg _),
      Real.sq_sqrt (integral_nonneg fun x => mul_nonneg (abs_nonneg _) (sq_nonneg _))]
  calc (∫ x : Phase, g x * h x ∂μ) ^ 2
      ≤ (∫ x : Phase, |g x| * |h x| ∂μ) ^ 2 := habs
    _ ≤ (Real.sqrt (∫ x : Phase, |g x| ∂μ) *
        Real.sqrt (∫ x : Phase, |g x| * (h x) ^ 2 ∂μ)) ^ 2 := hmul
    _ = (∫ x : Phase, |g x| ∂μ) * (∫ x : Phase, |g x| * (h x) ^ 2 ∂μ) := hsq_eq
    _ ≤ L * (∫ x : Phase, |g x| * (h x) ^ 2 ∂μ) :=
        mul_le_mul_of_nonneg_right hgL
          (integral_nonneg fun x => mul_nonneg (abs_nonneg _) (sq_nonneg _))


lemma integrable_abs_of_sq {μ : Measure Phase} [IsProbabilityMeasure μ]
    {g : Phase → ℝ} (hg_meas : AEMeasurable g μ)
    (hg2 : Integrable (fun x => (g x) ^ 2) μ) :
    Integrable (fun x => |g x|) μ := by
  have hmaj : Integrable (fun x : Phase => (1 / 2) * ((g x) ^ 2 + 1)) μ :=
    (hg2.add (integrable_const 1)).const_mul (1 / 2)
  have hmeas : AEStronglyMeasurable (fun x : Phase => |g x|) μ := hg_meas.abs.aestronglyMeasurable
  refine Integrable.mono' hmaj hmeas (Filter.Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_abs]
  have hsq : |g x| ^ 2 = (g x) ^ 2 := sq_abs _
  nlinarith [sq_nonneg (|g x| - 1), abs_nonneg (g x)]

lemma schur_l2_le {μ : Measure Phase} [IsProbabilityMeasure μ]
    {K : Phase → Phase → ℝ} {g : Phase → ℝ} {L1 L2 : ℝ}
    (hL10 : 0 ≤ L1) (hL20 : 0 ≤ L2)
    (hKc : Continuous fun p : Phase × Phase => K p.1 p.2)
    (hKb : ∃ CK, ∀ z z', |K z z'| ≤ CK)
    (hg_meas : AEMeasurable g μ)
    (hg2 : Integrable (fun x => (g x) ^ 2) μ)
    (hrow : ∀ z, ∫ z' : Phase, |K z z'| ∂μ ≤ L1)
    (hcol : ∀ z', ∫ z : Phase, |K z z'| ∂μ ≤ L2) :
    (∫ w : Phase, (∫ z' : Phase, K w z' * g z' ∂μ) ^ 2 ∂μ) ≤
      L1 * L2 * (∫ z' : Phase, (g z') ^ 2 ∂μ) := by
  obtain ⟨CK, hCK⟩ := hKb
  have hCK0 : 0 ≤ CK := by
    have h := hCK (Classical.arbitrary Phase) (Classical.arbitrary Phase)
    exact le_trans (abs_nonneg _) h
  have hg_abs_int : Integrable (fun x : Phase => |g x|) μ :=
    integrable_abs_of_sq hg_meas hg2
  -- integrability of product integrand
  have hmeas_prod : AEStronglyMeasurable
      (fun p : Phase × Phase => |K p.1 p.2| * (g p.2) ^ 2) (μ.prod μ) := by
    have hKabs : Continuous (fun p : Phase × Phase => |K p.1 p.2|) := hKc.abs
    have hg_meas_comp : AEStronglyMeasurable (fun p : Phase × Phase => g p.2) (μ.prod μ) :=
      hg_meas.aestronglyMeasurable.comp_quasiMeasurePreserving
        (Measure.quasiMeasurePreserving_snd (μ := μ) (ν := μ))
    exact hKabs.aestronglyMeasurable.mul (hg_meas_comp.pow 2)
  have hprod_int : Integrable (fun p : Phase × Phase => |K p.1 p.2| * (g p.2) ^ 2) (μ.prod μ) := by
    have hmaj : Integrable (fun p : Phase × Phase => CK * (g p.2) ^ 2) (μ.prod μ) :=
      (integrable_const (CK : ℝ)).mul_prod hg2
    refine Integrable.mono' hmaj hmeas_prod (Filter.Eventually.of_forall fun p => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_abs]
    simp only [abs_of_nonneg (sq_nonneg (g p.2))]
    exact mul_le_mul_of_nonneg_right (hCK p.1 p.2) (sq_nonneg _)
  -- weighted Cauchy-Schwarz pointwise in w
  have hpoint : ∀ w : Phase,
      (∫ z' : Phase, K w z' * g z' ∂μ) ^ 2 ≤
        L1 * (∫ z' : Phase, |K w z'| * (g z') ^ 2 ∂μ) := by
    intro w
    have hslice_meas : AEMeasurable (fun z' : Phase => K w z') μ :=
      (hKc.comp (continuous_const.prodMk continuous_id)).measurable.aemeasurable
    have hslice_int : Integrable (fun z' : Phase => |K w z'|) μ := by
      have hcont : Continuous (fun z' : Phase => |K w z'|) :=
        (hKc.comp (continuous_const.prodMk continuous_id)).abs
      exact Integrable.of_bound hcont.aestronglyMeasurable CK
        (Filter.Eventually.of_forall fun z' => by
          rw [Real.norm_eq_abs, abs_abs]; exact hCK w z')
    have hslice_g2 : Integrable (fun z' : Phase => |K w z'| * (g z') ^ 2) μ := by
      have hcont : Continuous (fun z' : Phase => |K w z'|) :=
        (hKc.comp (continuous_const.prodMk continuous_id)).abs
      have hmaj := hg2.const_mul CK
      refine Integrable.mono' hmaj
        (hcont.aestronglyMeasurable.mul (hg_meas.pow_const 2).aestronglyMeasurable)
        (Filter.Eventually.of_forall fun z' => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_abs]
      simp only [abs_of_nonneg (sq_nonneg (g z'))]
      exact mul_le_mul_of_nonneg_right (hCK w z') (sq_nonneg _)
    exact sq_integral_mul_le_weighted (μ := μ) (g := fun z' => K w z') (h := g)
      hL10 hslice_meas hg_meas hslice_int hslice_g2 (hrow w)
  -- integrability of the pointwise upper bound function
  have hinner_cont : Continuous (fun w : Phase =>
      ∫ z' : Phase, |K w z'| * (g z') ^ 2 ∂μ) := by
    refine continuous_of_dominated (μ := μ) (F := fun w z' => |K w z'| * (g z') ^ 2)
      (bound := fun z' => CK * (g z') ^ 2) ?_ ?_ ?_ ?_
    · intro w
      have hcont : Continuous (fun z' : Phase => |K w z'|) :=
        (hKc.comp (continuous_const.prodMk continuous_id)).abs
      exact (hcont.aestronglyMeasurable.mul (hg_meas.pow_const 2).aestronglyMeasurable)
    · intro w
      filter_upwards with z'
      rw [Real.norm_eq_abs, abs_mul, abs_abs]
      simp only [abs_of_nonneg (sq_nonneg (g z'))]
      exact mul_le_mul_of_nonneg_right (hCK w z') (sq_nonneg _)
    · exact hg2.const_mul CK
    · filter_upwards with z'
      have hcont_z' : Continuous (fun w : Phase => |K w z'|) :=
        (hKc.comp (continuous_id.prodMk (continuous_const (y := z')))).abs
      exact hcont_z'.mul continuous_const
  have hupper_int : Integrable (fun w : Phase =>
      L1 * (∫ z' : Phase, |K w z'| * (g z') ^ 2 ∂μ)) μ := by
    refine Integrable.of_bound (hinner_cont.const_mul L1).aestronglyMeasurable
      (L1 * (CK * ∫ z' : Phase, (g z') ^ 2 ∂μ)) ?_
    filter_upwards with w
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hL10 (integral_nonneg fun z' =>
      mul_nonneg (abs_nonneg _) (sq_nonneg _)))]
    have hle : ∫ z' : Phase, |K w z'| * (g z') ^ 2 ∂μ ≤
        ∫ z' : Phase, CK * (g z') ^ 2 ∂μ := by
      refine integral_mono_ae ?_ (hg2.const_mul CK) (Filter.Eventually.of_forall fun z' => ?_)
      · have hcont : Continuous (fun z' : Phase => |K w z'|) :=
          (hKc.comp (continuous_const.prodMk continuous_id)).abs
        exact Integrable.mono' (hg2.const_mul CK)
          (hcont.aestronglyMeasurable.mul (hg_meas.pow_const 2).aestronglyMeasurable)
          (Filter.Eventually.of_forall fun z' => by
            rw [Real.norm_eq_abs, abs_mul, abs_abs]
            simp only [abs_of_nonneg (sq_nonneg (g z'))]
            exact mul_le_mul_of_nonneg_right (hCK w z') (sq_nonneg _))
      · dsimp only
        exact mul_le_mul_of_nonneg_right (hCK w z') (sq_nonneg _)
    rw [integral_const_mul] at hle
    exact mul_le_mul_of_nonneg_left hle hL10
  -- integrability of G²
  have hG_cont : Continuous (fun w : Phase =>
      ∫ z' : Phase, K w z' * g z' ∂μ) := by
    refine continuous_of_dominated (μ := μ) (F := fun w z' => K w z' * g z')
      (bound := fun z' => CK * |g z'|) ?_ ?_ ?_ ?_
    · intro w
      have hcont : Continuous (fun z' : Phase => K w z') :=
        hKc.comp (continuous_const.prodMk continuous_id)
      exact hcont.aestronglyMeasurable.mul hg_meas.aestronglyMeasurable
    · intro w
      filter_upwards with z'
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_right (hCK w z') (abs_nonneg _)
    · exact hg_abs_int.const_mul CK
    · filter_upwards with z'
      have hcont_z' : Continuous (fun w : Phase => K w z') :=
        hKc.comp (continuous_id.prodMk (continuous_const (y := z')))
      exact hcont_z'.mul continuous_const
  have hG2_int : Integrable (fun w : Phase =>
      (∫ z' : Phase, K w z' * g z' ∂μ) ^ 2) μ := by
    refine Integrable.of_bound ((hG_cont.pow 2).aestronglyMeasurable)
      ((CK * ∫ z' : Phase, |g z'| ∂μ) ^ 2) ?_
    filter_upwards with w
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
    have hle : |∫ z' : Phase, K w z' * g z' ∂μ| ≤ CK * ∫ z' : Phase, |g z'| ∂μ := by
      calc |∫ z' : Phase, K w z' * g z' ∂μ|
          ≤ ∫ z' : Phase, |K w z' * g z'| ∂μ := by
            calc |∫ z' : Phase, K w z' * g z' ∂μ|
                = ‖∫ z' : Phase, K w z' * g z' ∂μ‖ := (Real.norm_eq_abs _).symm
              _ ≤ ∫ z' : Phase, ‖K w z' * g z'‖ ∂μ := norm_integral_le_integral_norm _
              _ = ∫ z' : Phase, |K w z' * g z'| ∂μ := by
                  refine integral_congr_ae (Filter.Eventually.of_forall fun z' => ?_)
                  simp only [Real.norm_eq_abs]
        _ = ∫ z' : Phase, |K w z'| * |g z'| ∂μ := by
            refine integral_congr_ae (Filter.Eventually.of_forall fun z' => ?_)
            exact abs_mul _ _
        _ ≤ ∫ z' : Phase, CK * |g z'| ∂μ := by
            refine integral_mono_ae ?_ (hg_abs_int.const_mul CK)
              (Filter.Eventually.of_forall fun z' => ?_)
            · have hcont : Continuous (fun z' : Phase => |K w z'|) :=
                (hKc.comp (continuous_const.prodMk continuous_id)).abs
              exact Integrable.mono' (hg_abs_int.const_mul CK)
                (hcont.aestronglyMeasurable.mul hg_meas.abs.aestronglyMeasurable)
                (Filter.Eventually.of_forall fun z' => by
                  rw [Real.norm_eq_abs, abs_mul, abs_abs, abs_abs]
                  exact mul_le_mul_of_nonneg_right (hCK w z') (abs_nonneg _))
            · exact mul_le_mul_of_nonneg_right (hCK w z') (abs_nonneg _)
        _ = CK * ∫ z' : Phase, |g z'| ∂μ := integral_const_mul _ _
    exact pow_le_pow_left₀ (abs_nonneg _) hle 2
  -- integrate pointwise bound
  have hstep : ∫ w : Phase, (∫ z' : Phase, K w z' * g z' ∂μ) ^ 2 ∂μ ≤
      L1 * ∫ w : Phase, (∫ z' : Phase, |K w z'| * (g z') ^ 2 ∂μ) ∂μ := by
    calc ∫ w : Phase, (∫ z' : Phase, K w z' * g z' ∂μ) ^ 2 ∂μ
        ≤ ∫ w : Phase, L1 * (∫ z' : Phase, |K w z'| * (g z') ^ 2 ∂μ) ∂μ :=
          integral_mono_ae hG2_int hupper_int (Filter.Eventually.of_forall hpoint)
      _ = L1 * ∫ w : Phase, (∫ z' : Phase, |K w z'| * (g z') ^ 2 ∂μ) ∂μ := by
          rw [integral_const_mul]
  -- Fubini swap
  have hswap : ∫ w : Phase, (∫ z' : Phase, |K w z'| * (g z') ^ 2 ∂μ) ∂μ =
      ∫ z' : Phase, (∫ w : Phase, |K w z'| ∂μ) * (g z') ^ 2 ∂μ := by
    have hprod := integral_prod (fun p : Phase × Phase => |K p.1 p.2| * (g p.2) ^ 2) hprod_int
    have hsym := integral_prod_symm (fun p : Phase × Phase => |K p.1 p.2| * (g p.2) ^ 2) hprod_int
    have h1 : ∫ w : Phase, (∫ z' : Phase, |K w z'| * (g z') ^ 2 ∂μ) ∂μ =
        ∫ p : Phase × Phase, |K p.1 p.2| * (g p.2) ^ 2 ∂(μ.prod μ) := by
      rw [hprod]
    have h2 : ∫ z' : Phase, (∫ w : Phase, |K w z'| * (g z') ^ 2 ∂μ) ∂μ =
        ∫ p : Phase × Phase, |K p.1 p.2| * (g p.2) ^ 2 ∂(μ.prod μ) := by
      rw [← hsym]
    rw [h1, ← h2]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z' => ?_)
    dsimp only
    rw [integral_mul_const]
  have hbound_outer : ∫ z' : Phase, (∫ w : Phase, |K w z'| ∂μ) * (g z') ^ 2 ∂μ ≤
      L2 * ∫ z' : Phase, (g z') ^ 2 ∂μ := by
    have hF_cont : Continuous (fun z' : Phase => ∫ w : Phase, |K w z'| ∂μ) := by
      refine continuous_of_dominated (μ := μ) (F := fun z' w => |K w z'|)
        (bound := fun _ => CK) ?_ ?_ (integrable_const CK) ?_
      · intro z'
        have hcont_z' : Continuous (fun w : Phase => |K w z'|) :=
          (hKc.comp (continuous_id.prodMk (continuous_const (y := z')))).abs
        exact hcont_z'.aestronglyMeasurable
      · intro z'
        filter_upwards with w
        rw [Real.norm_eq_abs, abs_abs]
        exact hCK w z'
      · filter_upwards with w
        have hcont_w : Continuous (fun z' : Phase => |K w z'|) :=
          (hKc.comp (continuous_const.prodMk continuous_id)).abs
        exact hcont_w
    have hLHSint : Integrable (fun z' : Phase => (∫ w : Phase, |K w z'| ∂μ) * (g z') ^ 2) μ := by
      refine Integrable.mono' (hg2.const_mul L2)
        (hF_cont.aestronglyMeasurable.mul (hg_meas.pow_const 2).aestronglyMeasurable)
        (Filter.Eventually.of_forall fun z' => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (integral_nonneg fun w => abs_nonneg _)]
      simp only [abs_of_nonneg (sq_nonneg (g z'))]
      exact mul_le_mul_of_nonneg_right (hcol z') (sq_nonneg _)
    calc ∫ z' : Phase, (∫ w : Phase, |K w z'| ∂μ) * (g z') ^ 2 ∂μ
        ≤ ∫ z' : Phase, L2 * (g z') ^ 2 ∂μ :=
          integral_mono_ae hLHSint (hg2.const_mul L2)
            (Filter.Eventually.of_forall fun z' =>
              mul_le_mul_of_nonneg_right (hcol z') (sq_nonneg _))
      _ = L2 * ∫ z' : Phase, (g z') ^ 2 ∂μ := by rw [integral_const_mul]
  calc ∫ w : Phase, (∫ z' : Phase, K w z' * g z' ∂μ) ^ 2 ∂μ
      ≤ L1 * ∫ w : Phase, (∫ z' : Phase, |K w z'| * (g z') ^ 2 ∂μ) ∂μ := hstep
    _ = L1 * ∫ z' : Phase, (∫ w : Phase, |K w z'| ∂μ) * (g z') ^ 2 ∂μ := by rw [hswap]
    _ ≤ L1 * (L2 * ∫ z' : Phase, (g z') ^ 2 ∂μ) :=
        mul_le_mul_of_nonneg_left hbound_outer hL10
    _ = L1 * L2 * ∫ z' : Phase, (g z') ^ 2 ∂μ := by ring


lemma rowL2_comp_right_le {μ : Measure Phase} [IsProbabilityMeasure μ]
    {K Q : Phase → Phase → ℝ} {CR M : ℝ}
    (hCR0 : 0 ≤ CR) (hM0 : 0 ≤ M)
    (hKc : Continuous fun p : Phase × Phase => K p.1 p.2)
    (hKb : ∃ CK, ∀ z z', |K z z'| ≤ CK)
    (hQc : Continuous fun p : Phase × Phase => Q p.1 p.2)
    (hQb : ∃ B, ∀ z z', |Q z z'| ≤ B)
    (hKrow : ∀ z, ∫ z' : Phase, |K z z'| ∂μ ≤ CR)
    (hKcol : ∀ z', ∫ z : Phase, |K z z'| ∂μ ≤ CR)
    (hQrow : ∀ z, rowL2 μ Q z ≤ M)
    (z : Phase) :
    rowL2 μ (fun z z' => ∫ w : Phase, Q z w * K w z' ∂μ) z ≤ CR * M := by
  obtain ⟨CK, hCK⟩ := hKb
  obtain ⟨B, hB⟩ := hQb
  have hCK0 : 0 ≤ CK := le_trans (abs_nonneg _) (hCK (Classical.arbitrary Phase) (Classical.arbitrary Phase))
  have hB0 : 0 ≤ B := le_trans (abs_nonneg _) (hB (Classical.arbitrary Phase) (Classical.arbitrary Phase))
  let f : Phase → ℝ := fun z' => ∫ w : Phase, Q z w * K w z' ∂μ
  have hf_bound : ∀ z' : Phase, |f z'| ≤ B * CK := by
    intro z'
    have hcont_w : Continuous (fun w : Phase => Q z w * K w z') := by
      have h1 : Continuous (fun w : Phase => Q z w) :=
        hQc.comp (continuous_const.prodMk continuous_id)
      have h2 : Continuous (fun w : Phase => K w z') :=
        hKc.comp (continuous_id.prodMk (continuous_const (y := z')))
      exact h1.mul h2
    have hint : Integrable (fun w : Phase => Q z w * K w z') μ :=
      Integrable.of_bound hcont_w.aestronglyMeasurable (B * CK)
        (Filter.Eventually.of_forall fun w => by
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul (hB z w) (hCK w z') (abs_nonneg _) hB0)
    have hle : |f z'| ≤ ∫ w : Phase, |Q z w * K w z'| ∂μ := by
      calc |f z'| = ‖f z'‖ := (Real.norm_eq_abs _).symm
        _ ≤ ∫ w : Phase, ‖Q z w * K w z'‖ ∂μ := norm_integral_le_integral_norm _
        _ = ∫ w : Phase, |Q z w * K w z'| ∂μ := by
            refine integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
            simp only [Real.norm_eq_abs]
    have hle2 : ∫ w : Phase, |Q z w * K w z'| ∂μ ≤ ∫ w : Phase, B * CK ∂μ := by
      refine integral_mono_ae ?_ (integrable_const (B * CK))
        (Filter.Eventually.of_forall fun w => ?_)
      · exact Integrable.of_bound hcont_w.abs.aestronglyMeasurable (B * CK)
          (Filter.Eventually.of_forall fun w => by
            rw [Real.norm_eq_abs, abs_abs]
            rw [abs_mul]
            exact mul_le_mul (hB z w) (hCK w z') (abs_nonneg _) hB0)
      · simp only []
        rw [abs_mul]
        exact mul_le_mul (hB z w) (hCK w z') (abs_nonneg _) hB0
    rw [integral_const, probReal_univ, one_smul] at hle2
    exact hle.trans hle2
  have hf_cont : Continuous f := by
    refine continuous_of_dominated (μ := μ) (F := fun z' w => Q z w * K w z')
      (bound := fun _ => B * CK) ?_ ?_ (integrable_const (B * CK)) ?_
    · intro z'
      have hcont_w : Continuous (fun w : Phase => Q z w * K w z') := by
        have h1 : Continuous (fun w : Phase => Q z w) :=
          hQc.comp (continuous_const.prodMk continuous_id)
        have h2 : Continuous (fun w : Phase => K w z') :=
          hKc.comp (continuous_id.prodMk (continuous_const (y := z')))
        exact h1.mul h2
      exact hcont_w.aestronglyMeasurable
    · intro z'
      filter_upwards with w
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (hB z w) (hCK w z') (abs_nonneg _) hB0
    · filter_upwards with w
      have hcont_z' : Continuous (fun z' : Phase => Q z w * K w z') := by
        have h1 : Continuous (fun z' : Phase => Q z w) := continuous_const
        have h2 : Continuous (fun z' : Phase => K w z') :=
          hKc.comp (continuous_const.prodMk continuous_id)
        exact h1.mul h2
      exact hcont_z'
  have hf2 : Integrable (fun z' : Phase => f z' ^ 2) μ := by
    refine Integrable.of_bound (hf_cont.pow 2).aestronglyMeasurable ((B * CK) ^ 2)
      (Filter.Eventually.of_forall fun z' => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hf_bound z') 2
  have hKf_cont : Continuous (fun w : Phase => ∫ z' : Phase, K w z' * f z' ∂μ) := by
    refine continuous_of_dominated (μ := μ) (F := fun w z' => K w z' * f z')
      (bound := fun z' => CK * (B * CK)) ?_ ?_ (integrable_const (CK * (B * CK))) ?_
    · intro w
      have h1 : Continuous (fun z' : Phase => K w z') :=
        hKc.comp (continuous_const.prodMk continuous_id)
      exact h1.aestronglyMeasurable.mul hf_cont.aestronglyMeasurable
    · intro w
      filter_upwards with z'
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (hCK w z') (hf_bound z') (abs_nonneg _) hCK0
    · filter_upwards with z'
      have h1 : Continuous (fun w : Phase => K w z') :=
        hKc.comp (continuous_id.prodMk (continuous_const (y := z')))
      exact h1.mul continuous_const
  have hKf2 : Integrable (fun w : Phase => (∫ z' : Phase, K w z' * f z' ∂μ) ^ 2) μ := by
    refine Integrable.of_bound (hKf_cont.pow 2).aestronglyMeasurable
      ((CK * (B * CK)) ^ 2) (Filter.Eventually.of_forall fun w => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
    have hle : |∫ z' : Phase, K w z' * f z' ∂μ| ≤ CK * (B * CK) := by
      calc |∫ z' : Phase, K w z' * f z' ∂μ|
          ≤ ∫ z' : Phase, |K w z' * f z'| ∂μ := by
            calc |∫ z' : Phase, K w z' * f z' ∂μ|
                = ‖∫ z' : Phase, K w z' * f z' ∂μ‖ := (Real.norm_eq_abs _).symm
              _ ≤ ∫ z' : Phase, ‖K w z' * f z'‖ ∂μ := norm_integral_le_integral_norm _
              _ = ∫ z' : Phase, |K w z' * f z'| ∂μ := by
                  refine integral_congr_ae (Filter.Eventually.of_forall fun z' => ?_)
                  simp only [Real.norm_eq_abs]
        _ ≤ ∫ z' : Phase, CK * (B * CK) ∂μ := by
            refine integral_mono_ae ?_ (integrable_const (CK * (B * CK)))
              (Filter.Eventually.of_forall fun z' => ?_)
            · have h1 : Continuous (fun z' : Phase => K w z') :=
                hKc.comp (continuous_const.prodMk continuous_id)
              have hmeas : AEStronglyMeasurable (fun z' : Phase => |K w z' * f z'|) μ :=
                ((h1.mul hf_cont).abs).aestronglyMeasurable
              refine Integrable.of_bound hmeas (CK * (B * CK))
                (Filter.Eventually.of_forall fun z' => ?_)
              simp only [Real.norm_eq_abs, abs_abs, abs_mul]
              exact mul_le_mul (hCK w z') (hf_bound z') (abs_nonneg _) hCK0
            · simp only []
              rw [abs_mul]
              exact mul_le_mul (hCK w z') (hf_bound z') (abs_nonneg _) hCK0
        _ = CK * (B * CK) := by rw [integral_const, probReal_univ, one_smul]
    exact pow_le_pow_left₀ (abs_nonneg _) hle 2
  -- Schur bound on K applied to f
  have hSchur := schur_l2_le (μ := μ) (K := K) (g := f)
    hCR0 hCR0 hKc ⟨CK, hCK⟩ hf_cont.aemeasurable hf2 hKrow hKcol
  -- Fubini identity
  have hFint : Integrable (Function.uncurry (fun z' w : Phase => Q z w * K w z' * f z'))
      (μ.prod μ) := by
    have hconst : Integrable (fun _ : Phase × Phase => B * CK * (B * CK)) (μ.prod μ) :=
      integrable_const _
    refine hconst.mono' ?_ ?_
    · have h1 : Continuous (fun p : Phase × Phase => Q z p.2) :=
        hQc.comp (continuous_const.prodMk continuous_snd)
      have h2 : Continuous (fun p : Phase × Phase => K p.2 p.1) :=
        hKc.comp (continuous_snd.prodMk continuous_fst)
      have h3 : Continuous (fun p : Phase × Phase => f p.1) :=
        hf_cont.comp continuous_fst
      have hcont : Continuous (Function.uncurry (fun z' w : Phase => Q z w * K w z' * f z')) := by
        change Continuous (fun p : Phase × Phase => Q z p.2 * K p.2 p.1 * f p.1)
        exact (h1.mul h2).mul h3
      exact hcont.aestronglyMeasurable
    · filter_upwards with p
      simp only [Function.uncurry]
      rw [Real.norm_eq_abs, abs_mul, abs_mul]
      have h1 : |Q z p.2| ≤ B := hB z p.2
      have h2 : |K p.2 p.1| ≤ CK := hCK p.2 p.1
      have h3 : |f p.1| ≤ B * CK := hf_bound p.1
      have hB0 : 0 ≤ B := hB0
      have hCK0' : 0 ≤ CK := hCK0
      have h3' : 0 ≤ |f p.1| := abs_nonneg _
      calc |Q z p.2| * |K p.2 p.1| * |f p.1|
          ≤ (B * CK) * (B * CK) := by
            exact mul_le_mul (mul_le_mul h1 h2 (abs_nonneg _) hB0) h3 h3'
              (mul_nonneg hB0 hCK0')
        _ = B * CK * (B * CK) := by ring
  have hself1 : ∫ z' : Phase, f z' ^ 2 ∂μ =
      ∫ z' : Phase, (∫ w : Phase, Q z w * K w z' * f z' ∂μ) ∂μ := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun z' => ?_)
    have hfun : f z' ^ 2 = (∫ w : Phase, Q z w * K w z' ∂μ) * f z' := by
      dsimp [f]; rw [sq]
    simp only []
    rw [hfun, ← integral_mul_const (f z') (fun w : Phase => Q z w * K w z')]
  have hself2 : ∫ z' : Phase, (∫ w : Phase, Q z w * K w z' * f z' ∂μ) ∂μ =
      ∫ w : Phase, Q z w * (∫ z' : Phase, K w z' * f z' ∂μ) ∂μ := by
    rw [integral_integral_swap (f := fun z' w : Phase => Q z w * K w z' * f z') hFint]
    refine integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
    simp only []
    have hrewrite : (fun z' : Phase => Q z w * K w z' * f z') =
        fun z' : Phase => Q z w * (K w z' * f z') := by funext z'; ring
    rw [hrewrite]
    exact integral_const_mul (Q z w) (fun z' : Phase => K w z' * f z')
  have hself : ∫ z' : Phase, f z' ^ 2 ∂μ =
      ∫ w : Phase, Q z w * (∫ z' : Phase, K w z' * f z' ∂μ) ∂μ := hself1.trans hself2
  -- Cauchy-Schwarz in w
  have hQz2 : Integrable (fun w : Phase => (Q z w) ^ 2) μ := by
    refine Integrable.of_bound ((hQc.comp (continuous_const.prodMk continuous_id)).pow 2).aestronglyMeasurable
      (B ^ 2) (Filter.Eventually.of_forall fun w => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hB z w) 2
  have hQz_meas : AEMeasurable (fun w : Phase => Q z w) μ :=
    (hQc.comp (continuous_const.prodMk continuous_id)).measurable.aemeasurable
  have hKf_meas : AEMeasurable (fun w : Phase => ∫ z' : Phase, K w z' * f z' ∂μ) μ :=
    hKf_cont.measurable.aemeasurable
  have hCS_w := real_abs_integral_mul_le (μ := μ) hQz_meas hKf_meas hQz2 hKf2
  have hinner_abs : |∫ w : Phase, Q z w * (∫ z' : Phase, K w z' * f z' ∂μ) ∂μ| ≤
      rowL2 μ Q z * Real.sqrt (∫ w : Phase, (∫ z' : Phase, K w z' * f z' ∂μ) ^ 2 ∂μ) := by
    have hrow_eq : rowL2 μ Q z = Real.sqrt (∫ w : Phase, (Q z w) ^ 2 ∂μ) := rfl
    rw [hrow_eq]
    exact hCS_w
  have hSchur' : ∫ w : Phase, (∫ z' : Phase, K w z' * f z' ∂μ) ^ 2 ∂μ ≤
      CR * CR * ∫ z' : Phase, f z' ^ 2 ∂μ := hSchur
  have hself_le_abs : ∫ z' : Phase, f z' ^ 2 ∂μ ≤
      rowL2 μ Q z * (CR * Real.sqrt (∫ z' : Phase, f z' ^ 2 ∂μ)) := by
    have hnn : 0 ≤ ∫ z' : Phase, f z' ^ 2 ∂μ := integral_nonneg fun z' => sq_nonneg _
    have h1 : ∫ z' : Phase, f z' ^ 2 ∂μ ≤
        |∫ w : Phase, Q z w * (∫ z' : Phase, K w z' * f z' ∂μ) ∂μ| := by
      rw [← hself]
      exact le_abs_self _
    have h2 : Real.sqrt (∫ w : Phase, (∫ z' : Phase, K w z' * f z' ∂μ) ^ 2 ∂μ) ≤
        Real.sqrt (CR * CR * ∫ z' : Phase, f z' ^ 2 ∂μ) := Real.sqrt_le_sqrt hSchur'
    have h3 : Real.sqrt (CR * CR * ∫ z' : Phase, f z' ^ 2 ∂μ) =
        CR * Real.sqrt (∫ z' : Phase, f z' ^ 2 ∂μ) := by
      rw [show CR * CR * ∫ z' : Phase, f z' ^ 2 ∂μ =
          CR ^ 2 * ∫ z' : Phase, f z' ^ 2 ∂μ by ring]
      rw [Real.sqrt_mul (sq_nonneg CR), Real.sqrt_sq hCR0]
    calc ∫ z' : Phase, f z' ^ 2 ∂μ
        ≤ |∫ w : Phase, Q z w * (∫ z' : Phase, K w z' * f z' ∂μ) ∂μ| := h1
      _ ≤ rowL2 μ Q z * Real.sqrt (∫ w : Phase, (∫ z' : Phase, K w z' * f z' ∂μ) ^ 2 ∂μ) := hinner_abs
      _ ≤ rowL2 μ Q z * (CR * Real.sqrt (∫ z' : Phase, f z' ^ 2 ∂μ)) := by
          refine mul_le_mul_of_nonneg_left (h2.trans_eq h3) (Real.sqrt_nonneg _)
  -- conclude
  have hrow_nonneg : 0 ≤ rowL2 μ Q z := Real.sqrt_nonneg _
  have hsqrt_le : Real.sqrt (∫ z' : Phase, f z' ^ 2 ∂μ) ≤ CR * rowL2 μ Q z := by
    set S := Real.sqrt (∫ z' : Phase, f z' ^ 2 ∂μ) with hSdef
    have hS0 : 0 ≤ S := Real.sqrt_nonneg _
    have hSsq : S ^ 2 = ∫ z' : Phase, f z' ^ 2 ∂μ := Real.sq_sqrt (integral_nonneg fun z' => sq_nonneg _)
    rcases hS0.eq_or_lt with hzero | hpos
    · rw [← hzero]
      exact mul_nonneg hCR0 hrow_nonneg
    · have hstep : S ^ 2 ≤ rowL2 μ Q z * (CR * S) := by
        rw [hSsq]; exact hself_le_abs
      have hstep' : S * S ≤ S * (CR * rowL2 μ Q z) := by
        calc S * S = S ^ 2 := by ring
          _ ≤ rowL2 μ Q z * (CR * S) := hstep
          _ = S * (CR * rowL2 μ Q z) := by ring
      exact le_of_mul_le_mul_left hstep' hpos
  calc rowL2 μ (fun z z' => ∫ w : Phase, Q z w * K w z' ∂μ) z
      = Real.sqrt (∫ z' : Phase, f z' ^ 2 ∂μ) := rfl
    _ ≤ CR * rowL2 μ Q z := hsqrt_le
    _ ≤ CR * M := mul_le_mul_of_nonneg_left (hQrow z) hCR0


lemma rowL2_adj_comp_le {μ : Measure Phase} [IsProbabilityMeasure μ]
    {K Q : Phase → Phase → ℝ} {CR M : ℝ}
    (hCR0 : 0 ≤ CR) (hM0 : 0 ≤ M)
    (hKc : Continuous fun p : Phase × Phase => K p.1 p.2)
    (hKb : ∃ CK, ∀ z z', |K z z'| ≤ CK)
    (hQc : Continuous fun p : Phase × Phase => Q p.1 p.2)
    (hQb : ∃ B, ∀ z z', |Q z z'| ≤ B)
    (hKcol : ∀ z, ∫ w : Phase, |K w z| ∂μ ≤ CR)
    (hQrow : ∀ w, rowL2 μ Q w ≤ M)
    (z : Phase) :
    rowL2 μ (fun z z' => ∫ w : Phase, K w z * Q w z' ∂μ) z ≤ CR * M := by
  obtain ⟨CK, hCK⟩ := hKb
  obtain ⟨B, hQb'⟩ := hQb
  have hCK0 : 0 ≤ CK := le_trans (abs_nonneg _) (hCK (Classical.arbitrary Phase) (Classical.arbitrary Phase))
  have hB0 : 0 ≤ B := le_trans (abs_nonneg _) (hQb' (Classical.arbitrary Phase) (Classical.arbitrary Phase))
  let F : Phase → ℝ := fun z' => ∫ w : Phase, K w z * Q w z' ∂μ
  have hF_bound : ∀ z' : Phase, |F z'| ≤ CK * B := by
    intro z'
    have hcont_w : Continuous (fun w : Phase => K w z * Q w z') := by
      have h1 : Continuous (fun w : Phase => K w z) :=
        hKc.comp (continuous_id.prodMk (continuous_const (y := z)))
      have h2 : Continuous (fun w : Phase => Q w z') :=
        hQc.comp (continuous_id.prodMk (continuous_const (y := z')))
      exact h1.mul h2
    have hint : Integrable (fun w : Phase => K w z * Q w z') μ :=
      Integrable.of_bound hcont_w.aestronglyMeasurable (CK * B)
        (Filter.Eventually.of_forall fun w => by
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul (hCK w z) (hQb' w z') (abs_nonneg _) hCK0)
    calc |F z'| = ‖F z'‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ w : Phase, ‖K w z * Q w z'‖ ∂μ := norm_integral_le_integral_norm _
      _ = ∫ w : Phase, |K w z * Q w z'| ∂μ := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
          simp only [Real.norm_eq_abs]
      _ ≤ ∫ w : Phase, CK * B ∂μ := by
          refine integral_mono_ae ?_ (integrable_const (CK * B))
            (Filter.Eventually.of_forall fun w => ?_)
          · have hcont_abs : Continuous (fun w : Phase => |K w z * Q w z'|) := hcont_w.abs
            refine Integrable.of_bound hcont_abs.aestronglyMeasurable (CK * B)
              (Filter.Eventually.of_forall fun w => ?_)
            rw [Real.norm_eq_abs, abs_abs, abs_mul]
            exact mul_le_mul (hCK w z) (hQb' w z') (abs_nonneg _) hCK0
          · simp only []
            rw [abs_mul]
            exact mul_le_mul (hCK w z) (hQb' w z') (abs_nonneg _) hCK0
      _ = CK * B := by rw [integral_const, probReal_univ, one_smul]
  have hF_cont : Continuous F := by
    refine continuous_of_dominated (μ := μ) (F := fun z' w => K w z * Q w z')
      (bound := fun _ => CK * B) ?_ ?_ (integrable_const (CK * B)) ?_
    · intro z'
      have hcont_w : Continuous (fun w : Phase => K w z * Q w z') := by
        have h1 : Continuous (fun w : Phase => K w z) :=
          hKc.comp (continuous_id.prodMk (continuous_const (y := z)))
        have h2 : Continuous (fun w : Phase => Q w z') :=
          hQc.comp (continuous_id.prodMk (continuous_const (y := z')))
        exact h1.mul h2
      exact hcont_w.aestronglyMeasurable
    · intro z'
      filter_upwards with w
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (hCK w z) (hQb' w z') (abs_nonneg _) hCK0
    · filter_upwards with w
      have hcont_z' : Continuous (fun z' : Phase => K w z * Q w z') := by
        have h1 : Continuous (fun z' : Phase => K w z) := continuous_const
        have h2 : Continuous (fun z' : Phase => Q w z') :=
          hQc.comp (continuous_const.prodMk continuous_id)
        exact h1.mul h2
      exact hcont_z'
  have hintF2 : Integrable (fun z' : Phase => F z' ^ 2) μ := by
    refine Integrable.of_bound (hF_cont.pow 2).aestronglyMeasurable ((CK * B) ^ 2)
      (Filter.Eventually.of_forall fun z' => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hF_bound z') 2
  -- pointwise C-S in w
  have hpoint : ∀ z' : Phase,
      F z' ^ 2 ≤ CR * (∫ w : Phase, |K w z| * (Q w z') ^ 2 ∂μ) := by
    intro z'
    have hK_meas : AEMeasurable (fun w : Phase => K w z) μ :=
      (hKc.comp (continuous_id.prodMk (continuous_const (y := z)))).measurable.aemeasurable
    have hQ_meas : AEMeasurable (fun w : Phase => Q w z') μ :=
      (hQc.comp (continuous_id.prodMk (continuous_const (y := z')))).measurable.aemeasurable
    have hK_int : Integrable (fun w : Phase => |K w z|) μ := by
      have hcont : Continuous (fun w : Phase => |K w z|) :=
        (hKc.comp (continuous_id.prodMk (continuous_const (y := z)))).abs
      exact Integrable.of_bound hcont.aestronglyMeasurable CK
        (Filter.Eventually.of_forall fun w => by
          rw [Real.norm_eq_abs, abs_abs]; exact hCK w z)
    have hKQ2_int : Integrable (fun w : Phase => |K w z| * (Q w z') ^ 2) μ := by
      have hcont : Continuous (fun w : Phase => |K w z|) :=
        (hKc.comp (continuous_id.prodMk (continuous_const (y := z)))).abs
      refine Integrable.of_bound (hcont.aestronglyMeasurable.mul (hQ_meas.pow_const 2).aestronglyMeasurable)
        (CK * B ^ 2) (Filter.Eventually.of_forall fun w => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_abs]
      simp only [abs_of_nonneg (sq_nonneg (Q w z'))]
      have h1 : |Q w z'| ^ 2 = (Q w z') ^ 2 := sq_abs _
      have h2 : |Q w z'| ≤ B := hQb' w z'
      have h3 : (Q w z') ^ 2 ≤ B ^ 2 := by
        rw [← h1]; exact pow_le_pow_left₀ (abs_nonneg _) h2 2
      exact mul_le_mul (hCK w z) h3 (sq_nonneg _) hCK0
    exact sq_integral_mul_le_weighted (μ := μ) (g := fun w => K w z)
      (h := fun w => Q w z') hCR0 hK_meas hQ_meas hK_int hKQ2_int (hKcol z)
  -- integrability of upper function
  have hG_cont : Continuous (fun z' : Phase => ∫ w : Phase, |K w z| * (Q w z') ^ 2 ∂μ) := by
    refine continuous_of_dominated (μ := μ) (F := fun z' w => |K w z| * (Q w z') ^ 2)
      (bound := fun _ => CK * B ^ 2) ?_ ?_ (integrable_const (CK * B ^ 2)) ?_
    · intro z'
      have h1 : Continuous (fun w : Phase => |K w z|) :=
        (hKc.comp (continuous_id.prodMk (continuous_const (y := z)))).abs
      have h2 : Continuous (fun w : Phase => Q w z') :=
        hQc.comp (continuous_id.prodMk (continuous_const (y := z')))
      exact (h1.mul (h2.pow 2)).aestronglyMeasurable
    · intro z'
      filter_upwards with w
      rw [Real.norm_eq_abs, abs_mul, abs_abs]
      simp only [abs_of_nonneg (sq_nonneg (Q w z'))]
      have h1 : |Q w z'| ^ 2 = (Q w z') ^ 2 := sq_abs _
      have h3 : (Q w z') ^ 2 ≤ B ^ 2 := by
        rw [← h1]; exact pow_le_pow_left₀ (abs_nonneg _) (hQb' w z') 2
      exact mul_le_mul (hCK w z) h3 (sq_nonneg _) hCK0
    · filter_upwards with w
      have h1 : Continuous (fun z' : Phase => |K w z|) := continuous_const
      have h2 : Continuous (fun z' : Phase => Q w z') :=
        hQc.comp (continuous_const.prodMk continuous_id)
      exact h1.mul (h2.pow 2)
  have hG_le : ∀ z' : Phase,
      ∫ w : Phase, |K w z| * (Q w z') ^ 2 ∂μ ≤ CK * B ^ 2 := by
    intro z'
    have hKcont : Continuous (fun w : Phase => |K w z|) :=
      (hKc.comp (continuous_id.prodMk (continuous_const (y := z)))).abs
    have hQcont : Continuous (fun w : Phase => Q w z') :=
      hQc.comp (continuous_id.prodMk (continuous_const (y := z')))
    have hLint : Integrable (fun w : Phase => |K w z| * (Q w z') ^ 2) μ := by
      refine Integrable.of_bound (hKcont.mul (hQcont.pow 2)).aestronglyMeasurable (CK * B ^ 2)
        (Filter.Eventually.of_forall fun w => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_abs]
      simp only [abs_of_nonneg (sq_nonneg (Q w z'))]
      have h3 : (Q w z') ^ 2 ≤ B ^ 2 := by
        have h1 : |Q w z'| ^ 2 = (Q w z') ^ 2 := sq_abs _
        rw [← h1]; exact pow_le_pow_left₀ (abs_nonneg _) (hQb' w z') 2
      exact mul_le_mul (hCK w z) h3 (sq_nonneg _) hCK0
    calc ∫ w : Phase, |K w z| * (Q w z') ^ 2 ∂μ
        ≤ ∫ _w : Phase, CK * B ^ 2 ∂μ := by
          refine integral_mono_ae hLint (integrable_const (CK * B ^ 2))
            (Filter.Eventually.of_forall fun w => ?_)
          simp only []
          have h3 : (Q w z') ^ 2 ≤ B ^ 2 := by
            have h1 : |Q w z'| ^ 2 = (Q w z') ^ 2 := sq_abs _
            rw [← h1]; exact pow_le_pow_left₀ (abs_nonneg _) (hQb' w z') 2
          exact mul_le_mul (hCK w z) h3 (sq_nonneg _) hCK0
      _ = CK * B ^ 2 := by rw [integral_const, probReal_univ, one_smul]
  have hG_int : Integrable (fun z' : Phase =>
      CR * (∫ w : Phase, |K w z| * (Q w z') ^ 2 ∂μ)) μ := by
    refine Integrable.of_bound (hG_cont.const_mul CR).aestronglyMeasurable
      (CR * (CK * B ^ 2)) ?_
    filter_upwards with z'
    rw [Real.norm_eq_abs, abs_of_nonneg
      (mul_nonneg hCR0 (integral_nonneg fun w => mul_nonneg (abs_nonneg _) (sq_nonneg _)))]
    exact mul_le_mul_of_nonneg_left (hG_le z') hCR0
  have hstep : ∫ z' : Phase, F z' ^ 2 ∂μ ≤
      CR * ∫ z' : Phase, (∫ w : Phase, |K w z| * (Q w z') ^ 2 ∂μ) ∂μ := by
    calc ∫ z' : Phase, F z' ^ 2 ∂μ
        ≤ ∫ z' : Phase, CR * (∫ w : Phase, |K w z| * (Q w z') ^ 2 ∂μ) ∂μ :=
          integral_mono_ae hintF2 hG_int (Filter.Eventually.of_forall hpoint)
      _ = CR * ∫ z' : Phase, (∫ w : Phase, |K w z| * (Q w z') ^ 2 ∂μ) ∂μ := by
          rw [integral_const_mul]
  -- Fubini
  have hFprod_cont : Continuous (Function.uncurry
      (fun z' w : Phase => |K w z| * (Q w z') ^ 2)) := by
    change Continuous (fun p : Phase × Phase => |K p.2 z| * (Q p.2 p.1) ^ 2)
    have h1 : Continuous (fun p : Phase × Phase => |K p.2 z|) :=
      (hKc.comp (continuous_snd.prodMk (continuous_const (y := z)))).abs
    have h2 : Continuous (fun p : Phase × Phase => Q p.2 p.1) :=
      hQc.comp (continuous_snd.prodMk continuous_fst)
    exact h1.mul (h2.pow 2)
  have hFprod_int : Integrable (Function.uncurry
      (fun z' w : Phase => |K w z| * (Q w z') ^ 2)) (μ.prod μ) := by
    refine Integrable.of_bound hFprod_cont.aestronglyMeasurable (CK * B ^ 2)
      (Filter.Eventually.of_forall fun p => ?_)
    change ‖|K p.2 z| * (Q p.2 p.1) ^ 2‖ ≤ CK * B ^ 2
    rw [Real.norm_eq_abs, abs_mul, abs_abs]
    simp only [abs_of_nonneg (sq_nonneg (Q p.2 p.1))]
    have h3 : (Q p.2 p.1) ^ 2 ≤ B ^ 2 := by
      have h1 : |Q p.2 p.1| ^ 2 = (Q p.2 p.1) ^ 2 := sq_abs _
      rw [← h1]; exact pow_le_pow_left₀ (abs_nonneg _) (hQb' p.2 p.1) 2
    exact mul_le_mul (hCK p.2 z) h3 (sq_nonneg _) hCK0
  have hswap : ∫ z' : Phase, (∫ w : Phase, |K w z| * (Q w z') ^ 2 ∂μ) ∂μ =
      ∫ w : Phase, |K w z| * (∫ z' : Phase, (Q w z') ^ 2 ∂μ) ∂μ := by
    rw [integral_integral_swap (f := fun z' w : Phase => |K w z| * (Q w z') ^ 2) hFprod_int]
    refine integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
    simp only []
    exact integral_const_mul (|K w z|) (fun z' : Phase => (Q w z') ^ 2)
  have hinner_le : ∀ w : Phase,
      ∫ z' : Phase, (Q w z') ^ 2 ∂μ ≤ M ^ 2 := by
    intro w
    have hsq := rowL2_sq μ Q w
    have hle := hQrow w
    have hpow : (rowL2 μ Q w) ^ 2 ≤ M ^ 2 :=
      pow_le_pow_left₀ (Real.sqrt_nonneg _) hle 2
    rwa [hsq] at hpow
  have hQn_cont : Continuous (fun w : Phase => ∫ z' : Phase, (Q w z') ^ 2 ∂μ) := by
    refine continuous_of_dominated (μ := μ) (F := fun w z' => (Q w z') ^ 2)
      (bound := fun _ => B ^ 2) ?_ ?_ (integrable_const (B ^ 2)) ?_
    · intro w
      have hcont : Continuous (fun z' : Phase => Q w z') :=
        hQc.comp (continuous_const.prodMk continuous_id)
      exact (hcont.pow 2).aestronglyMeasurable
    · intro w
      filter_upwards with z'
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      have h3 : (Q w z') ^ 2 ≤ B ^ 2 := by
        have h1 : |Q w z'| ^ 2 = (Q w z') ^ 2 := sq_abs _
        rw [← h1]; exact pow_le_pow_left₀ (abs_nonneg _) (hQb' w z') 2
      simpa using h3
    · filter_upwards with z'
      have hcont : Continuous (fun w : Phase => Q w z') :=
        hQc.comp (continuous_id.prodMk (continuous_const (y := z')))
      exact hcont.pow 2
  have hK_cont_w : Continuous (fun w : Phase => |K w z|) :=
    (hKc.comp (continuous_id.prodMk (continuous_const (y := z)))).abs
  have hLHSint : Integrable (fun w : Phase =>
      |K w z| * (∫ z' : Phase, (Q w z') ^ 2 ∂μ)) μ := by
    refine Integrable.of_bound (hK_cont_w.mul hQn_cont).aestronglyMeasurable (CK * M ^ 2)
      (Filter.Eventually.of_forall fun w => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_abs]
    have hQn0 : 0 ≤ ∫ z' : Phase, (Q w z') ^ 2 ∂μ := integral_nonneg fun z' => sq_nonneg _
    rw [abs_of_nonneg hQn0]
    exact mul_le_mul (hCK w z) (hinner_le w) hQn0 hCK0
  have hRHSint : Integrable (fun w : Phase => |K w z| * M ^ 2) μ := by
    refine Integrable.of_bound (hK_cont_w.mul continuous_const).aestronglyMeasurable (CK * M ^ 2)
      (Filter.Eventually.of_forall fun w => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_abs]
    simp only [abs_of_nonneg (sq_nonneg M)]
    exact mul_le_mul (hCK w z) (le_refl (M ^ 2)) (sq_nonneg M) hCK0
  have houter_le : ∫ w : Phase, |K w z| * (∫ z' : Phase, (Q w z') ^ 2 ∂μ) ∂μ ≤
      CR * M ^ 2 := by
    calc ∫ w : Phase, |K w z| * (∫ z' : Phase, (Q w z') ^ 2 ∂μ) ∂μ
        ≤ ∫ w : Phase, |K w z| * M ^ 2 ∂μ :=
          integral_mono_ae hLHSint hRHSint
            (Filter.Eventually.of_forall fun w =>
              mul_le_mul_of_nonneg_left (hinner_le w) (abs_nonneg _))
      _ = (∫ w : Phase, |K w z| ∂μ) * M ^ 2 := by rw [integral_mul_const]
      _ ≤ CR * M ^ 2 := mul_le_mul_of_nonneg_right (hKcol z) (sq_nonneg M)
  have hbound_sq : ∫ z' : Phase, F z' ^ 2 ∂μ ≤ (CR * M) ^ 2 := by
    calc ∫ z' : Phase, F z' ^ 2 ∂μ
        ≤ CR * ∫ z' : Phase, (∫ w : Phase, |K w z| * (Q w z') ^ 2 ∂μ) ∂μ := hstep
      _ = CR * ∫ w : Phase, |K w z| * (∫ z' : Phase, (Q w z') ^ 2 ∂μ) ∂μ := by
          rw [hswap]
      _ ≤ CR * (CR * M ^ 2) := mul_le_mul_of_nonneg_left houter_le hCR0
      _ = (CR * M) ^ 2 := by ring
  calc rowL2 μ (fun z z' => ∫ w : Phase, K w z * Q w z' ∂μ) z
      = Real.sqrt (∫ z' : Phase, F z' ^ 2 ∂μ) := rfl
    _ ≤ Real.sqrt ((CR * M) ^ 2) := Real.sqrt_le_sqrt hbound_sq
    _ = CR * M := Real.sqrt_sq (mul_nonneg hCR0 hM0)

end RieszChaos.ProofsB.SoftGrad
