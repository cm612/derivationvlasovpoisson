module

public import RieszChaos.ProofsB.E4DiscSup.E4DiscSupSupport
public import RieszChaos.Proofs.KernelAdjoint
public import RieszChaos.Proofs.HSkernel
public import RieszChaos.ProofsB.ExactCoulombProjection
public import RieszChaos.ProofsB.E4Inc.E4IncPhysRowPair
public import RieszChaos.ProofsB.E4Inc.E4IncPhysFinalCore

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
set_option linter.unnecessarySimpa false
set_option linter.style.haveILetI false

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology ENNReal NNReal InnerProduct InnerProductSpace

namespace RieszChaos.ProofsB

open RieszChaos RieszChaos.Proofs RieszChaos.ProofsB
open RieszChaos.ProofsB.E3 RieszChaos.ProofsB.E4Inc

set_option maxHeartbeats 790000 in
/-- Integrability on `μ × μ` of a product with a bounded left kernel and a
column-`L¹` right kernel against an integrable function of the second
variable. -/
lemma integrable_mul_prod_left_bdd_col {μ : Measure Phase} [IsProbabilityMeasure μ]
    {P Q : Phase → Phase → ℝ}
    (hPm : Measurable (fun p : Phase × Phase => P p.1 p.2))
    (hQm : Measurable (fun p : Phase × Phase => Q p.1 p.2))
    {CP CQ : ℝ} (hCP0 : 0 ≤ CP) (hCQ0 : 0 ≤ CQ)
    (hPb : ∀ z z', |P z z'| ≤ CP)
    (hQcol_int : ∀ z' : Phase, Integrable (fun w : Phase => |Q w z'|) μ)
    (hQcol_bound : ∀ z' : Phase, ∫ w : Phase, |Q w z'| ∂μ ≤ CQ)
    {g : Phase → ℝ} (hg : Integrable g μ) (z : Phase) :
    Integrable (fun p : Phase × Phase => P z p.1 * (Q p.1 p.2 * g p.2)) (μ.prod μ) := by
  let F : Phase × Phase → ℝ := fun p => P z p.1 * (Q p.1 p.2 * g p.2)
  have hPsec : Measurable (fun y : Phase => P z y) := measurable_slice_right hPm z
  have hFmeas : AEStronglyMeasurable F (μ.prod μ) := by
    have h1 : AEStronglyMeasurable (fun p : Phase × Phase => P z p.1) (μ.prod μ) :=
      (hPsec.comp measurable_fst).aestronglyMeasurable
    have h2 : AEStronglyMeasurable (fun p : Phase × Phase => Q p.1 p.2) (μ.prod μ) :=
      hQm.aestronglyMeasurable
    have h3 : AEStronglyMeasurable (fun p : Phase × Phase => g p.2) (μ.prod μ) :=
      hg.aestronglyMeasurable.comp_quasiMeasurePreserving
        (Measure.quasiMeasurePreserving_snd (μ := μ) (ν := μ))
    exact h1.mul (h2.mul h3)
  have hinner : ∀ᵐ y' ∂μ, Integrable (fun y : Phase => F (y, y')) μ := by
    filter_upwards with y'
    have hQsec : Measurable (fun y : Phase => Q y y') := measurable_slice_left hQm y'
    have hgm : Measurable (fun _ : Phase => g y') := measurable_const
    have hsm : AEStronglyMeasurable (fun y : Phase => F (y, y')) μ :=
      (hPsec.mul (hQsec.mul hgm)).aestronglyMeasurable
    have hmaj : Integrable (fun y : Phase => (CP * |g y'|) * |Q y y'|) μ :=
      (hQcol_int y').const_mul (CP * |g y'|)
    refine Integrable.mono' hmaj hsm (Filter.Eventually.of_forall fun y => ?_)
    dsimp only [F]
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    calc |P z y| * (|Q y y'| * |g y'|)
        ≤ CP * (|Q y y'| * |g y'|) := by
          exact mul_le_mul_of_nonneg_right (hPb z y) (mul_nonneg (abs_nonneg _) (abs_nonneg _))
      _ = (CP * |g y'|) * |Q y y'| := by ring
  have hout_meas : AEStronglyMeasurable
      (fun y' : Phase => ∫ y : Phase, ‖F (y, y')‖ ∂μ) μ := by
    have hFs : AEStronglyMeasurable (fun p : Phase × Phase => ‖F (p.2, p.1)‖) (μ.prod μ) :=
      hFmeas.norm.comp_measurePreserving (Measure.measurePreserving_swap :
        MeasurePreserving (Prod.swap : Phase × Phase → Phase × Phase) (μ.prod μ) (μ.prod μ))
    have h := hFs.integral_prod_right' (ν := μ)
    exact h
  have hout : Integrable (fun y' : Phase => ∫ y : Phase, ‖F (y, y')‖ ∂μ) μ := by
    have hmajor : Integrable (fun y' : Phase => (CP * CQ) * |g y'|) μ := by
      simpa [Real.norm_eq_abs] using (hg.norm.const_mul (CP * CQ))
    refine Integrable.mono' hmajor hout_meas ?_
    filter_upwards [hinner] with y' hy'
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    have hmajslice : Integrable (fun y : Phase => (CP * |g y'|) * |Q y y'|) μ :=
      (hQcol_int y').const_mul (CP * |g y'|)
    have hmono : (∫ y : Phase, ‖F (y, y')‖ ∂μ) ≤
        ∫ y : Phase, (CP * |g y'|) * |Q y y'| ∂μ := by
      refine integral_mono hy'.norm hmajslice fun y => ?_
      dsimp only [F]
      rw [Real.norm_eq_abs, abs_mul, abs_mul]
      calc |P z y| * (|Q y y'| * |g y'|)
          ≤ CP * (|Q y y'| * |g y'|) :=
            mul_le_mul_of_nonneg_right (hPb z y) (mul_nonneg (abs_nonneg _) (abs_nonneg _))
        _ = (CP * |g y'|) * |Q y y'| := by ring
    have hval : (∫ y : Phase, (CP * |g y'|) * |Q y y'| ∂μ) =
        (CP * |g y'|) * ∫ y : Phase, |Q y y'| ∂μ := integral_const_mul _ _
    calc (∫ y : Phase, ‖F (y, y')‖ ∂μ)
        ≤ (CP * |g y'|) * ∫ y : Phase, |Q y y'| ∂μ := hmono.trans_eq hval
      _ ≤ (CP * |g y'|) * CQ :=
          mul_le_mul_of_nonneg_left (hQcol_bound y') (mul_nonneg hCP0 (abs_nonneg _))
      _ = (CP * CQ) * |g y'| := by ring
  exact (integrable_prod_iff' hFmeas).mpr ⟨hinner, hout⟩

end RieszChaos.ProofsB

namespace RieszChaos.ProofsB

open MeasureTheory Set Filter Topology
open scoped Topology ENNReal NNReal InnerProduct InnerProductSpace

open RieszChaos RieszChaos.Proofs RieszChaos.ProofsB

set_option maxHeartbeats 790000 in
/-- Composition of integral operators when the left kernel is bounded and the
right kernel has column `L¹` bounds. -/
lemma representsIntegralOperator_kernelComposition_of_left_bdd_col
    {μ : Measure Phase} [IsProbabilityMeasure μ] {P Q : Phase → Phase → ℝ}
    (hPm : Measurable (fun p : Phase × Phase => P p.1 p.2))
    (hQm : Measurable (fun p : Phase × Phase => Q p.1 p.2))
    {CP CQ : ℝ} (hCP0 : 0 ≤ CP) (hCQ0 : 0 ≤ CQ)
    (hPb : ∀ z z', |P z z'| ≤ CP)
    (hQcol_int : ∀ z' : Phase, Integrable (fun w : Phase => |Q w z'|) μ)
    (hQcol_bound : ∀ z' : Phase, ∫ w : Phase, |Q w z'| ∂μ ≤ CQ)
    {TP TQ : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ}
    (hTP : RepresentsIntegralOperator P TP) (hTQ : RepresentsIntegralOperator Q TQ) :
    RepresentsIntegralOperator (kernelComposition μ P Q) (TP ∘L TQ) := by
  intro f
  have hfint : Integrable (f : Phase → ℝ) μ := (Lp.memLp f).integrable one_le_two
  filter_upwards [hTP (TQ f)] with z hz
  simp only [ContinuousLinearMap.comp_apply] at hz ⊢
  rw [hz]
  have hInt : Integrable (fun p : Phase × Phase =>
      P z p.1 * (Q p.1 p.2 * (f : Phase → ℝ) p.2)) (μ.prod μ) :=
    integrable_mul_prod_left_bdd_col hPm hQm hCP0 hCQ0 hPb hQcol_int hQcol_bound hfint z
  have hstep1 : (∫ y : Phase, P z y * ((TQ f : Lp ℝ 2 μ) : Phase → ℝ) y ∂μ) =
      ∫ y : Phase, ∫ y' : Phase,
        P z y * (Q y y' * (f : Phase → ℝ) y') ∂μ ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards [hTQ f] with y hy
    rw [hy, ← integral_const_mul]
  have hInt' : Integrable (Function.uncurry (fun x y : Phase =>
      P z x * (Q x y * (f : Phase → ℝ) y))) (μ.prod μ) := by
    change Integrable (fun p : Phase × Phase =>
      P z p.1 * (Q p.1 p.2 * (f : Phase → ℝ) p.2)) (μ.prod μ)
    exact hInt
  have hswap := integral_integral_swap hInt'
  have hstep3 : (∫ y' : Phase, ∫ y : Phase,
        P z y * (Q y y' * (f : Phase → ℝ) y') ∂μ ∂μ) =
      ∫ y' : Phase, kernelComposition μ P Q z y' * (f : Phase → ℝ) y' ∂μ := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun y' => ?_)
    dsimp only
    have h1 : (∫ y : Phase, P z y * (Q y y' * (f : Phase → ℝ) y') ∂μ) =
        (∫ y : Phase, P z y * Q y y' ∂μ) * (f : Phase → ℝ) y' := by
      rw [show (fun y : Phase => P z y * (Q y y' * (f : Phase → ℝ) y')) =
          (fun y : Phase => (P z y * Q y y') * (f : Phase → ℝ) y') by
        funext y; ring]
      exact integral_mul_const _ _
    rw [h1]
    rfl
  calc (∫ y : Phase, P z y * ((TQ f : Lp ℝ 2 μ) : Phase → ℝ) y ∂μ)
      = ∫ y : Phase, ∫ y' : Phase,
          P z y * (Q y y' * (f : Phase → ℝ) y') ∂μ ∂μ := hstep1
    _ = ∫ y' : Phase, ∫ y : Phase,
          P z y * (Q y y' * (f : Phase → ℝ) y') ∂μ ∂μ := hswap
    _ = ∫ y' : Phase, kernelComposition μ P Q z y' * (f : Phase → ℝ) y' ∂μ := hstep3

set_option maxHeartbeats 790000 in
/-- Composition of integral operators when the left kernel has row `L¹`
bounds and the right kernel is bounded. -/
lemma representsIntegralOperator_kernelComposition_of_row_l1_right_bdd
    {μ : Measure Phase} [IsProbabilityMeasure μ] {R P : Phase → Phase → ℝ}
    (hRm : Measurable (fun p : Phase × Phase => R p.1 p.2))
    (hPm : Measurable (fun p : Phase × Phase => P p.1 p.2))
    {CR CP : ℝ} (hCR0 : 0 ≤ CR) (hCP0 : 0 ≤ CP)
    (hPb : ∀ z z', |P z z'| ≤ CP)
    (hRrow_int : ∀ z : Phase, Integrable (fun w : Phase => |R z w|) μ)
    (hRrow_bound : ∀ z : Phase, ∫ w : Phase, |R z w| ∂μ ≤ CR)
    {TR TP : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ}
    (hTR : RepresentsIntegralOperator R TR) (hTP : RepresentsIntegralOperator P TP) :
    RepresentsIntegralOperator (kernelComposition μ R P) (TR ∘L TP) := by
  intro f
  have hfint : Integrable (f : Phase → ℝ) μ := (Lp.memLp f).integrable one_le_two
  filter_upwards [hTR (TP f)] with z hz
  simp only [ContinuousLinearMap.comp_apply] at hz ⊢
  rw [hz]
  have hInt : Integrable (fun p : Phase × Phase =>
      R z p.1 * (P p.1 p.2 * (f : Phase → ℝ) p.2)) (μ.prod μ) := by
    have hRmeas : AEStronglyMeasurable (fun p : Phase × Phase => R z p.1) (μ.prod μ) :=
      ((measurable_slice_right hRm z).comp measurable_fst).aestronglyMeasurable
    have hPmeas : AEStronglyMeasurable (fun p : Phase × Phase => P p.1 p.2) (μ.prod μ) :=
      hPm.aestronglyMeasurable
    have hfmeas : AEStronglyMeasurable (fun p : Phase × Phase => (f : Phase → ℝ) p.2)
        (μ.prod μ) :=
      (Lp.aestronglyMeasurable f).comp_quasiMeasurePreserving
        (Measure.quasiMeasurePreserving_snd (μ := μ) (ν := μ))
    have hmeas : AEStronglyMeasurable (fun p : Phase × Phase =>
        R z p.1 * (P p.1 p.2 * (f : Phase → ℝ) p.2)) (μ.prod μ) :=
      hRmeas.mul (hPmeas.mul hfmeas)
    have hfabs : Integrable (fun y' : Phase => CP * |(f : Phase → ℝ) y'|) μ := by
      simpa [Real.norm_eq_abs] using hfint.norm.const_mul CP
    have hmajor : Integrable (fun p : Phase × Phase =>
        |R z p.1| * (CP * |(f : Phase → ℝ) p.2|)) (μ.prod μ) :=
      (hRrow_int z).mul_prod hfabs
    refine Integrable.mono' hmajor hmeas (Filter.Eventually.of_forall fun p => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (hPb p.1 p.2) (abs_nonneg _)) (abs_nonneg _)
  have hstep1 : (∫ y : Phase, R z y * ((TP f : Lp ℝ 2 μ) : Phase → ℝ) y ∂μ) =
      ∫ y : Phase, ∫ y' : Phase,
        R z y * (P y y' * (f : Phase → ℝ) y') ∂μ ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards [hTP f] with y hy
    rw [hy, ← integral_const_mul]
  have hInt' : Integrable (Function.uncurry (fun x y : Phase =>
      R z x * (P x y * (f : Phase → ℝ) y))) (μ.prod μ) := by
    change Integrable (fun p : Phase × Phase =>
      R z p.1 * (P p.1 p.2 * (f : Phase → ℝ) p.2)) (μ.prod μ)
    exact hInt
  have hswap := integral_integral_swap hInt'
  have hstep3 : (∫ y' : Phase, ∫ y : Phase,
        R z y * (P y y' * (f : Phase → ℝ) y') ∂μ ∂μ) =
      ∫ y' : Phase, kernelComposition μ R P z y' * (f : Phase → ℝ) y' ∂μ := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun y' => ?_)
    dsimp only
    have h1 : (∫ y : Phase, R z y * (P y y' * (f : Phase → ℝ) y') ∂μ) =
        (∫ y : Phase, R z y * P y y' ∂μ) * (f : Phase → ℝ) y' := by
      rw [show (fun y : Phase => R z y * (P y y' * (f : Phase → ℝ) y')) =
          (fun y : Phase => (R z y * P y y') * (f : Phase → ℝ) y') by
        funext y; ring]
      exact integral_mul_const _ _
    rw [h1]
    rfl
  calc (∫ y : Phase, R z y * ((TP f : Lp ℝ 2 μ) : Phase → ℝ) y ∂μ)
      = ∫ y : Phase, ∫ y' : Phase,
          R z y * (P y y' * (f : Phase → ℝ) y') ∂μ ∂μ := hstep1
    _ = ∫ y' : Phase, ∫ y : Phase,
          R z y * (P y y' * (f : Phase → ℝ) y') ∂μ ∂μ := hswap
    _ = ∫ y' : Phase, kernelComposition μ R P z y' * (f : Phase → ℝ) y' ∂μ := hstep3

end RieszChaos.ProofsB

namespace RieszChaos.ProofsB

open MeasureTheory Set Filter Topology
open scoped Topology ENNReal NNReal InnerProduct InnerProductSpace

open RieszChaos RieszChaos.Proofs RieszChaos.ProofsB

end RieszChaos.ProofsB
