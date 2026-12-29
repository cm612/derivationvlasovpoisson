module

public import RieszChaos.ProofsB.VarSup.Uniform
public import RieszChaos.ProofsB.VarSup.Integrate
public import RieszChaos.Main.CentredSigma

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace RieszChaos.ProofsB

/-- A kernel that is uniformly negative on a rectangle of positive measure
cannot represent the zero operator. -/
theorem varSup_loss_test {μ : Measure Phase} [IsProbabilityMeasure μ]
    {K : Phase → Phase → ℝ} {R : ℝ≥0∞} (hu : VarSupUniform μ K R)
    (hr : RepresentsIntegralOperator K (0 : VarSupOp μ))
    {A B : Set Phase} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (ha : 0 < μ A) (hb : 0 < μ B)
    (hK : ∀ x ∈ A, ∀ y ∈ B, K x y ≤ -1) : False := by
  let test : Lp ℝ 2 μ := indicatorConstLp 2 hB (measure_ne_top μ B) 1
  have htest : (test : Phase → ℝ) =ᵐ[μ] B.indicator (fun _ => 1) :=
    indicatorConstLp_coeFn
  have hz : ∀ᵐ x ∂μ.restrict A, (∫ y, K x y * test y ∂μ) = 0 := by
    apply (ae_restrict_iff' hA).2
    filter_upwards [hr test, Lp.coeFn_zero ℝ 2 μ] with x hx hx0 _
    change (0 : Lp ℝ 2 μ) x = ∫ y, K x y * test y ∂μ at hx
    simpa only [hx0, Pi.zero_apply] using hx.symm
  obtain ⟨x, hxA, hx0⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae ha.ne' hz
  have hint : Integrable (K x) μ :=
    ⟨hu.meas.of_uncurry_left.aestronglyMeasurable, (hu.row x).trans_lt hu.fin⟩
  have hzero : (∫ y in B, K x y ∂μ) = 0 := by
    rw [← integral_indicator hB]
    refine (integral_congr_ae ?_).trans hx0
    filter_upwards [htest] with y hy
    change B.indicator (K x) y = K x y * test y
    rw [show test y = B.indicator (fun _ => (1 : ℝ)) y from hy]
    by_cases hyB : y ∈ B <;> simp [hyB]
  have hle := setIntegral_mono_on (s := B) hint.integrableOn
    (integrable_const (-1 : ℝ) (μ := μ.restrict B)) hB (hK x hxA)
  rw [hzero, setIntegral_const, smul_eq_mul, mul_neg_one] at hle
  have hpos : 0 < μ.real B := ENNReal.toReal_pos hb.ne' (measure_ne_top μ B)
  exact (not_le_of_gt (neg_lt_zero.mpr hpos)) hle

/-- Every nonempty open set has positive initial-profile mass. -/
theorem varSup_loss_open_pos {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hf : BaseProfile α T f) {A : Set Phase} (ho : IsOpen A) (hne : A.Nonempty) :
    0 < vlasovMeasure f 0 A := by
  obtain ⟨z, hz⟩ := hne
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp ho z hz
  exact (hf.vlasovMeasure_ball_pos z r hr).trans_le (measure_mono hsub)

end RieszChaos.ProofsB
