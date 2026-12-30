module

public import RieszChaos.ProofsB.SoftReverse.RvsFinK
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace RieszChaos.ProofsB

attribute [local instance] Classical.propDecidable

variable {Ω : Type*} [MeasurableSpace Ω] {X : Type} [Fintype X]

lemma rvsEV_meas (μ : Measure Ω) (c : Ω → X) (hc : ∀ x, MeasurableSet (c ⁻¹' {x})) :
    Measurable (rvsEV μ c) := by
  have : rvsEV μ c = fun z => WithLp.toLp 2 (fun i =>
      ∑ x, (rvsFinB μ c i : EuclideanSpace ℝ X) x * rvsCv μ c x z) := by
    funext z
    unfold rvsEV
    simp only [inner_cvK]
  rw [this]
  exact (WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.2 fun i =>
    Finset.measurable_sum _ fun x _ => measurable_const.mul (rvsCv_meas μ c hc x))

lemma rvsEV_int (μ : Measure Ω) [IsProbabilityMeasure μ] (c : Ω → X)
    (hc : ∀ x, MeasurableSet (c ⁻¹' {x})) :
    Integrable (rvsEV μ c) μ := by
  obtain ⟨C, hC⟩ := rvsEV_bdd μ c
  exact Integrable.of_bound (rvsEV_meas μ c hc).aestronglyMeasurable C (ae_of_all _ fun z => hC z)

/-- Linear combinations of the basis. -/
noncomputable def rvsAsum (μ : Measure Ω) (c : Ω → X)
    (a : Fin (Module.finrank ℝ (rvsW μ c)) → ℝ) : EuclideanSpace ℝ X :=
  ∑ i, a i • (rvsFinB μ c i : EuclideanSpace ℝ X)

lemma rvsAsum_mem (μ : Measure Ω) (c : Ω → X)
    (a : Fin (Module.finrank ℝ (rvsW μ c)) → ℝ) : rvsAsum μ c a ∈ rvsW μ c :=
  (rvsW μ c).sum_mem fun i _ => (rvsW μ c).smul_mem _ (rvsFinB μ c i).2

lemma inner_asum (μ : Measure Ω) (c : Ω → X)
    (a a' : Fin (Module.finrank ℝ (rvsW μ c)) → ℝ) :
    inner ℝ (rvsAsum μ c a) (rvsAsum μ c a') = ∑ i, a i * a' i := by
  unfold rvsAsum
  rw [inner_sum_smul_sum (fun i => (rvsFinB μ c i : EuclideanSpace ℝ X))
    (fun i => (rvsFinB μ c i : EuclideanSpace ℝ X))]
  simp only [rvsB_orth, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

lemma inner_EV_eq (μ : Measure Ω) (c : Ω → X)
    (a : EuclideanSpace ℝ (Fin (Module.finrank ℝ (rvsW μ c)))) (z : Ω) :
    inner ℝ (rvsEV μ c z) a = inner ℝ (rvsAsum μ c a) (rvsCvK μ c z) := by
  conv_lhs => rw [PiLp.inner_apply]
  unfold rvsAsum
  rw [sum_inner]
  simp only [rvsEV, RCLike.inner_apply, conj_trivial, WithLp.ofLp_toLp, real_inner_smul_left]

lemma diag_sum (μ : Measure Ω) (c : Ω → X) (A A' : EuclideanSpace ℝ X) (hA : A ∈ rvsW μ c) :
    ∑ x, ∑ y, A x * A' y * (if x = y then μ.real (c ⁻¹' {x}) * (μ.real (c ⁻¹' {x}))⁻¹ else 0) =
      ∑ x, A x * A' x := by
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  by_cases hp : μ.real (c ⁻¹' {x}) = 0
  · simp [hA.1 x hp]
  · rw [mul_assoc, mul_inv_cancel₀ hp, mul_one]

lemma inner_eq_sum_real (u v : EuclideanSpace ℝ X) :
    inner ℝ u v = ∑ x, u x * v x := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  exact Finset.sum_congr rfl fun x _ => mul_comm _ _

/-- Covariance identity of the feature map. -/
lemma rvsEV_cov (μ : Measure Ω) [IsProbabilityMeasure μ] (c : Ω → X)
    (hc : ∀ x, MeasurableSet (c ⁻¹' {x}))
    (a a' : EuclideanSpace ℝ (Fin (Module.finrank ℝ (rvsW μ c)))) :
    ∫ z, inner ℝ (rvsEV μ c z) a * inner ℝ (rvsEV μ c z) a' ∂μ = inner ℝ a a' := by
  have key : ∀ z, inner ℝ (rvsEV μ c z) a * inner ℝ (rvsEV μ c z) a' =
      inner ℝ (rvsAsum μ c a) (rvsCvK μ c z) * inner ℝ (rvsAsum μ c a') (rvsCvK μ c z) := by
    intro z
    rw [inner_EV_eq, inner_EV_eq]
  simp_rw [key]
  rw [integral_inner_cv_mul μ c hc, diag_sum μ c _ _ (rvsAsum_mem μ c a), ← inner_eq_sum_real,
    inner_asum, inner_eq_sum_real]

/-- The feature map has mean zero. -/
lemma rvsEV_mean (μ : Measure Ω) [IsProbabilityMeasure μ] (c : Ω → X)
    (hc : ∀ x, MeasurableSet (c ⁻¹' {x})) :
    ∫ z, rvsEV μ c z ∂μ = 0 := by
  have hmean : ∀ a : EuclideanSpace ℝ (Fin (Module.finrank ℝ (rvsW μ c))),
      inner ℝ a (∫ z, rvsEV μ c z ∂μ) = 0 := by
    intro a
    have h1 := ContinuousLinearMap.integral_comp_comm (innerSL ℝ a) (rvsEV_int μ c hc)
    simp only [innerSL_apply_apply] at h1
    rw [← h1]
    have h2 : ∀ z, inner ℝ a (rvsEV μ c z) = inner ℝ (rvsAsum μ c a) (rvsCvK μ c z) :=
      fun z => by rw [real_inner_comm, inner_EV_eq]
    simp_rw [h2]
    rw [integral_inner_cv μ c hc]
    have hW' : inner ℝ (rvsSvec μ c) (rvsAsum μ c a) = 0 := (rvsAsum_mem μ c a).2
    rw [← hW', inner_eq_sum_real]
    exact Finset.sum_congr rfl fun x _ => by simp [rvsSvec, mul_comm]
  exact inner_self_eq_zero.1 (hmean _)

end RieszChaos.ProofsB
