module

public import RieszChaos.ProofsB.SoftReverse.RvsFinI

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

/-- Orthogonal projection onto `rvsW` through the orthonormal basis. -/
noncomputable def rvsProj (μ : Measure Ω) (c : Ω → X) (u : EuclideanSpace ℝ X) :
    EuclideanSpace ℝ X :=
  ∑ i, inner ℝ (rvsFinB μ c i : EuclideanSpace ℝ X) u • (rvsFinB μ c i : EuclideanSpace ℝ X)

lemma rvsProj_mem (μ : Measure Ω) (c : Ω → X) (u : EuclideanSpace ℝ X) :
    rvsProj μ c u ∈ rvsW μ c :=
  (rvsW μ c).sum_mem fun i _ => (rvsW μ c).smul_mem _ (rvsFinB μ c i).2

lemma inner_proj_right (μ : Measure Ω) (c : Ω → X) (u : EuclideanSpace ℝ X)
    (i : Fin (Module.finrank ℝ (rvsW μ c))) :
    inner ℝ (rvsProj μ c u) (rvsFinB μ c i : EuclideanSpace ℝ X) =
      inner ℝ u (rvsFinB μ c i : EuclideanSpace ℝ X) := by
  unfold rvsProj
  rw [sum_inner]
  simp only [real_inner_smul_left, rvsB_orth]
  simp [real_inner_comm]

lemma inner_perp (μ : Measure Ω) (c : Ω → X) (u : EuclideanSpace ℝ X)
    {w : EuclideanSpace ℝ X} (hw : w ∈ rvsW μ c) :
    inner ℝ (u - rvsProj μ c u) w = 0 := by
  have hdec : w = ∑ i, inner ℝ (rvsFinB μ c i : EuclideanSpace ℝ X) w •
      (rvsFinB μ c i : EuclideanSpace ℝ X) := by
    have h := congrArg Subtype.val ((rvsFinB μ c).sum_repr' ⟨w, hw⟩)
    simpa [Submodule.coe_sum] using h.symm
  rw [hdec, inner_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [real_inner_smul_right, inner_sub_left, inner_proj_right, sub_self, mul_zero]

/-- The averaged kernel as an inner product on `EuclideanSpace ℝ X`. -/
lemma rvsPr_eq_inner (μ : Measure Ω) (c : Ω → X) (F : Ω × Ω → ℝ) (z w : Ω) :
    rvsPr μ c F z w = inner ℝ (rvsCvK μ c z) (rvsOp μ c F (rvsCvK μ c w)) := by
  simp only [rvsPr, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, rvsOp_apply, rvsCvK,
    WithLp.ofLp_toLp, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  ring

/-- Symmetry in the operator gives the projection identity. -/
lemma inner_eq_proj (μ : Measure Ω) [IsProbabilityMeasure μ] (c : Ω → X)
    (hc : ∀ x, MeasurableSet (c ⁻¹' {x})) (F : Ω × Ω → ℝ)
    (hsym : ∀ x y, rvsFinM μ c F x y = rvsFinM μ c F y x)
    (hF : Integrable F (μ.prod μ)) (hcent : ∀ z, ∫ w, F (z, w) ∂μ = 0)
    (u v : EuclideanSpace ℝ X) :
    inner ℝ u (rvsOp μ c F v) = inner ℝ (rvsProj μ c u) (rvsOp μ c F (rvsProj μ c v)) := by
  have hmem := rvsOp_mem μ c hc F hF hsym hcent
  have step1 : inner ℝ u (rvsOp μ c F v) = inner ℝ (rvsProj μ c u) (rvsOp μ c F v) := by
    have h := inner_perp μ c u (hmem v)
    rw [inner_sub_left, sub_eq_zero] at h
    exact h
  have step2 : inner ℝ (rvsProj μ c u) (rvsOp μ c F (v - rvsProj μ c v)) = 0 := by
    have h2 := inner_perp μ c v (hmem (rvsProj μ c u))
    have h3 : inner ℝ (rvsOp μ c F (rvsProj μ c u)) (v - rvsProj μ c v) = 0 := by
      rw [real_inner_comm]; exact h2
    rw [← rvsOp_symm μ c F hsym, h3]
  have hsplit : rvsOp μ c F v = rvsOp μ c F (rvsProj μ c v) + rvsOp μ c F (v - rvsProj μ c v) := by
    rw [← map_add, add_sub_cancel]
  rw [step1, hsplit, inner_add_right, step2, add_zero]

end RieszChaos.ProofsB
