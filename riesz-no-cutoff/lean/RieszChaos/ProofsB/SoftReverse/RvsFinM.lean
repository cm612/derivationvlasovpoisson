module

public import RieszChaos.ProofsB.SoftReverse.RvsFinL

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

lemma rvsOp_cv_coord (μ : Measure Ω) (c : Ω → X) (F : Ω × Ω → ℝ)
    (hsym : ∀ x y, rvsFinM μ c F x y = rvsFinM μ c F y x) (z : Ω) (y : X) :
    rvsOp μ c F (rvsCvK μ c z) y = ∑ x, rvsCv μ c x z * rvsFinM μ c F x y := by
  rw [rvsOp_apply]
  simp only [rvsCvK, WithLp.ofLp_toLp]
  exact Finset.sum_congr rfl fun x _ => by rw [hsym y x]; ring

lemma rvsHL_coord (μ : Measure Ω) [IsProbabilityMeasure μ] (c : Ω → X)
    (hc : ∀ x, MeasurableSet (c ⁻¹' {x})) (F : Ω × Ω → ℝ)
    (hsym : ∀ x y, rvsFinM μ c F x y = rvsFinM μ c F y x)
    (hF : Integrable F (μ.prod μ)) (hcent : ∀ z, ∫ w, F (z, w) ∂μ = 0) (z : Ω)
    (i : Fin (Module.finrank ℝ (rvsW μ c))) :
    rvsHL μ c F (rvsEV μ c z) i = inner ℝ (rvsFinB μ c i : EuclideanSpace ℝ X)
      (rvsOp μ c F (rvsCvK μ c z)) := by
  set u := rvsCvK μ c z with hu
  have hstep1 : rvsHL μ c F (rvsEV μ c z) i = inner ℝ (rvsFinB μ c i : EuclideanSpace ℝ X)
      (rvsOp μ c F (rvsProj μ c u)) := by
    simp only [rvsHL, LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_toLp, rvsProj]
    rw [map_sum, inner_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, inner_smul_right, rvsEV, WithLp.ofLp_toLp, rvsHmat, real_inner_comm]
    ring
  have hsplit : rvsOp μ c F u = rvsOp μ c F (rvsProj μ c u) + rvsOp μ c F (u - rvsProj μ c u) := by
    rw [← map_add, add_sub_cancel]
  have hzero : inner ℝ (rvsFinB μ c i : EuclideanSpace ℝ X) (rvsOp μ c F (u - rvsProj μ c u)) = 0 := by
    rw [← rvsOp_symm μ c F hsym, real_inner_comm]
    exact inner_perp μ c u (rvsOp_mem μ c hc F hF hsym hcent _)
  rw [hstep1, hsplit, inner_add_right, hzero, add_zero]

lemma parseval_W (μ : Measure Ω) (c : Ω → X) (y : EuclideanSpace ℝ X) (hy : y ∈ rvsW μ c) :
    ∑ i, (inner ℝ (rvsFinB μ c i : EuclideanSpace ℝ X) y) ^ 2 = ‖y‖ ^ 2 := by
  have h := (rvsFinB μ c).sum_inner_mul_inner ⟨y, hy⟩ ⟨y, hy⟩
  simp only [Submodule.coe_inner, real_inner_self_eq_norm_sq] at h
  rw [← h]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [real_inner_comm, sq]

lemma rvsHL_norm_le (μ : Measure Ω) [IsProbabilityMeasure μ] (c : Ω → X)
    (hc : ∀ x, MeasurableSet (c ⁻¹' {x})) (F : Ω × Ω → ℝ)
    (hsym : ∀ x y, rvsFinM μ c F x y = rvsFinM μ c F y x)
    (hF : Integrable F (μ.prod μ)) (hF2 : Integrable (fun q => F q ^ 2) (μ.prod μ))
    (hcent : ∀ z, ∫ w, F (z, w) ∂μ = 0)
    {R : ℝ} (hR0 : 0 ≤ R) (hR : ∀ z, ∫ w, F (z, w) ^ 2 ∂μ ≤ R ^ 2) (z : Ω) :
    ‖rvsHL μ c F (rvsEV μ c z)‖ ≤ R := by
  have hy := rvsOp_mem μ c hc F hF hsym hcent (rvsCvK μ c z)
  have hv : ‖rvsHL μ c F (rvsEV μ c z)‖ ^ 2 =
      ∑ i, (inner ℝ (rvsFinB μ c i : EuclideanSpace ℝ X) (rvsOp μ c F (rvsCvK μ c z))) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [rvsHL_coord μ c hc F hsym hF hcent z i, Real.norm_eq_abs, sq_abs]
  have hy2 : ‖rvsOp μ c F (rvsCvK μ c z)‖ ^ 2 ≤ R ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    simp only [Real.norm_eq_abs, sq_abs]
    have hrow := rvsRow_le μ c hc hF hF2 hR z
    calc ∑ y, (rvsOp μ c F (rvsCvK μ c z) y) ^ 2
        = ∑ y, (∑ x, rvsCv μ c x z * rvsFinM μ c F x y) ^ 2 :=
          Finset.sum_congr rfl fun y _ => by rw [rvsOp_cv_coord μ c F hsym z y]
      _ ≤ R ^ 2 := hrow
  have hsq : ‖rvsHL μ c F (rvsEV μ c z)‖ ^ 2 ≤ R ^ 2 := by
    rw [hv, parseval_W μ c _ hy]
    exact hy2
  nlinarith [norm_nonneg (rvsHL μ c F (rvsEV μ c z))]

end RieszChaos.ProofsB
