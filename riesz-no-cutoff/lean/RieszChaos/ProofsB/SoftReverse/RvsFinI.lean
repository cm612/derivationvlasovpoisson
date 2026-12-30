module

public import RieszChaos.ProofsB.SoftReverse.RvsFinH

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

/-- The square-root weight vector `(√μ(cell x))_x`. -/
noncomputable def rvsSvec (μ : Measure Ω) (c : Ω → X) : EuclideanSpace ℝ X :=
  WithLp.toLp 2 (fun x => rvsSq μ c x)

/-- The normalised cell-indicator vector at `z`. -/
noncomputable def rvsCvK (μ : Measure Ω) (c : Ω → X) (z : Ω) : EuclideanSpace ℝ X :=
  WithLp.toLp 2 (fun x => rvsCv μ c x z)

/-- Centred vectors supported on non-null cells. -/
def rvsW (μ : Measure Ω) (c : Ω → X) : Submodule ℝ (EuclideanSpace ℝ X) where
  carrier := {v | (∀ x, μ.real (c ⁻¹' {x}) = 0 → v x = 0) ∧ inner ℝ (rvsSvec μ c) v = 0}
  add_mem' := by
    rintro a b ⟨ha1, ha2⟩ ⟨hb1, hb2⟩
    refine ⟨fun x hx => ?_, ?_⟩
    · simp [ha1 x hx, hb1 x hx]
    · simp [inner_add_right, ha2, hb2]
  zero_mem' := ⟨fun x _ => by simp, by simp⟩
  smul_mem' := by
    rintro r a ⟨ha1, ha2⟩
    refine ⟨fun x hx => ?_, ?_⟩
    · simp [ha1 x hx]
    · simp [inner_smul_right, ha2]

/-- An orthonormal basis of `rvsW`. -/
noncomputable def rvsFinB (μ : Measure Ω) (c : Ω → X) :
    OrthonormalBasis (Fin (Module.finrank ℝ (rvsW μ c))) ℝ (rvsW μ c) :=
  stdOrthonormalBasis ℝ (rvsW μ c)

lemma rvsB_orth (μ : Measure Ω) (c : Ω → X) (i j : Fin (Module.finrank ℝ (rvsW μ c))) :
    inner ℝ ((rvsFinB μ c i : EuclideanSpace ℝ X)) (rvsFinB μ c j) = if i = j then 1 else 0 := by
  have h := (orthonormal_iff_ite.1 (rvsFinB μ c).orthonormal) i j
  simpa using h

lemma inner_cvK (μ : Measure Ω) (c : Ω → X) (A : EuclideanSpace ℝ X) (z : Ω) :
    inner ℝ A (rvsCvK μ c z) = ∑ x, A x * rvsCv μ c x z := by
  simp [rvsCvK, PiLp.inner_apply, mul_comm]

lemma rvsCv_eq_ind (μ : Measure Ω) (c : Ω → X) (hc : ∀ x, MeasurableSet (c ⁻¹' {x})) (x : X) :
    rvsCv μ c x = (c ⁻¹' {x}).indicator (fun _ => (rvsSq μ c x)⁻¹) := by
  funext z
  by_cases hz : z ∈ c ⁻¹' {x}
  · have h : c z = x := hz
    simp [rvsCv, Set.indicator_of_mem hz, h]
  · have h : c z ≠ x := hz
    simp [rvsCv, Set.indicator_of_notMem hz, h]

lemma rvsSq_cancel (p : ℝ) (hp : 0 ≤ p) : p * (Real.sqrt p)⁻¹ = Real.sqrt p := by
  rcases eq_or_lt_of_le hp with h | h
  · subst h; simp
  · have hs : 0 < Real.sqrt p := Real.sqrt_pos.2 h
    have hsq := Real.mul_self_sqrt hp
    field_simp
    linarith

lemma integrable_cv (μ : Measure Ω) [IsProbabilityMeasure μ] (c : Ω → X)
    (hc : ∀ x, MeasurableSet (c ⁻¹' {x})) (x : X) :
    Integrable (fun z => rvsCv μ c x z) μ := by
  rw [rvsCv_eq_ind μ c hc x]
  exact (integrable_const _).indicator (hc x)

lemma integral_cv (μ : Measure Ω) [IsProbabilityMeasure μ] (c : Ω → X)
    (hc : ∀ x, MeasurableSet (c ⁻¹' {x})) (x : X) :
    ∫ z, rvsCv μ c x z ∂μ = rvsSq μ c x := by
  rw [rvsCv_eq_ind μ c hc x, integral_indicator_const _ (hc x), smul_eq_mul]
  unfold rvsSq
  exact rvsSq_cancel _ measureReal_nonneg

lemma rvsCv_mul (μ : Measure Ω) (c : Ω → X) (x y : X) (z : Ω) :
    rvsCv μ c x z * rvsCv μ c y z =
      if x = y then (c ⁻¹' {x}).indicator (fun _ => (μ.real (c ⁻¹' {x}))⁻¹) z else 0 := by
  by_cases hxy : x = y
  · subst hxy
    by_cases hz : c z = x
    · have hm : z ∈ c ⁻¹' {x} := hz
      simp only [if_true, rvsCv, if_pos hz, Set.indicator_of_mem hm]
      rw [← pow_two, rvsSq_sq]
    · have hm : z ∉ c ⁻¹' {x} := hz
      simp [rvsCv, hz, Set.indicator_of_notMem hm]
  · by_cases h1 : c z = x
    · have h2 : c z ≠ y := fun h2 => hxy (h1.symm.trans h2)
      simp [rvsCv, h1, h2, hxy]
    · simp [rvsCv, h1, hxy]

lemma integral_cv_cv (μ : Measure Ω) [IsProbabilityMeasure μ] (c : Ω → X)
    (hc : ∀ x, MeasurableSet (c ⁻¹' {x})) (x y : X) :
    ∫ z, rvsCv μ c x z * rvsCv μ c y z ∂μ =
      if x = y then μ.real (c ⁻¹' {x}) * (μ.real (c ⁻¹' {x}))⁻¹ else 0 := by
  by_cases h : x = y
  · subst h
    simp only [rvsCv_mul, if_true]
    rw [integral_indicator_const _ (hc x), smul_eq_mul]
  · simp only [rvsCv_mul, if_neg h]
    simp

lemma integral_inner_cv (μ : Measure Ω) [IsProbabilityMeasure μ] (c : Ω → X)
    (hc : ∀ x, MeasurableSet (c ⁻¹' {x})) (A : EuclideanSpace ℝ X) :
    ∫ z, inner ℝ A (rvsCvK μ c z) ∂μ = ∑ x, A x * rvsSq μ c x := by
  simp_rw [inner_cvK]
  rw [integral_finsetSum _ fun x _ => (integrable_cv μ c hc x).const_mul _]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [integral_const_mul, integral_cv μ c hc x]

lemma integral_inner_cv_mul (μ : Measure Ω) [IsProbabilityMeasure μ] (c : Ω → X)
    (hc : ∀ x, MeasurableSet (c ⁻¹' {x})) (A B : EuclideanSpace ℝ X) :
    ∫ z, inner ℝ A (rvsCvK μ c z) * inner ℝ B (rvsCvK μ c z) ∂μ =
      ∑ x, ∑ y, A x * B y * (if x = y then μ.real (c ⁻¹' {x}) * (μ.real (c ⁻¹' {x}))⁻¹ else 0) := by
  have hprod : ∀ x y, Integrable (fun z => rvsCv μ c x z * rvsCv μ c y z) μ := by
    intro x y
    simp_rw [rvsCv_mul]
    split_ifs with h
    · exact (integrable_const _).indicator (hc x)
    · exact integrable_zero _ _ _
  have key : ∀ z, inner ℝ A (rvsCvK μ c z) * inner ℝ B (rvsCvK μ c z) =
      ∑ x, ∑ y, (A x * B y) * (rvsCv μ c x z * rvsCv μ c y z) := by
    intro z
    rw [inner_cvK, inner_cvK, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
  simp_rw [key]
  rw [integral_finsetSum _ fun x _ => integrable_finsetSum _ fun y _ => (hprod x y).const_mul _]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [integral_finsetSum _ fun y _ => (hprod x y).const_mul _]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [integral_const_mul, integral_cv_cv μ c hc x y]

lemma rvsM_null_row (μ : Measure Ω) (c : Ω → X) (F : Ω × Ω → ℝ) (x y : X)
    (hx : μ.real (c ⁻¹' {x}) = 0) : rvsFinM μ c F x y = 0 := by
  unfold rvsFinM
  have : rvsSq μ c x = 0 := by unfold rvsSq; rw [hx, Real.sqrt_zero]
  rw [this]; simp

/-- The coefficient operator on `EuclideanSpace ℝ X`. -/
noncomputable def rvsOp (μ : Measure Ω) (c : Ω → X) (F : Ω × Ω → ℝ) :
    EuclideanSpace ℝ X →ₗ[ℝ] EuclideanSpace ℝ X where
  toFun v := WithLp.toLp 2 (fun x => ∑ y, rvsFinM μ c F x y * v y)
  map_add' v w := by
    ext x
    simp [mul_add, Finset.sum_add_distrib]
  map_smul' a v := by
    ext x
    simp [Finset.mul_sum, mul_left_comm]

lemma rvsOp_apply (μ : Measure Ω) (c : Ω → X) (F : Ω × Ω → ℝ) (v : EuclideanSpace ℝ X) (x : X) :
    rvsOp μ c F v x = ∑ y, rvsFinM μ c F x y * v y := rfl

lemma rvsOp_symm (μ : Measure Ω) (c : Ω → X) (F : Ω × Ω → ℝ)
    (hsym : ∀ x y, rvsFinM μ c F x y = rvsFinM μ c F y x) (u v : EuclideanSpace ℝ X) :
    inner ℝ (rvsOp μ c F u) v = inner ℝ u (rvsOp μ c F v) := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, rvsOp_apply, Finset.sum_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  simp only [hsym]
  ring

lemma rvsOp_mem (μ : Measure Ω) [IsProbabilityMeasure μ] (c : Ω → X)
    (hc : ∀ x, MeasurableSet (c ⁻¹' {x})) (F : Ω × Ω → ℝ) (hF : Integrable F (μ.prod μ))
    (hsym : ∀ x y, rvsFinM μ c F x y = rvsFinM μ c F y x)
    (hcent : ∀ z, ∫ w, F (z, w) ∂μ = 0) (v : EuclideanSpace ℝ X) :
    rvsOp μ c F v ∈ rvsW μ c := by
  refine ⟨fun x hx => ?_, ?_⟩
  · rw [rvsOp_apply]
    exact Finset.sum_eq_zero fun y _ => by rw [rvsM_null_row μ c F x y hx, zero_mul]
  · have hs : rvsOp μ c F (rvsSvec μ c) = 0 := by
      ext x
      rw [rvsOp_apply]
      simpa [rvsSvec] using rvsM_centre μ c hc hF hcent x
    rw [← rvsOp_symm μ c F hsym, hs, inner_zero_left]

end RieszChaos.ProofsB
