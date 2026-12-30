module

public import RieszChaos.ProofsB.SoftReverse.RvsFinJ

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

/-- The `m`-dimensional feature map `e(z)_i = ⟪b_i, cv(z)⟫`. -/
noncomputable def rvsEV (μ : Measure Ω) (c : Ω → X) (z : Ω) :
    EuclideanSpace ℝ (Fin (Module.finrank ℝ (rvsW μ c))) :=
  WithLp.toLp 2 (fun i => inner ℝ (rvsFinB μ c i : EuclideanSpace ℝ X) (rvsCvK μ c z))

/-- Coefficient matrix `h_ij = ⟪b_i, Op b_j⟫` of the kernel `F`. -/
noncomputable def rvsHmat (μ : Measure Ω) (c : Ω → X) (F : Ω × Ω → ℝ)
    (i j : Fin (Module.finrank ℝ (rvsW μ c))) : ℝ :=
  inner ℝ (rvsFinB μ c i : EuclideanSpace ℝ X) (rvsOp μ c F (rvsFinB μ c j : EuclideanSpace ℝ X))

/-- The coefficient map `h` on the feature space. -/
noncomputable def rvsHL (μ : Measure Ω) (c : Ω → X) (F : Ω × Ω → ℝ) :
    EuclideanSpace ℝ (Fin (Module.finrank ℝ (rvsW μ c))) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin (Module.finrank ℝ (rvsW μ c))) where
  toFun v := WithLp.toLp 2 (fun i => ∑ j, rvsHmat μ c F i j * v j)
  map_add' v w := by
    ext i
    simp [mul_add, Finset.sum_add_distrib]
  map_smul' a v := by
    ext i
    simp [Finset.mul_sum, mul_left_comm]

lemma inner_sum_smul_sum {ι : Type*} [Fintype ι] (f g : ι → EuclideanSpace ℝ X)
    (α β : ι → ℝ) :
    inner ℝ (∑ i, α i • f i) (∑ j, β j • g j) = ∑ i, ∑ j, α i * β j * inner ℝ (f i) (g j) := by
  simp only [sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

lemma rvsPr_rep (μ : Measure Ω) [IsProbabilityMeasure μ] (c : Ω → X)
    (hc : ∀ x, MeasurableSet (c ⁻¹' {x})) (F : Ω × Ω → ℝ)
    (hsym : ∀ x y, rvsFinM μ c F x y = rvsFinM μ c F y x)
    (hF : Integrable F (μ.prod μ)) (hcent : ∀ z, ∫ w, F (z, w) ∂μ = 0) (z w : Ω) :
    rvsPr μ c F z w = ∑ i, ∑ j, inner ℝ (rvsFinB μ c i : EuclideanSpace ℝ X) (rvsCvK μ c z) *
      rvsHmat μ c F i j * inner ℝ (rvsFinB μ c j : EuclideanSpace ℝ X) (rvsCvK μ c w) := by
  rw [rvsPr_eq_inner, inner_eq_proj μ c hc F hsym hF hcent]
  unfold rvsProj
  rw [map_sum]
  simp only [map_smul]
  rw [inner_sum_smul_sum (fun i => (rvsFinB μ c i : EuclideanSpace ℝ X))
    (fun j => rvsOp μ c F (rvsFinB μ c j : EuclideanSpace ℝ X))]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [rvsHmat]
  ring

lemma rvsPr_eq_EV (μ : Measure Ω) [IsProbabilityMeasure μ] (c : Ω → X)
    (hc : ∀ x, MeasurableSet (c ⁻¹' {x})) (F : Ω × Ω → ℝ)
    (hsym : ∀ x y, rvsFinM μ c F x y = rvsFinM μ c F y x)
    (hF : Integrable F (μ.prod μ)) (hcent : ∀ z, ∫ w, F (z, w) ∂μ = 0) (z w : Ω) :
    rvsPr μ c F z w = inner ℝ (rvsEV μ c z) (rvsHL μ c F (rvsEV μ c w)) := by
  rw [rvsPr_rep μ c hc F hsym hF hcent z w]
  conv_rhs => rw [PiLp.inner_apply]
  simp only [rvsEV, rvsHL, LinearMap.coe_mk, AddHom.coe_mk, RCLike.inner_apply,
    conj_trivial, WithLp.ofLp_toLp, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => by ring

lemma rvsHmat_symm (μ : Measure Ω) [IsProbabilityMeasure μ] (c : Ω → X) (F : Ω × Ω → ℝ)
    (hsym : ∀ x y, rvsFinM μ c F x y = rvsFinM μ c F y x) (i j : Fin (Module.finrank ℝ (rvsW μ c))) :
    rvsHmat μ c F i j = rvsHmat μ c F j i := by
  unfold rvsHmat
  rw [← rvsOp_symm μ c F hsym, real_inner_comm]

lemma rvsHL_symm (μ : Measure Ω) [IsProbabilityMeasure μ] (c : Ω → X) (F : Ω × Ω → ℝ)
    (hsym : ∀ x y, rvsFinM μ c F x y = rvsFinM μ c F y x) :
    (rvsHL μ c F).IsSymmetric := by
  intro v u
  simp only [rvsHL, LinearMap.coe_mk, AddHom.coe_mk, PiLp.inner_apply, RCLike.inner_apply,
    conj_trivial, WithLp.ofLp_toLp, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [rvsHmat_symm μ c F hsym]
  ring

/-- The feature map factors through the cell label `c z`, so its range is finite. -/
lemma rvsEV_bdd (μ : Measure Ω) [IsProbabilityMeasure μ] (c : Ω → X) :
    ∃ C : ℝ, ∀ z, ‖rvsEV μ c z‖ ≤ C := by
  classical
  let G : X → EuclideanSpace ℝ (Fin (Module.finrank ℝ (rvsW μ c))) := fun y =>
    WithLp.toLp 2 (fun i => ∑ x, (rvsFinB μ c i : EuclideanSpace ℝ X) x *
      (if y = x then (rvsSq μ c x)⁻¹ else 0))
  have hrange : Set.range (rvsEV μ c) ⊆ Set.range (fun z => G (c z)) := by
    rintro _ ⟨z, rfl⟩
    exact ⟨z, by
      unfold rvsEV
      ext i
      simp [G, rvsCvK, rvsCv, PiLp.inner_apply, mul_comm]⟩
  have hfin : (Set.range (fun z => G (c z))).Finite := by
    have : Set.range (fun z => G (c z)) ⊆ Set.range G := by
      rintro _ ⟨z, rfl⟩
      exact ⟨c z, rfl⟩
    exact (Set.finite_range G).subset this
  obtain ⟨C, hC⟩ := (hfin.isBounded.subset hrange |> fun h => isBounded_iff_forall_norm_le.1 h)
  exact ⟨C, fun z => hC _ ⟨z, rfl⟩⟩

end RieszChaos.ProofsB
