module

public import RieszChaos.ProofsB.SoftReverse.RvsDefs
public import RieszChaos.ProofsB.SoftReverse.RvsTruncScale

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false

@[expose] public section

open MeasureTheory ProbabilityTheory Real Complex Set Filter Topology
open scoped NNReal RealInnerProductSpace

namespace RieszChaos.ProofsB

/-- Gaussian coupling `U = √p w + √(1-p) w'`. -/
noncomputable def rvsU {m : ℕ} (p : ℝ) (w w' : RvsV m) : RvsV m :=
  √p • w + √(1 - p) • w'

/-- Truncated weight `V_A(y) = g_A(−rvsM h − rvsQuad h y)`. -/
noncomputable def rvsVh {m : ℕ} (h : RvsV m →L[ℝ] RvsV m) (A : ℝ) (y : RvsV m) : ℝ :=
  rvsTruncGA A (-rvsM h - rvsQuad h y)

lemma rvsU_continuous {m : ℕ} (p : ℝ) :
    Continuous (fun q : RvsV m × RvsV m => rvsU p q.1 q.2) := by
  unfold rvsU; fun_prop

lemma rvsQuad_continuous {m : ℕ} (h : RvsV m →L[ℝ] RvsV m) :
    Continuous (fun y : RvsV m => rvsQuad h y) := by
  unfold rvsQuad; fun_prop

lemma rvsVh_continuous {m : ℕ} (h : RvsV m →L[ℝ] RvsV m) {A : ℝ} (hA : 1 ≤ A) :
    Continuous (rvsVh h A) :=
  (rvsTruncGA_contDiff A).continuous.comp (continuous_const.sub (rvsQuad_continuous h))

lemma rvsVh_bound {m : ℕ} (h : RvsV m →L[ℝ] RvsV m) {A : ℝ} (hA : 1 ≤ A) (y : RvsV m) :
    |rvsVh h A y| ≤ 2 * A := by
  unfold rvsVh
  rw [abs_of_nonneg (rvsTruncGA_nonneg hA _)]
  exact rvsTruncGA_le_two hA _

lemma rvsVh_nonneg {m : ℕ} (h : RvsV m →L[ℝ] RvsV m) {A : ℝ} (hA : 1 ≤ A) (y : RvsV m) :
    0 ≤ rvsVh h A y :=
  rvsTruncGA_nonneg hA _

/-- Pointwise remainder: `0 ≤ exp x − g_A x ≤ A⁻¹ (exp x)²`. -/
lemma rvs_remainder_sq {A : ℝ} (hA : 1 ≤ A) (x : ℝ) :
    0 ≤ Real.exp x - rvsTruncGA A x ∧ Real.exp x - rvsTruncGA A x ≤ A⁻¹ * Real.exp x ^ 2 := by
  have h2 : Real.exp x ^ 2 = Real.exp (2 * x) := by
    rw [← Real.exp_natCast_mul]; ring_nf
  rw [h2]
  exact rvsTruncGA_remainder hA x

/-- Bounded continuous functions are integrable on a finite measure. -/
lemma rvs_integrable_of_cont_bdd {α : Type*} [TopologicalSpace α] [MeasurableSpace α]
    [OpensMeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ] {f : α → ℝ}
    (hf : Continuous f) (C : ℝ) (hC : ∀ x, |f x| ≤ C) : Integrable f μ :=
  Integrable.of_bound hf.aestronglyMeasurable C (ae_of_all _ fun x => by
    rw [Real.norm_eq_abs]; exact hC x)

end RieszChaos.ProofsB
