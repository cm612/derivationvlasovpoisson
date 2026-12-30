module

public import RieszChaos.ProofsB.Lead.SplS4

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped Topology ENNReal NNReal InnerProduct InnerProductSpace

namespace RieszChaos.ProofsB

open RieszChaos RieszChaos.Proofs

/-- Difference of two regularised linearised kernels (physical frame). -/
noncomputable def splDiff (χ : ℝ → ℝ) (f : ℝ → Phase → ℝ) (d δ t : ℝ) (w p : Phase) : ℝ :=
  regularisedLinearisedKernel 2 χ d f t w p - regularisedLinearisedKernel 2 χ δ f t w p

/-- Representation of a difference of two bounded integral operators. -/
theorem spl_rep_sub {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {K1 K2 : X → X → ℝ} {T1 T2 : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ}
    (m1 : Measurable (Function.uncurry K1)) (m2 : Measurable (Function.uncurry K2))
    {C1 C2 : ℝ} (b1 : ∀ x y, |K1 x y| ≤ C1) (b2 : ∀ x y, |K2 x y| ≤ C2)
    (r1 : RepresentsIntegralOperator K1 T1) (r2 : RepresentsIntegralOperator K2 T2) :
    RepresentsIntegralOperator (fun x y => K1 x y - K2 x y) (T1 - T2) := by
  intro φ
  have hφ : Integrable (φ : X → ℝ) μ := (Lp.memLp φ).integrable one_le_two
  have i1 : ∀ x, Integrable (fun y => K1 x y * (φ : X → ℝ) y) μ := fun x =>
    hφ.bdd_mul (c := C1) (f := fun y => K1 x y)
      ((m1.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable)
      (Eventually.of_forall fun y => by rw [Real.norm_eq_abs]; exact b1 x y)
  have i2 : ∀ x, Integrable (fun y => K2 x y * (φ : X → ℝ) y) μ := fun x =>
    hφ.bdd_mul (c := C2) (f := fun y => K2 x y)
      ((m2.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable)
      (Eventually.of_forall fun y => by rw [Real.norm_eq_abs]; exact b2 x y)
  filter_upwards [r1 φ, r2 φ, Lp.coeFn_sub (T1 φ) (T2 φ)] with x h1 h2 h3
  rw [show (T1 - T2) φ = T1 φ - T2 φ from rfl, h3, Pi.sub_apply, h1, h2, ← integral_sub (i1 x) (i2 x)]
  congr 1
  funext y
  simp only [sub_mul]

end RieszChaos.ProofsB
