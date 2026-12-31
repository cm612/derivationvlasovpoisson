module

public import RieszChaos.ProofsB.ZeroSub.Zsp11Marg
public import RieszChaos.Setting.Measures

/-!
# zsp_11: integrability on the product of two copies of a probability

A nonnegative measurable `g(z,z')` whose row integrals are bounded by an integrable `A(z)` is
integrable for `μ ⊗ μ`.
-/

@[expose] public section

open MeasureTheory Filter

namespace RieszChaos.ProofsB

theorem zsp11_prod_integrable {μ : Measure RieszChaos.Phase} [IsProbabilityMeasure μ]
    {g : RieszChaos.Phase → RieszChaos.Phase → ℝ} {A : RieszChaos.Phase → ℝ}
    (hg : Measurable (fun p : RieszChaos.Phase × RieszChaos.Phase => g p.1 p.2))
    (hg0 : ∀ z z', 0 ≤ g z z')
    (hrow : ∀ z, Integrable (fun z' => g z z') μ)
    (hA : ∀ z, ∫ z', g z z' ∂μ ≤ A z) (hAI : Integrable A μ) :
    Integrable (fun p : RieszChaos.Phase × RieszChaos.Phase => g p.1 p.2) (μ.prod μ) := by
  have hn : Measurable (fun p : RieszChaos.Phase × RieszChaos.Phase => ‖g p.1 p.2‖) :=
    hg.norm
  refine (integrable_prod_iff hg.aestronglyMeasurable).2 ⟨Filter.Eventually.of_forall hrow, ?_⟩
  have hm : StronglyMeasurable (fun x : RieszChaos.Phase => ∫ y, ‖g x y‖ ∂μ) :=
    hn.stronglyMeasurable.integral_prod_right'
  refine Integrable.mono' hAI hm.aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_)
  have hnn : ∀ y, ‖g x y‖ = g x y := fun y => Real.norm_of_nonneg (hg0 x y)
  have hpos : 0 ≤ ∫ y, ‖g x y‖ ∂μ := integral_nonneg fun y => norm_nonneg _
  rw [Real.norm_eq_abs, abs_of_nonneg hpos]
  simp only [hnn]
  exact hA x

end RieszChaos.ProofsB
