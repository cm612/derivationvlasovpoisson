module
public import Mathlib.Analysis.Calculus.ContDiff.Bounds

@[expose] public section
namespace ChaosF.S6
open Set

/-- Chain-rule bounds in ordinary derivatives for maps defined on
open domains. No globally bounded extensions are needed. -/
theorem frozen_norm_comp_on_open
    {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {S : Set X} {U : Set Y} (hS : IsOpen S) (hU : IsOpen U)
    (f : X → Y) (g : Y → Z) (N : WithTop ENat)
    (hf : ContDiffOn ℝ N f S) (hg : ContDiffOn ℝ N g U)
    (hfU : Set.MapsTo f S U) (x : X) (hx : x ∈ S)
    (n : ℕ) (hn : (n : WithTop ENat) ≤ N) (C D : ℝ)
    (hC : ∀ j ≤ n, ‖iteratedFDeriv ℝ j g (f x)‖ ≤ C)
    (hD : ∀ j, 1 ≤ j → j ≤ n → ‖iteratedFDeriv ℝ j f x‖ ≤ D^j) :
    ‖iteratedFDeriv ℝ n (g ∘ f) x‖ ≤ (n.factorial : ℝ)*C*D^n := by
  have hh := norm_iteratedFDerivWithin_comp_le hg hf hn hU.uniqueDiffOn hS.uniqueDiffOn
    hfU hx
    (fun j hj => by rw [iteratedFDerivWithin_of_isOpen j hU (hfU hx)]; exact hC j hj)
    (fun j hj hjn => by rw [iteratedFDerivWithin_of_isOpen j hS hx]; exact hD j hj hjn)
  rwa [iteratedFDerivWithin_of_isOpen n hS hx] at hh

end ChaosF.S6
