module

public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Tactic

@[expose] public section
namespace ChaosF.S7
open Set
open scoped ContDiff

/-- A positive-order composition bound uses no estimate on the
value of the outer map. Subtracting its value at the evaluation point
retains the derivative scale, even for plateau cutoffs. -/
theorem signed_incr_positive_chain
    {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (f : Y → Z) (g : X → Y) (x : X) (B L : ℝ) (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (hB : 0≤B) (hL : 1≤L)
    (hF : ∀ j : ℕ, 1≤j → j≤2 → ‖iteratedFDeriv ℝ j f (g x)‖≤B)
    (hG : ∀ j : ℕ, 1≤j → j≤2 → ‖iteratedFDeriv ℝ j g x‖≤L^j) :
    ∀ j : ℕ, 1≤j → j≤2 → ‖iteratedFDeriv ℝ j (f ∘ g) x‖≤2*B*L^2 := by
  let F := fun y => f y-f (g x)
  have hFc : ContDiff ℝ 2 F := hf.sub contDiff_const
  have hD (j : ℕ) (hj : 1≤j) (hj' : j≤2) :
      iteratedFDeriv ℝ j F = iteratedFDeriv ℝ j f := by
    exact iteratedFDeriv_sub_const hj (f (g x))
  have hFcD (j : ℕ) (hj : j≤2) : ‖iteratedFDeriv ℝ j F (g x)‖≤B := by
    by_cases hj₀ : j=0
    · subst j
      rw [norm_iteratedFDeriv_zero]
      simpa [F] using hB
    rw [hD j (by omega) hj]
    exact hF j (by omega) hj
  intro j hj hj'
  have hcast : (j : ℕ∞ω)≤2 := by exact_mod_cast hj'
  have hh := norm_iteratedFDeriv_comp_le hFc hg hcast x
    (fun k hk => hFcD k (hk.trans hj')) (fun k hk hk' => hG k hk (hk'.trans hj'))
  have hEq : iteratedFDeriv ℝ j (F ∘ g) = iteratedFDeriv ℝ j (f ∘ g) := by
    change iteratedFDeriv ℝ j (fun z => (f ∘ g) z-f (g x)) = _
    exact iteratedFDeriv_sub_const hj (f (g x))
  rw [hEq] at hh
  refine hh.trans ?_
  interval_cases j
  · norm_num
    have hL₂ : L≤L^2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left hL₂ hB, mul_nonneg hB (sq_nonneg L)]
  · norm_num

end ChaosF.S7
