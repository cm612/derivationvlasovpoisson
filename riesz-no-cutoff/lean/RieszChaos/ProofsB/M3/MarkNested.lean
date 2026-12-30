module

public import RieszChaos.ProofsB.M3.MarkVelocity

@[expose] public section

namespace RieszChaos.ProofsB

open scoped ContDiff

/-- Translate bounds on the first three multilinear jets to bounds on the
function, its derivative and the derivative of its derivative. -/
theorem mthree_velocity_nested_norms
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : Pos → E} (v : Pos) {b : ℕ → ℝ}
    (hb : ∀ k ≤ (2 : ℕ), ‖iteratedFDeriv ℝ k g v‖ ≤ b k) :
    ‖g v‖ ≤ b 0 ∧ ‖fderiv ℝ g v‖ ≤ b 1 ∧ ‖fderiv ℝ (fderiv ℝ g) v‖ ≤ b 2 := by
  refine ⟨?_, ?_, ?_⟩
  · simpa only [norm_iteratedFDeriv_zero] using hb 0 (by decide)
  · simpa only [norm_iteratedFDeriv_one] using hb 1 (by decide)
  · rw [← norm_iteratedFDeriv_one (fderiv ℝ g), norm_iteratedFDeriv_fderiv]
    exact hb 2 le_rfl

/-- A contractive linear map on the marked covector preserves all three
jet bounds, including when the derivative is written in nested form. -/
theorem mthree_marked_velocity_mapped_jets
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : (Pos →L[ℝ] ℝ) →L[ℝ] E) (hA : ‖A‖ ≤ 1) {q : Pos × Pos → ℝ}
    (hq : ContDiff ℝ 3 q) (sourceJ : Bool) (w : Pos) :
    let g := fun v => A (if sourceJ then fderiv ℝ (fun b => q (v,b)) w
                                   else fderiv ℝ (fun a => q (a,w)) v)
    ContDiff ℝ 2 g ∧ ∀ v,
      ‖g v‖ ≤ ‖iteratedFDeriv ℝ 1 q (v,w)‖ ∧
      ‖fderiv ℝ g v‖ ≤ ‖iteratedFDeriv ℝ 2 q (v,w)‖ ∧
      ‖fderiv ℝ (fderiv ℝ g) v‖ ≤ ‖iteratedFDeriv ℝ 3 q (v,w)‖ := by
  obtain ⟨hC, hb⟩ := mthree_marked_velocity_jets hq sourceJ w
  let h := fun v => if sourceJ then fderiv ℝ (fun b => q (v,b)) w
                                else fderiv ℝ (fun a => q (a,w)) v
  refine ⟨A.contDiff.comp hC, fun v => mthree_velocity_nested_norms (g := A ∘ h) v
    (b := fun k => ‖iteratedFDeriv ℝ (k+1) q (v,w)‖) (fun k hk => ?_)⟩
  refine (A.norm_iteratedFDeriv_comp_left hC.contDiffAt (n := k)
    (by exact_mod_cast hk)).trans ?_
  exact (mul_le_of_le_one_left (norm_nonneg _) hA).trans (hb k hk v)

end RieszChaos.ProofsB
