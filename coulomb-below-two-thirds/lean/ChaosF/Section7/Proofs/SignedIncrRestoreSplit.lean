module

public import ChaosF.Section7.SignedDefs

@[expose] public section
namespace ChaosF.S7
open scoped RealInnerProductSpace

/-- Separate restoration of the weight, score, translation, and base
points, keeping the *unchanged* translation in the last term. -/
theorem signed_incr_restore_split (D : Pos → Pos) (x y q r u v : Pos)
    (a b : ℝ) (hb : b ∈ Set.Icc (0:ℝ) 1) :
    |a*inner ℝ (D (x+q)-D x) u-b*inner ℝ (D (y+r)-D y) v| ≤
      |a-b| *‖D (x+q)-D x‖*‖u‖+
      ‖D (x+q)-D x‖*‖u-v‖+
      ‖D (x+q)-D (x+r)‖*‖v‖+
      ‖(D (x+r)-D x)-(D (y+r)-D y)‖*‖v‖ := by
  let X := D (x+q)-D x
  let Y := D (y+r)-D y
  let T := D (x+r)-D x
  have hnorm : ‖X-Y‖ ≤ ‖D (x+q)-D (x+r)‖+‖T-Y‖ := by
    have he : X-Y = (D (x+q)-D (x+r))+(T-Y) := by dsimp [X,Y,T]; abel
    rw [he]
    exact norm_add_le _ _
  change |a*inner ℝ X u-b*inner ℝ Y v| ≤ _
  have he : a*inner ℝ X u-b*inner ℝ Y v =
      (a-b)*inner ℝ X u+b*(inner ℝ X (u-v)+inner ℝ (X-Y) v) := by
    simp only [X,Y,inner_sub_right, inner_sub_left]
    ring
  rw [he]
  calc
    _ ≤ |(a-b)*inner ℝ X u|+|b*(inner ℝ X (u-v)+inner ℝ (X-Y) v)| := abs_add_le _ _
    _ ≤ |a-b| *(‖X‖*‖u‖)+(‖X‖*‖u-v‖+‖X-Y‖*‖v‖) := by
      rw [abs_mul,abs_mul,abs_of_nonneg hb.1]
      exact add_le_add
        (mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (abs_nonneg _))
        ((mul_le_of_le_one_left (abs_nonneg _) hb.2).trans
          ((abs_add_le _ _).trans
            (add_le_add (abs_real_inner_le_norm _ _) (abs_real_inner_le_norm _ _))))
    _ ≤ |a-b| *(‖X‖*‖u‖)+(‖X‖*‖u-v‖+(‖D (x+q)-D (x+r)‖+‖T-Y‖)*‖v‖) :=
      add_le_add le_rfl (add_le_add le_rfl (mul_le_mul_of_nonneg_right hnorm (norm_nonneg _)))
    _ = _ := by dsimp [X,Y,T]; ring

end ChaosF.S7
