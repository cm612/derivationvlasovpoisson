module
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.Order.BigOperators.Group.List

@[expose] public section
namespace RepulsiveChaos.BlockTestSplit

/-- Summing a uniform affine bound over the actual list of step lengths. -/
theorem lw_sum_affine (xs : List ℝ) (F : ℝ → ℝ) (A B : ℝ)
    (h : ∀ x ∈ xs, F x ≤ A*x+B) :
    (xs.map F).sum ≤ A*xs.sum+(xs.length:ℝ)*B := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hx := h x (by simp)
    have hi := ih (fun y hy => h y (by simp [hy]))
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one]
    calc
      F x+(xs.map F).sum ≤ (A*x+B)+(A*xs.sum+(xs.length:ℝ)*B) := add_le_add hx hi
      _ = _ := by ring

/-- The actual number of steps is controlled by the nominal block length,
without depending on the absolute start time. -/
theorem lw_count_nominal (xs : List ℝ) (c D H : ℝ)
    (hc : 0 < c) (hD : 0 < D) (hDH : D ≤ H)
    (hSum : xs.sum ≤ H) (hlen : (xs.length:ℝ) ≤ xs.sum/(c*D)+1) :
    (xs.length:ℝ) ≤ (1/c+1)*(H/D) := by
  have h1 : 1 ≤ H/D := by rw [le_div_iff₀ hD,one_mul]; exact hDH
  calc
    _ ≤ xs.sum/(c*D)+1 := hlen
    _ ≤ H/(c*D)+1 := add_le_add (div_le_div_of_nonneg_right hSum (mul_nonneg hc.le hD.le)) le_rfl
    _ = (1/c)*(H/D)+1 := by ring
    _ ≤ (1/c)*(H/D)+H/D := add_le_add le_rfl h1
    _ = _ := by ring

/-- The mixed contribution, total far duration, and uniform per-step bound
can be added before the final logarithmic absorption. -/
theorem lw_three_charge (A B C U Y F Q : ℝ)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hU : 1 ≤ U) (hY : 0 ≤ Y) (hF : 0 ≤ F) (hQ : 0 ≤ Q) :
    A*Y+B*F+C*U*Q ≤ (A+B+C)*U*(Y+F+Q) := by
  have h1 : A*Y ≤ A*U*Y := by
    calc _ ≤ (A*Y)*U := le_mul_of_one_le_right (mul_nonneg hA hY) hU
         _ = _ := by ring
  have h2 : B*F ≤ B*U*F := by
    calc _ ≤ (B*F)*U := le_mul_of_one_le_right (mul_nonneg hB hF) hU
         _ = _ := by ring
  have hU0 : 0 ≤ U := by linarith
  have hAY : A*U*Y ≤ (A+B+C)*U*Y :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hU0) hY
  have hBF : B*U*F ≤ (A+B+C)*U*F :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hU0) hF
  have hCQ : C*U*Q ≤ (A+B+C)*U*Q :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hU0) hQ
  calc
    _ ≤ A*U*Y+B*U*F+C*U*Q := add_le_add (add_le_add h1 h2) le_rfl
    _ ≤ (A+B+C)*U*Y+(A+B+C)*U*F+(A+B+C)*U*Q := add_le_add (add_le_add hAY hBF) hCQ
    _ = _ := by ring

end RepulsiveChaos.BlockTestSplit
