module
public import RepulsiveChaos.Step.Geometry
public import RepulsiveChaos.Blocks.Comparison.GridScalar

@[expose] public section
namespace RepulsiveChaos.BlockTestSplit
open MeasureTheory Set Classical
open scoped ENNReal
variable {N : ℕ}

lemma floorCell_diff_le_closed {d : ℝ} (hd : 0 < d) {x y : Pos} (hxy : ‖x - y‖ ≤ d) (k : Fin 3) :
    |floorCell d x k - floorCell d y k| ≤ 1 := by
  have hk : |x k - y k| ≤ d := by
    have h := PiLp.norm_apply_le (x - y) k
    rw [Real.norm_eq_abs] at h
    simp only [PiLp.sub_apply] at h
    linarith
  exact lw_floor_close (x k) (y k) d hd hk

lemma cubes_inter_of_closed_close {d : ℝ} (hd : 0 < d) {x y : Pos} (hxy : ‖x - y‖ ≤ d) :
    (closedCube d (floorCell d x) ∩ closedCube d (floorCell d y)).Nonempty := by
  refine ⟨WithLp.toLp 2 (fun k => d * ((max (floorCell d x k) (floorCell d y k) : ℤ) : ℝ)), ?_, ?_⟩
  · intro k
    have hk := floorCell_diff_le_closed hd hxy k
    rw [abs_le] at hk
    have h1 : floorCell d x k ≤ max (floorCell d x k) (floorCell d y k) := le_max_left _ _
    have h2 : max (floorCell d x k) (floorCell d y k) ≤ floorCell d x k + 1 := by
      rcases le_total (floorCell d x k) (floorCell d y k) with h | h
      · rw [max_eq_right h]; omega
      · rw [max_eq_left h]; omega
    have h1' : ((floorCell d x k : ℤ) : ℝ) ≤ ((max (floorCell d x k) (floorCell d y k) : ℤ) : ℝ) := by
      exact_mod_cast h1
    have h2' : ((max (floorCell d x k) (floorCell d y k) : ℤ) : ℝ) ≤ ((floorCell d x k : ℤ) : ℝ) + 1 := by
      exact_mod_cast h2
    have := mul_le_mul_of_nonneg_left h1' hd.le
    have := mul_le_mul_of_nonneg_left h2' hd.le
    constructor <;> nlinarith
  · intro k
    have hk := floorCell_diff_le_closed hd hxy k
    rw [abs_le] at hk
    have h1 : floorCell d y k ≤ max (floorCell d x k) (floorCell d y k) := le_max_right _ _
    have h2 : max (floorCell d x k) (floorCell d y k) ≤ floorCell d y k + 1 := by
      rcases le_total (floorCell d x k) (floorCell d y k) with h | h
      · rw [max_eq_right h]; omega
      · rw [max_eq_left h]; omega
    have h1' : ((floorCell d y k : ℤ) : ℝ) ≤ ((max (floorCell d x k) (floorCell d y k) : ℤ) : ℝ) := by
      exact_mod_cast h1
    have h2' : ((max (floorCell d x k) (floorCell d y k) : ℤ) : ℝ) ≤ ((floorCell d y k : ℤ) : ℝ) + 1 := by
      exact_mod_cast h2
    have := mul_le_mul_of_nonneg_left h1' hd.le
    have := mul_le_mul_of_nonneg_left h2' hd.le
    constructor <;> nlinarith

/-- (LW2-2) Near pairs are in the same component: if `t ∈ Icc a a₂`, `0 < d`, `‖(γ t i).1 - (γ t j).1‖ ≤ d` then `sameComponent γ a a₂ d i j`.
Route: coordinatewise `|x_k - y_k| ≤ ‖x-y‖ ≤ d`, so `floorCell d x` and `floorCell d y` differ by at most `1` in each coordinate, their closed cubes meet (`mem_closedCube_floorCell`), both are used (`touchesCube` at time `t`);
chain `inl i – inr c – inr c' – inl j` in `stepEdge`.  [~50 lines] -/
theorem near_same_component (γ : ℝ → Config N) (a a₂ d : ℝ) (hd : 0 < d) (t : ℝ) (ht : t ∈ Icc a a₂) (i j : Fin N)
    (h : ‖(γ t i).1 - (γ t j).1‖ ≤ d) : sameComponent γ a a₂ d i j := by
  let x := (γ t i).1
  let y := (γ t j).1
  let c := floorCell d x
  let c' := floorCell d y
  have hi : touchesCube γ a a₂ d i c := ⟨t,ht,mem_closedCube_floorCell hd x⟩
  have hj : touchesCube γ a a₂ d j c' := ⟨t,ht,mem_closedCube_floorCell hd y⟩
  have hh : stepEdge γ a a₂ d (Sum.inr c) (Sum.inr c') :=
    ⟨⟨i,hi⟩,⟨j,hj⟩,cubes_inter_of_closed_close hd h⟩
  exact ((Relation.ReflTransGen.single (show stepEdge γ a a₂ d (Sum.inl i) (Sum.inr c) from hi)).tail hh).tail hj

end RepulsiveChaos.BlockTestSplit
