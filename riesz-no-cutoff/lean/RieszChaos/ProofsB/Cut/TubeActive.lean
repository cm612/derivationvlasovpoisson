module

public import RieszChaos.ProofsB.Cut.TubeGeometry
public import RieszChaos.ProofsB.Cut.TubeGroup

@[expose] public section
namespace RieszChaos.ProofsB
open Filter Set MeasureTheory Function
open scoped ENNReal

variable {N m : ℕ} {ι κ : Type} [Fintype ι] [Fintype κ]

noncomputable def cut_tube_active (D : CutTrial) (n : ℕ) (s : ℝ)
    (T : CutForest (N := N) ι m) (U : ι → Option ℝ) (e : κ × Bool ↪ ι)
    (Z : Config N) : ℝ≥0∞ :=
  (∏ a, ENNReal.ofReal (switchS D.row N (Z (T.child (e (a,false)))) (Z (T.child (e (a,true)))))) *
    ∏ b, cut_forest_actual D n N s (T.child b) (T.parent (T.child b)) (U b) Z

theorem cut_tube_active_meas (D : CutTrial) (n : ℕ) (s : ℝ) (hN : 1 ≤ N)
    (T : CutForest (N := N) ι m) (U : ι → Option ℝ) (e : κ × Bool ↪ ι) :
    Measurable (cut_tube_active D n s T U e) := by
  refine Measurable.mul (Finset.measurable_fun_prod _ fun a _ => ?_)
    (Finset.measurable_fun_prod _ fun b _ => cut_forest_actual_meas D n N hN s _ _ _)
  exact cut_forest_actual_meas D n N hN s (T.child (e (a,false))) (T.child (e (a,true))) none

theorem cut_tube_active_ne (D : CutTrial) (n : ℕ) (s : ℝ) (T : CutForest (N := N) ι m)
    (U : ι → Option ℝ) (e : κ × Bool ↪ ι) (Z : Config N)
    (h : cut_tube_active D n s T U e Z ≠ 0) (b : ι) :
    cut_forest_actual D n N s (T.child b) (T.parent (T.child b)) (U b) Z ≠ 0 := by
  intro hz
  apply h
  unfold cut_tube_active
  rw [Finset.prod_eq_zero (Finset.mem_univ b) hz,mul_zero]

end RieszChaos.ProofsB
