module

public import RieszChaos.ProofsB.Cut.ForestVisit
public import RieszChaos.ProofsB.Cut.TwoVisitBlock
public import RieszChaos.ProofsB.Sign.SignSwitchGeom

@[expose] public section
namespace RieszChaos.ProofsB
open Set MeasureTheory
open scoped ENNReal

def cut_visit_pair {N : ℕ} {i j k l : Fin N} (hij : i ≠ j)
    (hk : k ∈ predictionIndexSet i j) (hl : l ∈ predictionIndexSet i j) (hkl : k ≠ l)
    (b c : Bool) : CutVisitLabels Bool i j where
  seed := hij
  leaf := fun a => if a then k else l
  inj := by rintro (_|_) (_|_) <;> simp [hkl,hkl.symm]
  off_i := by
    rintro (_|_) <;> simp [(mem_predictionIndexSet.mp hk).1,(mem_predictionIndexSet.mp hl).1]
  off_j := by
    rintro (_|_) <;> simp [(mem_predictionIndexSet.mp hk).2,(mem_predictionIndexSet.mp hl).2]
  near := fun a => if a then !b else !c

set_option maxHeartbeats 650000 in
theorem cut_visit_pair_meas (r : ScalesRow) {N : ℕ} (hn : 1 ≤ N) (i j k : Fin N)
    (b : Bool) : Measurable (fun Z : Config N => cut_twoVisitS r i j Z (k,b)) := by
  have hm : Measurable (fun Z : Config N => (Z (cut_twoVisitMark i j b), Z k)) :=
    (measurable_pi_apply _).prodMk (measurable_pi_apply _)
  unfold cut_twoVisitS
  change Measurable ((fun p : Phase × Phase => switchS r N p.1 p.2) ∘
    (fun Z : Config N => (Z (cut_twoVisitMark i j b), Z k)))
  exact (measurable_switchS r hn).comp hm

theorem cut_visit_pair_factor (r : ScalesRow) {N : ℕ} (i j k : Fin N)
    (b : Bool) (Z : Config N) : 0 ≤ cut_twoVisitS r i j Z (k,b) ∧
    cut_twoVisitS r i j Z (k,b) ≤ 1 := by
  unfold cut_twoVisitS switchS
  split <;> norm_num

theorem cut_visit_pair_sum (r : ScalesRow) {N : ℕ} (i j k l : Fin N) (hkl : k ≠ l)
    (Z : Config N) {x : ℝ} (hx : 0 ≤ x) :
    ENNReal.ofReal (x * cut_twoVisitBlock r i j k l Z) =
    ∑ b : Bool, ∑ c : Bool, ENNReal.ofReal x *
      (ENNReal.ofReal (cut_twoVisitS r i j Z (k,b)) *
       ENNReal.ofReal (cut_twoVisitS r i j Z (l,c))) := by
  have hne (b c : Bool) : (l,c) ≠ (k,b) := fun e => hkl (congrArg Prod.fst e.symm)
  have hpos (b c : Bool) := mul_nonneg hx (mul_nonneg
    (cut_visit_pair_factor r i j k b Z).1 (cut_visit_pair_factor r i j l c Z).1)
  simp only [cut_twoVisitBlock,hne,ite_false,Finset.mul_sum]
  rw [ENNReal.ofReal_sum_of_nonneg fun b _ => Finset.sum_nonneg fun c _ => hpos b c]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [ENNReal.ofReal_sum_of_nonneg fun c _ => hpos b c]
  exact Finset.sum_congr rfl fun c _ => by
    rw [ENNReal.ofReal_mul hx,ENNReal.ofReal_mul (cut_visit_pair_factor r i j k b Z).1]

end RieszChaos.ProofsB
