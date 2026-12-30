module

public import RieszChaos.ProofsB.Cut.ForestVisitPair
public import RieszChaos.ProofsB.Cut.ForestVisitLaw

@[expose] public section
namespace RieszChaos.ProofsB
open Set MeasureTheory
open scoped ENNReal

theorem cut_visit_pair_prod (r : ScalesRow) {N : ℕ} {i j k l : Fin N} (hij : i ≠ j)
    (hk : k ∈ predictionIndexSet i j) (hl : l ∈ predictionIndexSet i j) (hkl : k ≠ l)
    (b c : Bool) (Z : Config N) :
    let V := cut_visit_pair hij hk hl hkl b c
    (∏ a, ENNReal.ofReal (switchS r N (Z (cut_visit_anchor V a)) (Z (V.leaf a)))) =
      ENNReal.ofReal (cut_twoVisitS r i j Z (k,b)) *
      ENNReal.ofReal (cut_twoVisitS r i j Z (l,c)) := by
  intro V
  rw [Fintype.prod_bool]
  cases b <;> cases c <;> rfl

theorem cut_visit_pair_integral (r : ScalesRow) {N : ℕ} (hn : 1 ≤ N)
    (μ : Measure (Config N)) (i j k l : Fin N) (hkl : k ≠ l)
    {L : Config N → ℝ} (hL : Measurable L) (hpos : ∀ Z, 0 ≤ L Z)
    {B : ℝ≥0∞}
    (hb : ∀ b c : Bool, (∫⁻ Z, ENNReal.ofReal (L Z) *
      (ENNReal.ofReal (cut_twoVisitS r i j Z (k,b)) *
       ENNReal.ofReal (cut_twoVisitS r i j Z (l,c))) ∂μ) ≤ B) :
    (∫⁻ Z, ENNReal.ofReal (L Z * cut_twoVisitBlock r i j k l Z) ∂μ) ≤ 4 * B := by
  let F := fun (b c : Bool) (Z : Config N) => ENNReal.ofReal (L Z) *
    (ENNReal.ofReal (cut_twoVisitS r i j Z (k,b)) *
     ENNReal.ofReal (cut_twoVisitS r i j Z (l,c)))
  have hm (b c) : Measurable (F b c) :=
    hL.ennreal_ofReal.mul ((cut_visit_pair_meas r hn i j k b).ennreal_ofReal.mul
      (cut_visit_pair_meas r hn i j l c).ennreal_ofReal)
  simp_rw [cut_visit_pair_sum r i j k l hkl _ (hpos _)]
  rw [lintegral_finsetSum _ (fun b _ => Finset.measurable_fun_sum _ fun c _ => hm b c)]
  calc
    _ ≤ ∑ _b : Bool, ∑ _c : Bool, B := by
      refine Finset.sum_le_sum fun b _ => ?_
      rw [lintegral_finsetSum _ (fun c _ => hm b c)]
      exact Finset.sum_le_sum fun c _ => hb b c
    _ = _ := by simp [Fintype.sum_bool]; ring

end RieszChaos.ProofsB
