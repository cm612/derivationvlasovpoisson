module

public import RieszChaos.ProofsB.Cut.TwoVisitBlock
public import RieszChaos.ProofsB.Sign.SignSwitchGeom

@[expose] public section
namespace RieszChaos.ProofsB
open MeasureTheory

theorem cut_visit_diagonal (r : ScalesRow) {N : ℕ} (i j k : Fin N) (Z : Config N) :
    cut_twoVisitBlock r i j k k Z =
      2 * switchS r N (Z i) (Z k) * switchS r N (Z j) (Z k) := by
  simp [cut_twoVisitBlock, cut_twoVisitS, cut_twoVisitMark]
  ring

set_option maxHeartbeats 640000 in
theorem cut_visit_measurable (r : ScalesRow) {N : ℕ} (hN : 1 ≤ N) (i j k l : Fin N) :
    Measurable (cut_twoVisitBlock r i j k l) := by
  have hπ (a : Fin N) : Measurable (fun Z : Config N => Z a) := measurable_pi_apply _
  have hS (a b : Fin N) : Measurable (fun Z : Config N => switchS r N (Z a) (Z b)) := by
    simpa only [Function.comp_def] using (measurable_switchS r hN).comp ((hπ a).prodMk (hπ b))
  have hs (e : Fin N × Bool) : Measurable (fun Z => cut_twoVisitS r i j Z e) :=
    hS (cut_twoVisitMark i j e.2) e.1
  unfold cut_twoVisitBlock
  refine Finset.measurable_fun_sum _ fun b _ => Finset.measurable_fun_sum _ fun c _ => ?_
  by_cases h : (l,c) = (k,b)
  · simp only [h, if_true]
    exact measurable_const
  · simp only [h, if_false]
    exact (hs (k,b)).mul (hs (l,c))

/-- This inequality also covers the convention for a divergent real integral. -/
theorem cut_visit_sum_le {X ι : Type*} [MeasurableSpace X] (μ : Measure X)
    (A : Finset ι) (f : ι → X → ℝ)
    (hm : ∀ i ∈ A, Measurable (f i)) (hp : ∀ i ∈ A, ∀ x, 0 ≤ f i x) :
    (∫ x, ∑ i ∈ A, f i x ∂μ) ≤ ∑ i ∈ A, ∫ x, f i x ∂μ := by
  by_cases h : Integrable (fun x => ∑ i ∈ A, f i x) μ
  · refine le_of_eq (integral_finsetSum A fun i hi =>
      h.mono' (hm i hi).aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_))
    rw [Real.norm_eq_abs, abs_of_nonneg (hp i hi x)]
    exact Finset.single_le_sum (fun j hj => hp j hj x) hi
  · rw [integral_undef h]
    exact Finset.sum_nonneg fun i hi => integral_nonneg (hp i hi)

/-- One prediction and two visits at a fixed late offset. -/
theorem cut_visit_pair_le (r : ScalesRow) {N : ℕ} (hN : 1 ≤ N) (i j : Fin N)
    (μ : Measure (Config N)) (L : Config N → ℝ) (hm : Measurable L)
    {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (ht : ∀ k ∈ predictionIndexSet i j, ∀ l ∈ predictionIndexSet i j, k ≠ l →
      (∫ Z, |L Z| * cut_twoVisitBlock r i j k l Z ∂μ) ≤ A)
    (hd : ∀ k ∈ predictionIndexSet i j,
      (∫ Z, |L Z| * switchS r N (Z i) (Z k) * switchS r N (Z j) (Z k) ∂μ) ≤ B) :
    (∫ Z, |L Z| * cut_twoVisitPairs (cut_twoVisitFactors i j) (cut_twoVisitS r i j Z) ∂μ) ≤
      N * ((N : ℝ) * A + 2 * B) := by
  let U := predictionIndexSet i j
  let F (k l : Fin N) (Z : Config N) := |L Z| * cut_twoVisitBlock r i j k l Z
  have hf (k l) : Measurable (F k l) := (continuous_abs.measurable.comp hm).mul (cut_visit_measurable r hN i j k l)
  have hp (k l Z) : 0 ≤ F k l Z := mul_nonneg (abs_nonneg _) (cut_twoVisit_block_nonneg ..)
  have hcard (V : Finset (Fin N)) : (V.card : ℝ) ≤ N := by
    exact_mod_cast (V.card_le_univ.trans_eq (Fintype.card_fin N))
  simp only [cut_twoVisit_block_split, Finset.mul_sum]
  refine (cut_visit_sum_le μ U (fun k Z => ∑ l ∈ U, F k l Z)
    (fun k _ => Finset.measurable_fun_sum _ fun l _ => hf k l)
    (fun k _ Z => Finset.sum_nonneg fun l _ => hp k l Z)).trans ?_
  refine (Finset.sum_le_sum (s := U) (g := fun _ => (N : ℝ) * A + 2 * B)
    fun k hk => ?_).trans ?_
  · refine (cut_visit_sum_le μ U (F k) (fun l _ => hf k l) (fun l _ => hp k l)).trans ?_
    rw [← Finset.sum_erase_add _ _ hk]
    apply add_le_add
    · refine (Finset.sum_le_sum fun l hl => ht k hk l (Finset.mem_of_mem_erase hl)
        (Finset.ne_of_mem_erase hl).symm).trans ?_
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (hcard _) hA
    · have he : F k k = fun Z => 2 * (|L Z| * switchS r N (Z i) (Z k) *
          switchS r N (Z j) (Z k)) := by
        funext Z
        unfold F
        rw [cut_visit_diagonal]
        ring
      rw [he, integral_const_mul]
      exact mul_le_mul_of_nonneg_left (hd k hk) (by norm_num)
  · rw [Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (hcard _) (by positivity)

end RieszChaos.ProofsB
