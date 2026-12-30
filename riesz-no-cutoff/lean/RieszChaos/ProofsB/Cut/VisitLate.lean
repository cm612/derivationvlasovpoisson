module

public import RieszChaos.ProofsB.Cut.CutMicroRows
public import RieszChaos.ProofsB.S11Aux

@[expose] public section
namespace RieszChaos.ProofsB
open MeasureTheory Set

theorem cut_visit_late_bound {N : ℕ} (F : Fin N → Fin N → ℝ → ℝ)
    {a h B : ℝ} (ha : 0 ≤ a) (hh : a ≤ h) (hB : 0 ≤ B)
    (hf : ∀ i j, i < j → ∀ u ∈ Icc a h, F i j u ≤ B) :
    (∑ i : Fin N, ∑ j ∈ Finset.univ.filter (i < ·), ∫ u in a..h, F i j u) ≤
      (N : ℝ)^2 * h * B := by
  have hh₀ := ha.trans hh
  have hpair (i j : Fin N) (hij : i < j) : (∫ u in a..h, F i j u) ≤ h * B := by
    by_cases hi : IntervalIntegrable (F i j) volume a h
    · refine (intervalIntegral.integral_mono_on hh hi intervalIntegrable_const (hf i j hij)).trans ?_
      rw [intervalIntegral.integral_const, smul_eq_mul]
      exact mul_le_mul_of_nonneg_right (sub_le_self _ ha) hB
    · rw [intervalIntegral.integral_undef hi]
      exact mul_nonneg hh₀ hB
  calc
    _ ≤ ∑ _i : Fin N, (N : ℝ) * (h * B) := by
      refine Finset.sum_le_sum fun i _ =>
        (Finset.sum_le_sum fun j hj => hpair i j (Finset.mem_filter.mp hj).2).trans ?_
      rw [Finset.sum_const, nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ (mul_nonneg hh₀ hB)
      exact_mod_cast ((Finset.univ.filter (i < ·)).card_le_univ.trans_eq (Fintype.card_fin N))
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

theorem cut_visit_tri_nonneg (r : ScalesRow) {N : ℕ} (hN : 1 ≤ N) :
    0 ≤ cut_tri_scale r N := by
  have hm : 0 < signm r N := lengthScale_pos _ hN
  have hb : 0 < signB r N := lengthScale_pos _ hN
  have hh : 0 < signH r N := lengthScale_pos _ hN
  unfold cut_tri_scale
  dsimp only [predictionTheta]
  positivity

end RieszChaos.ProofsB
