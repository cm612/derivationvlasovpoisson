module

public import ChaosF.Final.Proofs.AdjOpE

/-! # ADJ-OP (F): the Leibniz bound for `F_e = -h · ∂_e g`: `‖D^j F_e z‖ ≤ 30 M C_f e^{-c‖z‖}` for `j ≤ 4`. -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory Set Filter Topology RepulsiveChaos RepulsiveChaos.ExampleSplit
open scoped ContDiff

/-- Derivatives of `z ↦ ∂_w g z` in terms of those of `g`. -/
theorem adj_op_iter_apply {g : Phase → ℝ} (hg : ContDiff ℝ 5 g) (w : Phase) {l : ℕ} (hl : l + 1 ≤ 5)
    (z : Phase) :
    ‖iteratedFDeriv ℝ l (fun z : Phase => fderiv ℝ g z w) z‖ ≤ ‖w‖ * ‖iteratedFDeriv ℝ (l + 1) g z‖ := by
  have hfd : ContDiff ℝ l (fderiv ℝ g) := hg.fderiv_right (by exact_mod_cast hl)
  have hL := ContinuousLinearMap.norm_iteratedFDeriv_comp_left (N := (l : ℕ∞)) (ContinuousLinearMap.apply ℝ ℝ w)
    (hfd.contDiffAt (x := z)) (le_refl _)
  have hLn : ‖ContinuousLinearMap.apply ℝ ℝ w‖ ≤ ‖w‖ :=
    ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun φ => by simpa [mul_comm] using φ.le_opNorm w
  have hfdn : ‖iteratedFDeriv ℝ l (fderiv ℝ g) z‖ = ‖iteratedFDeriv ℝ (l + 1) g z‖ :=
    norm_iteratedFDeriv_fderiv
  have heq : (fun z : Phase => fderiv ℝ g z w) = (ContinuousLinearMap.apply ℝ ℝ w) ∘ (fderiv ℝ g) := rfl
  rw [heq]
  calc ‖iteratedFDeriv ℝ l ((ContinuousLinearMap.apply ℝ ℝ w) ∘ (fderiv ℝ g)) z‖
      ≤ ‖ContinuousLinearMap.apply ℝ ℝ w‖ * ‖iteratedFDeriv ℝ l (fderiv ℝ g) z‖ := hL
    _ ≤ ‖w‖ * ‖iteratedFDeriv ℝ l (fderiv ℝ g) z‖ :=
        mul_le_mul_of_nonneg_right hLn (norm_nonneg _)
    _ = ‖w‖ * ‖iteratedFDeriv ℝ (l + 1) g z‖ := by rw [hfdn]

theorem adj_op_choose_le (j i : ℕ) (hj : j ≤ 4) (hi : i ≤ j) : j.choose i ≤ 6 := by
  interval_cases j <;> interval_cases i <;> simp_all [Nat.choose]

/-- **Leibniz bound**: `F_e = (-h)·∂_e g` is `C⁴` with `‖D^j F_e‖ ≤ 30 M C_f e^{-c‖z‖}` for `j ≤ 4`. -/
theorem adj_op_Fk_bound {g h : Phase → ℝ} {c Cf M : ℝ} (hg : ContDiff ℝ 5 g)
    (hgb : ∀ j : ℕ, j ≤ 5 → ∀ z : Phase, ‖iteratedFDeriv ℝ j g z‖ ≤ Cf * expW c z)
    (hh : ContDiff ℝ 4 h) (hhb : ∀ j : ℕ, j ≤ 4 → ∀ z : Phase, ‖iteratedFDeriv ℝ j h z‖ ≤ M)
    (hCf : 0 ≤ Cf) (hM : 0 ≤ M) (e : Pos) (he : ‖e‖ ≤ 1) :
    ContDiff ℝ 4 (adj_op_Fk g h e) ∧
      ∀ j : ℕ, j ≤ 4 → ∀ z : Phase, ‖iteratedFDeriv ℝ j (adj_op_Fk g h e) z‖ ≤ 30 * M * Cf * expW c z := by
  have hD : ContDiff ℝ 4 (fun z : Phase => fderiv ℝ g z (0, e)) :=
    (hg.fderiv_right (m := 4) (by norm_num)).clm_apply contDiff_const
  have hN : ContDiff ℝ 4 (fun z : Phase => -h z) := hh.neg
  have hF : ContDiff ℝ 4 (adj_op_Fk g h e) := hN.mul hD
  refine ⟨hF, fun j hj z => ?_⟩
  have hL := norm_iteratedFDeriv_mul_le hN hD z (n := j) (by exact_mod_cast hj)
  have hterm : ∀ i ∈ Finset.range (j + 1),
      (j.choose i : ℝ) * ‖iteratedFDeriv ℝ i (fun x : Phase => -h x) z‖ *
        ‖iteratedFDeriv ℝ (j - i) (fun z : Phase => fderiv ℝ g z (0, e)) z‖ ≤ 6 * M * (Cf * expW c z) := by
    intro i hi
    have hi' : i ≤ j := by
      rw [Finset.mem_range] at hi
      omega
    have h1 : ‖iteratedFDeriv ℝ i (fun x : Phase => -h x) z‖ ≤ M := by
      show ‖iteratedFDeriv ℝ i (-h) z‖ ≤ M
      rw [iteratedFDeriv_neg_apply, norm_neg]
      exact hhb i (by omega) z
    have h2 : ‖iteratedFDeriv ℝ (j - i) (fun z : Phase => fderiv ℝ g z (0, e)) z‖ ≤ Cf * expW c z := by
      have hA := adj_op_iter_apply hg (((0 : Pos), e) : Phase) (l := j - i) (by omega) z
      have hB := hgb (j - i + 1) (by omega) z
      have hE : ‖((0 : Pos), e)‖ ≤ 1 := by
        rw [Prod.norm_def]
        exact max_le (by simp) he
      calc _ ≤ ‖((0 : Pos), e)‖ * ‖iteratedFDeriv ℝ (j - i + 1) g z‖ := hA
        _ ≤ 1 * (Cf * expW c z) := mul_le_mul hE hB (norm_nonneg _) zero_le_one
        _ = Cf * expW c z := one_mul _
    have hc6 : (j.choose i : ℝ) ≤ 6 := by
      exact_mod_cast adj_op_choose_le j i (by omega) hi'
    exact mul_le_mul (mul_le_mul hc6 h1 (norm_nonneg _) (by norm_num)) h2 (norm_nonneg _)
      (mul_nonneg (by norm_num) hM)
  have hj5 : ((j + 1 : ℕ) : ℝ) ≤ 5 := by exact_mod_cast (by omega : j + 1 ≤ 5)
  calc ‖iteratedFDeriv ℝ j (adj_op_Fk g h e) z‖
      ≤ ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * ‖iteratedFDeriv ℝ i (fun x : Phase => -h x) z‖ *
          ‖iteratedFDeriv ℝ (j - i) (fun z : Phase => fderiv ℝ g z (0, e)) z‖ := hL
    _ ≤ ∑ i ∈ Finset.range (j + 1), 6 * M * (Cf * expW c z) := Finset.sum_le_sum hterm
    _ = ((j + 1 : ℕ) : ℝ) * (6 * M * (Cf * expW c z)) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ 5 * (6 * M * (Cf * expW c z)) :=
        mul_le_mul_of_nonneg_right hj5 (mul_nonneg (mul_nonneg (by norm_num) hM) (mul_nonneg hCf (expW_nonneg _ _)))
    _ = 30 * M * Cf * expW c z := by ring

end ChaosF.Proofs
