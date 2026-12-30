module

public import RieszChaos.ProofsB.Cut.TriTailBudget
public import RieszChaos.ProofsB.Cut.TrialTransfer

@[expose] public section

namespace RieszChaos.ProofsB

open Set MeasureTheory
open scoped ENNReal

/-- The fixed-offset triangle integrands for the ordinary score have
a global polynomial envelope, including outside the one-row good set. -/
theorem cut_tri_score_envelope (D : CutTrial) (hD : cut_is_score D) :
    ∃ C ≥ 0, ∀ n N, 1 ≤ N → ∀ s ∈ Icc 0 D.T,
    ∀ u ∈ Icc 0 (signH D.row N), ∀ v ∈ Icc 0 (signH D.row N),
    ∀ (i j k : Fin N) (a : Fin 3) (Z : Config N),
      cut_tri_integrand D n N s i j k u v a Z ≤ C * (N : ℝ) ^ (2 * (D.row.a : ℝ) * D.α) := by
  obtain ⟨K, hK, hscore⟩ := hD.1.toBaseProfile.score_boundedLipschitz.bounded
  refine ⟨(1 + 2 * K)^2, sq_nonneg _, ?_⟩
  intro n N hN s hs u hu v hv i j k a Z
  let e := (D.row.a : ℝ) * D.α
  have hN1 : 1 ≤ (N : ℝ) := by exact_mod_cast hN
  have hN0 : 0 < (N : ℝ) := zero_lt_one.trans_le hN1
  have he : 0 ≤ e := mul_nonneg (by
    rcases D.hrow with hr | hr <;> norm_num [hr, scalesRowSubcritical, scalesRowCoulomb]) D.hα.pos.le
  let B := (1 + 2 * K) * (N : ℝ)^e
  have hB : 1 ≤ B := by
    have hpow := Real.one_le_rpow hN1 he
    have h₁ : 1 ≤ 1 + 2 * K := by linarith
    simpa [B] using mul_le_mul h₁ hpow (zero_le_one : (0 : ℝ) ≤ 1) (show 0 ≤ 1 + 2 * K by positivity)
  have hB₀ : 0 ≤ B := zero_le_one.trans hB
  have hc : ∀ t ∈ Icc 0 (signH D.row N), ∀ l : Fin N,
      |cut_raw D n N s i l t Z| ≤ B := by
    intro t ht l
    have htime : s+t ∈ profileTimeInterval D.T := ⟨add_nonneg hs.1 ht.1,
      add_le_add hs.2 (ht.2.trans (signH_le_one D.hrow hN))⟩
    have h := abs_predictionL_le D.hα D.row D.hrow D.hχ D.flow n s hN i l t hK
      (hscore (s+t) htime) Z
    have heq : cut_raw D n N s i l t Z = predictionL D.row D.χ D.flow n s i l t Z := by
      simp [cut_raw, cutPredictedSymbol, predictionL, hD.2.2 N, flowClamp_eq_of_mem htime]
    rw [heq]
    refine h.trans ?_
    unfold signA lengthScale
    rw [← Real.rpow_mul hN0.le, show -(D.row.a : ℝ) * -D.α = e by dsimp [e]; ring]
    dsimp [B]
    exact mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hN0.le _)
  have h₀ : cut_tri_integrand D n N s i j k u v a Z ≤ B^2 := by
    have hS (l q : Fin N) : switchS D.row N (Z l) (Z q) ≤ 1 := by
      unfold switchS
      split <;> norm_num
    have h₁ : |cut_raw D n N s i j u Z| * |cut_raw D n N s i k v Z| ≤ B^2 := by
      rw [pow_two]
      exact mul_le_mul (hc u hu j) (hc v hv k) (abs_nonneg _) hB₀
    fin_cases a
    · exact (mul_le_of_le_one_right (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (hS j k)).trans h₁
    · exact (mul_le_of_le_one_right (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (hS i j)).trans h₁
    · have hs₀ : 0 ≤ switchS D.row N (Z i) (Z k) := by unfold switchS; split <;> norm_num
      have hi := mul_le_of_le_one_right (abs_nonneg (cut_raw D n N s i j u Z)) (hS i k)
      exact (mul_le_of_le_one_right (mul_nonneg (abs_nonneg _) hs₀) (hS j k)).trans
        (hi.trans ((hc u hu j).trans (by nlinarith only [mul_le_mul_of_nonneg_left hB hB₀])))
  refine h₀.trans_eq ?_
  have heq : ((N : ℝ)^e)^2 = (N : ℝ)^(2 * (D.row.a : ℝ) * D.α) := by
    calc
      ((N : ℝ)^e)^2 = ((N : ℝ)^e)^(2 : ℝ) := (Real.rpow_natCast _ 2).symm
      _ = (N : ℝ)^(e * 2) := (Real.rpow_mul hN0.le e 2).symm
      _ = _ := by congr 1; dsimp [e]; ring
  dsimp [B]
  rw [mul_pow, heq]

end RieszChaos.ProofsB
