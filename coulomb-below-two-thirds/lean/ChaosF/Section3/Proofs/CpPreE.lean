module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! # Part F, Section 3: the abstract final inequality of the signed estimate (FILE CpPreE, prefix `cp_`)

Pure real arithmetic used by `cp_pre` in CpPreB: the balance bound, the signed bound and the
pair and jump bounds are combined with constants `CB, CS, C3, C4, C5, Ccg` and the abstract
quantities `A1, …, A5 ≥ 0`, `Λ ≥ 1`. -/

@[expose] public section

namespace ChaosF.Proofs

/-- The final linear combination of the signed estimate, on real numbers. -/
theorem cp_combine (CB CS C3 C4 C5 Ccg Λ C A1 A2 A3 A4 A5 Pb I0 Zv Kt : ℝ)
    (hCB : 0 ≤ CB) (hCS : 0 ≤ CS) (hC3 : 0 ≤ C3) (hC4 : 0 ≤ C4) (hC5 : 0 ≤ C5)
    (hCcg : 0 ≤ Ccg) (hΛ : 1 ≤ Λ)
    (hC : CB * (1 + C5 + Ccg + CS * (Ccg + C3 + C4)) ≤ C)
    (hA1 : 0 ≤ A1) (hA2 : 0 ≤ A2) (hA3 : 0 ≤ A3) (hA4 : 0 ≤ A4) (hA5 : 0 ≤ A5) (hKt : 0 ≤ Kt)
    (hI0 : I0 ≤ CB * Λ * (A1 + A2 + Pb) + CB * Zv + CB * Kt)
    (hZ : Zv ≤ Ccg * Λ * A3 + CS * (C3 * Λ * A4 + C4 * Λ * A5))
    (hPb : Pb ≤ C5 * A4) :
    I0 ≤ C * Λ ^ 2 * (A1 + A2 + A3 + A4 + A5) + C * Kt := by
  have hΛ0 : 0 ≤ Λ := by linarith
  have hS : 0 ≤ CS * (Ccg + C3 + C4) := mul_nonneg hCS (by linarith)
  have hX1 : 1 ≤ 1 + C5 + Ccg + CS * (Ccg + C3 + C4) := by linarith
  have hX : 0 ≤ 1 + C5 + Ccg + CS * (Ccg + C3 + C4) := by linarith
  have hC0 : 0 ≤ C := le_trans (mul_nonneg hCB hX) hC
  have hCB1 : CB ≤ C := by
    have : CB ≤ CB * (1 + C5 + Ccg + CS * (Ccg + C3 + C4)) :=
      le_mul_of_one_le_right hCB hX1
    linarith
  -- the coefficient bound: CB Λ (1 + C5 + Ccg + CS (Ccg + C3 + C4)) ≤ C Λ²
  have hD : CB * Λ * (1 + C5 + Ccg + CS * (Ccg + C3 + C4)) ≤ C * Λ ^ 2 := by
    calc CB * Λ * (1 + C5 + Ccg + CS * (Ccg + C3 + C4))
        = (CB * (1 + C5 + Ccg + CS * (Ccg + C3 + C4))) * Λ := by ring
      _ ≤ C * Λ := mul_le_mul_of_nonneg_right hC hΛ0
      _ ≤ C * Λ ^ 2 := mul_le_mul_of_nonneg_left (by nlinarith) hC0
  have n1 : 0 ≤ CB * Λ * C5 := mul_nonneg (mul_nonneg hCB hΛ0) hC5
  have n2 : 0 ≤ CB * Λ * Ccg := mul_nonneg (mul_nonneg hCB hΛ0) hCcg
  have n3 : 0 ≤ CB * Λ * (CS * Ccg) := mul_nonneg (mul_nonneg hCB hΛ0) (mul_nonneg hCS hCcg)
  have n4 : 0 ≤ CB * Λ * (CS * C3) := mul_nonneg (mul_nonneg hCB hΛ0) (mul_nonneg hCS hC3)
  have n5 : 0 ≤ CB * Λ * (CS * C4) := mul_nonneg (mul_nonneg hCB hΛ0) (mul_nonneg hCS hC4)
  have n0 : 0 ≤ CB * Λ := mul_nonneg hCB hΛ0
  have hsum : CB * Λ * (1 + C5 + Ccg + CS * (Ccg + C3 + C4)) =
      CB * Λ + CB * Λ * C5 + CB * Λ * Ccg + CB * Λ * (CS * Ccg) + CB * Λ * (CS * C3)
        + CB * Λ * (CS * C4) := by ring
  have k1 : CB * Λ ≤ C * Λ ^ 2 := by linarith
  have k2 : CB * Λ * C5 + CB * (CS * (C3 * Λ)) ≤ C * Λ ^ 2 := by
    have : CB * (CS * (C3 * Λ)) = CB * Λ * (CS * C3) := by ring
    linarith
  have k3 : CB * Λ * Ccg ≤ C * Λ ^ 2 := by linarith
  have k4 : CB * (CS * (C4 * Λ)) ≤ C * Λ ^ 2 := by
    have : CB * (CS * (C4 * Λ)) = CB * Λ * (CS * C4) := by ring
    linarith
  have f1 := mul_le_mul_of_nonneg_right k1 hA1
  have f2 := mul_le_mul_of_nonneg_right k1 hA2
  have f3 := mul_le_mul_of_nonneg_right k3 hA3
  have f4 := mul_le_mul_of_nonneg_right k2 hA4
  have f5 := mul_le_mul_of_nonneg_right k4 hA5
  have f6 := mul_le_mul_of_nonneg_right hCB1 hKt
  have g1 := mul_le_mul_of_nonneg_left hPb n0
  have g2 := mul_le_mul_of_nonneg_left hZ hCB
  linarith [f1, f2, f3, f4, f5, f6, g1, g2, hI0]

end ChaosF.Proofs
