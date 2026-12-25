module

public import ChaosF.Section7.Proofs.PthShortGain
public import ChaosF.Section7.Proofs.PthExcessSlow
public import ChaosF.Section3.Proofs.SparseCells

/-! # Budget for the omitted parts of the marker excess -/

@[expose] public section

namespace ChaosF.Proofs

open S6 S7

theorem pth_excess_omitted_budget (A C Cf Cl C₁ : ℝ) (ml m₂ : ℕ) (ha : 0 ≤ A) (hc : 0 ≤ C) :
    ∃ B : ℝ, 0 < B ∧ ∃ m N₀ : ℕ, ∀ N ≥ N₀, 2 ≤ N →
      ∀ L : Restart N, L.Outer ∨ L.InnerL → L.I.Scales → 0 ≤ L.I.P →
      L.I.P ≤ Cl * logScale N ^ ml * pPlus L.I.h N → 0 ≤ C₁ * logScale N ^ m₂ →
      ∀ E : Env, ∀ n : ℝ, 0 ≤ n → n ≤ (3 + 2 * |Cf|) * (C₁ * logScale N ^ m₂ * L.I.P) →
        let Λ := C₁ * logScale N ^ m₂
        2 * (A * (8 * logScale N) * (8 * (1 + |Cf|) * Λ ^ 2 * L.I.P * (Λ * sStar2 E N)) +
          A * (8 * logScale N) * ((3 * C * Λ) * (110592 * n * Λ ^ 2 *
            (sStar2 E N + N * L.h' ^ 3 * scTau N * scRho N * (L.h' / scTau N))))) ≤
          (B * logScale N ^ m) * (L.I.P * sStar2 E N) + tiny L (1 / 100) := by
  let D := 5308416 * A * C * (3 + 2 * |Cf|) * |C₁| ^ 4
  let F := 128 * A * (1 + |Cf|) * |C₁| ^ 3
  let m := 1 + m₂ * 4
  let m' := 1 + m₂ * 3
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  have hF : 0 ≤ F := by dsimp only [F]; positivity
  obtain ⟨N₀, hgain⟩ := pth_short_gain D Cl ml m hD
  refine ⟨1 + F + D, by linarith, m, N₀, ?_⟩
  intro N hN₀ hN L hL hsc hP hPu hΛ E n _ hn Λ
  have hNp : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hh : 0 ≤ L.I.h := by
    rcases hL with ho | hi <;> rw [show L.I.h = _ from by first | exact ho.1 | exact hi.1] <;>
      exact Real.rpow_nonneg hNp.le _
  have hh' : 0 ≤ L.h' := by
    rcases hL with ho | hi
    · rw [ho.2.2.2]
      unfold hMark
      exact mul_nonneg (Real.rpow_nonneg hNp.le _) (Real.rpow_nonneg hNp.le _)
    · rw [hi.2.2.2]
      exact Real.rpow_nonneg hNp.le _
  let X := (N : ℝ) * L.h' ^ 3 * scTau N * scRho N * (L.h' / scTau N)
  let G := logScale N
  let q := sStar2 E N
  have hG := st_logScale_one hN
  have hG₀ := zero_le_one.trans hG
  have hτ : 0 < scTau N := Real.rpow_pos_of_pos hNp _
  have hρ : 0 ≤ scRho N := Real.rpow_nonneg hNp.le _
  have hX : 0 ≤ X := by dsimp only [X]; positivity
  have hq : 0 ≤ q := by
    dsimp only [q]
    unfold sStar2 charge
    exact div_nonneg (inv_nonneg.mpr hNp.le) (Real.rpow_nonneg hNp.le _)
  have hΛ' : Λ = |C₁| * G ^ m₂ := by
    calc
      _ = |C₁ * G ^ m₂| := (abs_of_nonneg hΛ).symm
      _ = _ := by rw [abs_mul, abs_of_nonneg (pow_nonneg hG₀ _)]
  have hsmall : D * G ^ m * L.I.P * X ≤ tiny L (1 / 100) := by
    exact hgain N hN₀ hN L.I hsc hP hPu X hX
      ((pth_excess_drop hN L hL).trans (by
        have h : 0 ≤ powScale (-20000) N * (likelihoodScale N * L.I.h) :=
          mul_nonneg (Real.rpow_nonneg hNp.le _) (mul_nonneg (Real.rpow_nonneg hNp.le _) hh)
        linarith only [h]))
  have hmono : F * G ^ m' ≤ (1 + F) * G ^ m := by
    have hm : m' ≤ m := by dsimp only [m', m]; omega
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hG hm) hF).trans ?_
    exact mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hG₀ _)
  calc
    _ = (128 * A * (1 + |Cf|) * G * Λ ^ 3) * (L.I.P * q) +
        (5308416 * A * C * G * Λ ^ 3 * (q + X)) * n := by
      dsimp only [G, q, X]
      ring
    _ ≤ (128 * A * (1 + |Cf|) * G * Λ ^ 3) * (L.I.P * q) +
        (5308416 * A * C * G * Λ ^ 3 * (q + X)) * ((3 + 2 * |Cf|) * (Λ * L.I.P)) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left hn (by positivity))
    _ = (F * G ^ m') * (L.I.P * q) + (D * G ^ m) * (L.I.P * q) + D * G ^ m * L.I.P * X := by
      rw [hΛ']
      dsimp only [F, D, m, m']
      simp only [pow_add, pow_mul]
      ring
    _ ≤ _ := by
      refine (add_le_add (add_le_add (mul_le_mul_of_nonneg_right hmono (mul_nonneg hP hq))
        le_rfl) hsmall).trans_eq ?_
      ring

end ChaosF.Proofs
