module

public import ChaosF.Section7.Proofs.PthExcessClean
public import ChaosF.Section3.Proofs.SparseCells

/-! # A polynomial logarithmic bound for the marker excess coefficient -/

@[expose] public section

namespace ChaosF.Proofs

theorem pth_excess_coef_bound (Cf Cl D C₁ : ℝ) (ml mD m₂ : ℕ)
    (hf : 0 ≤ Cf) (hd : 0 ≤ D) :
    ∃ B : ℝ, 0 < B ∧ ∃ m : ℕ, ∀ N : ℕ, 2 ≤ N →
      0 ≤ Cl * logScale N ^ ml → 0 ≤ C₁ * logScale N ^ m₂ →
      let Λ := C₁ * logScale N ^ m₂
      0 ≤ pth_excess_coef N Cf (Cl * logScale N ^ ml) (D * logScale N ^ mD) ∧
      pth_excess_coef N Cf (Cl * logScale N ^ ml) (D * logScale N ^ mD) * (Λ + Λ ^ 2) ≤
        B * logScale N ^ m := by
  let G := 1 + Real.exp (max 1 Cf)
  let A := 4000000 + 4000 * (1 + |Cl|) ^ 2 + 128 * Cf * G + 16 * G * D
  let A' := 1 + |C₁| + C₁ ^ 2
  let k := 2 + 2 * ml + mD
  have hG : 0 < G := by unfold G; positivity
  have hA : 0 < A := by unfold A; positivity
  have hA' : 0 < A' := by unfold A'; positivity
  refine ⟨A * A', mul_pos hA hA', k + 2 * m₂, ?_⟩
  intro N hn hl hΛ Λ
  let l := logScale N
  have hl₁ : 1 ≤ l := st_logScale_one hn
  have hl₀ : 0 ≤ l := zero_le_one.trans hl₁
  have hpow {a b : ℕ} (h : a ≤ b) : l ^ a ≤ l ^ b := pow_le_pow_right₀ hl₁ h
  have hone : 1 ≤ l ^ k := one_le_pow₀ hl₁
  let X := pth_excess_coef N Cf (Cl * l ^ ml) (D * l ^ mD)
  have hX₀ : 0 ≤ X := by
    unfold X pth_excess_coef pth_excess_A
    change 0 ≤ 2 * (2000000 * l + 2000 * (1 + Cl * l ^ ml) ^ 2 + 64 * Cf * G) +
      16 * G * (D * l ^ mD) * l ^ 2
    positivity
  have hCl : 1 + Cl * l ^ ml ≤ (1 + |Cl|) * l ^ ml := by
    have h₁ : 1 ≤ l ^ ml := one_le_pow₀ hl₁
    have h₂ := mul_le_mul_of_nonneg_right (le_abs_self Cl) (pow_nonneg hl₀ ml)
    linarith
  have hsquare : (1 + Cl * l ^ ml) ^ 2 ≤ (1 + |Cl|) ^ 2 * l ^ k := calc
    _ ≤ ((1 + |Cl|) * l ^ ml) ^ 2 := pow_le_pow_left₀ (by linarith : 0 ≤ 1 + Cl * l ^ ml) hCl 2
    _ = (1 + |Cl|) ^ 2 * l ^ (2 * ml) := by rw [mul_pow, pow_mul, pow_right_comm l ml 2]
    _ ≤ _ := mul_le_mul_of_nonneg_left (hpow (by omega)) (sq_nonneg _)
  have hX : X ≤ A * l ^ k := by
    unfold X pth_excess_coef pth_excess_A A
    change 2 * (2000000 * l + 2000 * (1 + Cl * l ^ ml) ^ 2 + 64 * Cf * G) +
      16 * G * (D * l ^ mD) * l ^ 2 ≤
      (4000000 + 4000 * (1 + |Cl|) ^ 2 + 128 * Cf * G + 16 * G * D) * l ^ k
    have hlin : l ≤ l ^ k := by simpa using (hpow (show 1 ≤ k by omega))
    have hD : l ^ mD * l ^ 2 ≤ l ^ k := by rw [← pow_add]; exact hpow (by omega)
    linarith only [mul_le_mul_of_nonneg_left hlin (show (0 : ℝ) ≤ 4000000 by norm_num),
      mul_le_mul_of_nonneg_left hsquare (show (0 : ℝ) ≤ 4000 by norm_num),
      mul_le_mul_of_nonneg_left hone (show 0 ≤ 128 * Cf * G by positivity),
      mul_le_mul_of_nonneg_left hD (show 0 ≤ 16 * G * D by positivity)]
  have hΛsum : Λ + Λ ^ 2 ≤ A' * l ^ (2 * m₂) := by
    have hΛ' : Λ ≤ |C₁| * l ^ (2 * m₂) :=
      (mul_le_mul_of_nonneg_right (le_abs_self C₁) (pow_nonneg hl₀ m₂)).trans
        (mul_le_mul_of_nonneg_left (hpow (by omega)) (abs_nonneg C₁))
    have hΛ₂ : Λ ^ 2 = C₁ ^ 2 * l ^ (2 * m₂) := by
      change (C₁ * l ^ m₂) ^ 2 = _
      rw [mul_pow, pow_mul, pow_right_comm l m₂ 2]
    unfold A'
    linarith only [hΛ', hΛ₂, pow_nonneg hl₀ (2 * m₂)]
  refine ⟨hX₀, ?_⟩
  change X * (Λ + Λ ^ 2) ≤ (A * A') * l ^ (k + 2 * m₂)
  calc
    _ ≤ (A * l ^ k) * (A' * l ^ (2 * m₂)) :=
      mul_le_mul hX hΛsum (by positivity) (by positivity)
    _ = _ := by rw [pow_add]; ring

end ChaosF.Proofs
