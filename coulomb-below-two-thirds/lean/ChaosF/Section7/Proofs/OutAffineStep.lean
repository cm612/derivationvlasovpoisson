module

public import ChaosF.Section7.Proofs.OutAffineProfile
public import ChaosF.Section7.Proofs.OutAffineHigh
public import ChaosF.Section7.Proofs.OutAffineJoin
public import ChaosF.Section7.Proofs.OutAffineRecurse

/-! # Combine the separated systems and the central chord -/

@[expose] public section

namespace ChaosF.Proofs

open Set

lemma out_affine_cost {C C' M : ℝ} {m n : ℕ} (hM : 3 ≤ M)
    (hb : 1 + 12 * (out_affine_steps n : ℝ) * C ≤ C') :
    1 + 12 * Real.log M * out_affine_steps n * (C * Real.log M ^ m) ≤
      C' * Real.log M ^ (m + 1) := by
  have hl : 1 ≤ Real.log M := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    linarith [Real.exp_one_lt_d9]
  have h := one_le_pow₀ hl (n := m + 1)
  calc
    _ ≤ (1 + 12 * (out_affine_steps n : ℝ) * C) * Real.log M ^ (m + 1) := by
      rw [pow_succ] at h ⊢
      linarith
    _ ≤ _ := mul_le_mul_of_nonneg_right hb (zero_le_one.trans h)

theorem out_affine_step {n m : ℕ} {CK C₀ C c C' c' : ℝ} (hK : 0 < CK)
    (h₀ : 0 < C₀) (hC : 0 < C)
    (hC' : C ≤ C') (hr : 6 * (4 * ((n : ℝ) + C₀ + 1)) ≤ C')
    (hb : 1 + 12 * (out_affine_steps n : ℝ) * C ≤ C')
    (hc : c' ≤ c) (hsmall : ((n : ℝ)^2 * CK) * c' ≤ 1)
    (ih : ∀ k < n, out_affine_Solve k m CK (C₀ + 1) C c) :
    out_affine_Solve n (m+1) CK C₀ C' c' := by
  intro K q d h M a b X V F hs hq i
  have hd := hs.hd
  have hn : 0 < n := Nat.zero_lt_of_lt i.isLt
  let D := 4 * ((n : ℝ) + C₀ + 1) * d
  have hn0 := Nat.cast_nonneg (α := ℝ) n
  have h1 : 2 * d ≤ D := by
    apply mul_le_mul_of_nonneg_right _ hd.le
    linarith
  have h2 : 4 * (C₀ * d) ≤ D := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith) hd.le
  have h3 : 4 * ((n : ℝ) + 1) * d ≤ D :=
    mul_le_mul_of_nonneg_right (by linarith) hd.le
  obtain ⟨y, w, p, f, hp, hf, hconv, hu, hlo, hhi⟩ := out_affine_profile hs hn h₀ h1 h2
  obtain ⟨I, hi, hsep, hcov⟩ := out_affine_high X p f hd h3 hs.hab hs.hM hp hf hconv hu hhi
  have hlo' := out_affine_low (fun t => X t i) (fun t => V t i) hs.hab
    (show 0 ≤ D by linarith) (fun t ht => (hs.deriv i t ht).1)
    (fun t ht => (hs.deriv i t ht).2.continuousWithinAt) y w f hf hconv
    (fun t ht hft => hlo t ht hft i)
  have hlog := Real.log_pos (show 1 < M by linarith [hs.hM])
  have hD : 6 * D ≤ C' * d := by
    unfold D
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hr hd.le
  refine out_affine_join _ _ f (by positivity : 0 ≤ C * Real.log M ^ m) hD
    (mul_le_mul_of_nonneg_right hC' hd.le) (out_affine_cost hs.hM hb) hlo' I hi hcov ?_
  intro z hz
  obtain ⟨hal, hlr, hrb, hsplit⟩ := hsep z hz
  have hscale : ((n : ℝ)^2 * CK) * (q*h^2) ≤ d^3 := by
    calc
      _ ≤ ((n : ℝ)^2 * CK) * (c' * d^3) :=
        mul_le_mul_of_nonneg_left hq (by positivity)
      _ ≤ _ := by
        rw [← mul_assoc]
        exact mul_le_of_le_one_left (by positivity) hsmall
  exact ⟨hal, hrb, out_affine_recurse hs hK hscale
    (hq.trans (mul_le_mul_of_nonneg_right hc (by positivity))) ih hal hlr hrb hsplit i⟩

end ChaosF.Proofs
