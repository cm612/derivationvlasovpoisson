module

public import ChaosF.Section9.Proofs.OmiRegularGain
public import ChaosF.Section7.Proofs.PthScales

/-! # Absorbing logarithmic losses in the regular-pair estimate -/

@[expose] public section

namespace ChaosF.Proofs

open S3 (sc eUm ehs)

lemma omi_regular_price_nonneg (N : ℕ) (β : ℝ) : 0 ≤ omi_regular_price N β := by
  unfold omi_regular_price charge coreRadius sc scH powScale
  positivity

theorem omi_regular_absorb (D C T d : ℝ) (hD : 0<D) (hC : 0<C) (hT : 0<T) (hd : 0<d)
    (m k : ℕ) :
    ∃ c : ℝ, 0<c ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀, 2 ≤ N → ∀ β : ℝ, BetaRange β →
      ∀ P W : ℝ, P ≤ C * logScale N ^ m * (likelihoodScale N * (1/scH N + 1/hc' N)) →
        W ≤ (4*T+2) * (N:ℝ)^(-d) * likelihoodScale N →
        4 * (D * logScale N ^ k)^3 * (P * omi_regular_price N β + W) ≤
          (N:ℝ)^(-c)*likelihoodScale N := by
  let γ : ℝ := 60 * eta
  let c := min (γ/2) (d/2)
  have hγ : 0 < γ := by norm_num [γ, eta]
  have hc : 0 < c := lt_min (half_pos hγ) (half_pos hd)
  have hγc : 0 < γ-c := by linarith only [hγ, min_le_left (γ/2) (d/2)]
  have hdc : 0 < d-c := by linarith only [hd, min_le_right (γ/2) (d/2)]
  obtain ⟨N₁, h₁⟩ := pth_log_small (48*D^3*C) (γ-c) (k*3+m) hγc
  obtain ⟨N₂, h₂⟩ := pth_log_small (4*D^3*(4*T+2)) (d-c) (k*3) hdc
  refine ⟨c, hc, max N₁ N₂, ?_⟩
  intro N hn hN β hβ P W hP hW
  let L := logScale N
  let p := likelihoodScale N
  let A := 4 * (D * L^k)^3
  have hN₀ : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hL₀ : 0 ≤ L := by
    have hn₁ : (2 : ℝ) ≤ N := by exact_mod_cast hN
    exact Real.log_nonneg (by linarith only [hn₁])
  have hp : 0 ≤ p := Real.rpow_nonneg (Nat.cast_nonneg N) _
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  have hgain := omi_regular_gain hN hβ
  have hprice : P * omi_regular_price N β ≤ C * L^m * p * (12 * powScale (-60) N) := by
    calc
      _ ≤ (C * L^m * (p * (1/scH N + 1/hc' N))) * omi_regular_price N β :=
        mul_le_mul_of_nonneg_right hP (omi_regular_price_nonneg N β)
      _ = C * L^m * p * ((1/scH N + 1/hc' N) * omi_regular_price N β) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hgain (by positivity)
  have hhalf (B e : ℝ) (j : ℕ) (hB : B * L^j / (N : ℝ)^(e-c) ≤ 1/2) :
      B * L^j * (N : ℝ)^(-e) ≤ (1/2) * (N : ℝ)^(-c) := by
    refine ((by
      rw [div_eq_mul_inv, ← Real.rpow_neg hN₀.le, mul_assoc, ← Real.rpow_add hN₀]
      ring_nf : (B * L^j / (N : ℝ)^(e-c)) * (N : ℝ)^(-c) = B * L^j * (N : ℝ)^(-e))
      ▸ mul_le_mul_of_nonneg_right hB (Real.rpow_nonneg hN₀.le _))
  have hpow : powScale (-60) N = (N:ℝ)^(-γ) := by norm_num [powScale, γ]
  have hfirst : A * (P * omi_regular_price N β) ≤ (1/2) * ((N:ℝ)^(-c)*p) := by
    calc
      _ ≤ A * (C * L^m * p * (12 * powScale (-60) N)) := mul_le_mul_of_nonneg_left hprice hA
      _ = (48*D^3*C * L^(k*3+m) * (N:ℝ)^(-γ))*p := by
        rw [hpow]
        dsimp only [A]
        rw [mul_pow, ← pow_mul, pow_add]
        ring
      _ ≤ _ := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right
          (hhalf (48*D^3*C) γ (k*3+m) (h₁ N (by omega))) hp
  have hsecond : A * W ≤ (1/2) * ((N:ℝ)^(-c)*p) := by
    calc
      _ ≤ A * ((4*T+2) * (N:ℝ)^(-d) * p) := mul_le_mul_of_nonneg_left hW hA
      _ = (4*D^3*(4*T+2) * L^(k*3) * (N:ℝ)^(-d))*p := by
        dsimp only [A]
        rw [mul_pow, ← pow_mul]
        ring
      _ ≤ _ := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right
          (hhalf (4*D^3*(4*T+2)) d (k*3) (h₂ N (by omega))) hp
  change A * (P * omi_regular_price N β + W) ≤ _
  rw [mul_add]
  linarith only [hfirst, hsecond]

end ChaosF.Proofs
