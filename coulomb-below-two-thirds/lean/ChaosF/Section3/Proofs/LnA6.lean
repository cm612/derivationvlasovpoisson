module

public import ChaosF.Section3.Proofs.LnA

/-! # Part F, Section 3: the force bound of the line brief (A6), pure facts

`F(r) = ε^(-2) coreProfile ζ (r/ε)` is the size of the softened core force.  Main result `la_force_radius`:
`F(d) ≤ 72 F(ℓ)` whenever `d ≤ ℓ ≤ 3 max(d, ε)`. -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF

lemma la_sigma_pos : (0 : ℝ) < 1 - sigmaStar := by
  unfold sigmaStar eta; norm_num

lemma la_pr_small {ζ : ℝ → ℝ} (hζ : Cutoff ζ) {t : ℝ} (ht : 0 < t) (h : t ≤ 3 / 4) :
    coreProfile ζ t = t ^ (1 - sigmaStar) := by
  unfold coreProfile
  rw [hζ.one_of_le t ht.le h]
  ring

lemma la_pr_big {ζ : ℝ → ℝ} (hζ : Cutoff ζ) {t : ℝ} (h : 1 ≤ t) :
    coreProfile ζ t = t ^ (-2 : ℝ) := by
  unfold coreProfile
  rw [hζ.zero_of_ge t h]
  ring

lemma la_pr_nonneg {ζ : ℝ → ℝ} (hζ : Cutoff ζ) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ coreProfile ζ t := by
  unfold coreProfile
  have h1 := hζ.mem_Icc t ht
  have hA : 0 ≤ t ^ (1 - sigmaStar) := Real.rpow_nonneg ht _
  have hB : 0 ≤ t ^ (-2 : ℝ) := Real.rpow_nonneg ht _
  have h0 : 0 ≤ ζ t := h1.1
  have h2 : 0 ≤ 1 - ζ t := by linarith [h1.2]
  positivity

/-- `t^(1-σ) ≤ profile t` on `(0,1]`. -/
lemma la_pr_ge_rpow {ζ : ℝ → ℝ} (hζ : Cutoff ζ) {t : ℝ} (ht : 0 < t) (h : t ≤ 1) :
    t ^ (1 - sigmaStar) ≤ coreProfile ζ t := by
  unfold coreProfile
  have h1 := hζ.mem_Icc t ht.le
  have hA : t ^ (1 - sigmaStar) ≤ 1 := Real.rpow_le_one ht.le h (by have := la_sigma_pos; linarith)
  have hB : 1 ≤ t ^ (-2 : ℝ) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos ht h (by norm_num)
  have h2 : 0 ≤ 1 - ζ t := by linarith [h1.2]
  nlinarith [h1.1]

/-- `profile t ≤ 16/9` for `t > 0`. -/
lemma la_pr_le {ζ : ℝ → ℝ} (hζ : Cutoff ζ) {t : ℝ} (ht : 0 < t) : coreProfile ζ t ≤ 16 / 9 := by
  rcases le_total t (3 / 4) with h | h
  · rw [la_pr_small hζ ht h]
    have : t ^ (1 - sigmaStar) ≤ 1 :=
      Real.rpow_le_one ht.le (by linarith) (by have := la_sigma_pos; linarith)
    linarith
  rcases le_total t 1 with h' | h'
  · unfold coreProfile
    have h1 := hζ.mem_Icc t ht.le
    have hA : t ^ (1 - sigmaStar) ≤ 1 :=
      Real.rpow_le_one ht.le h' (by have := la_sigma_pos; linarith)
    have hB : t ^ (-2 : ℝ) ≤ 16 / 9 := by
      rw [Real.rpow_neg ht.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      rw [inv_le_comm₀ (by positivity) (by norm_num)]
      nlinarith
    nlinarith [h1.1, h1.2]
  · rw [la_pr_big hζ h']
    rw [Real.rpow_neg ht.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have : 1 ≤ t := h'
    have : 0 < t ^ 2 := by positivity
    rw [inv_le_comm₀ (by positivity) (by norm_num)]
    nlinarith

/-- Core ratio bound: `profile t ≤ 72 profile T` for `0 < t ≤ T ≤ 3 max(t,1)`. -/
lemma la_pr_ratio {ζ : ℝ → ℝ} (hζ : Cutoff ζ) {t T : ℝ} (ht : 0 < t) (htT : t ≤ T)
    (hT : T ≤ 3 * max t 1) : coreProfile ζ t ≤ 72 * coreProfile ζ T := by
  have hT0 : 0 < T := lt_of_lt_of_le ht htT
  rcases le_total T 1 with hT1 | hT1
  · have hP := la_pr_ge_rpow hζ hT0 hT1
    have hQ : 0 ≤ T ^ (1 - sigmaStar) := Real.rpow_nonneg hT0.le _
    rcases le_total t (3 / 4) with ht34 | ht34
    · rw [la_pr_small hζ ht ht34]
      have : t ^ (1 - sigmaStar) ≤ T ^ (1 - sigmaStar) :=
        Real.rpow_le_rpow ht.le htT (by have := la_sigma_pos; linarith)
      linarith
    · have ht1 : t ≤ 1 := le_trans htT hT1
      have hmono : T ^ (1 : ℝ) ≤ T ^ (1 - sigmaStar) :=
        Real.rpow_le_rpow_of_exponent_ge hT0 hT1 (by unfold sigmaStar eta; norm_num)
      rw [Real.rpow_one] at hmono
      have := la_pr_le hζ ht
      linarith
  · have hPT := la_pr_big hζ hT1
    rw [hPT]
    rw [Real.rpow_neg hT0.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    rcases le_total t 1 with ht1 | ht1
    · have hmax : max t 1 = 1 := max_eq_right ht1
      rw [hmax] at hT
      have hT2 : T ^ 2 ≤ 9 := by nlinarith
      have hTpos : 0 < T ^ 2 := by positivity
      have hinv : 1 ≤ 9 * (T ^ 2)⁻¹ := by
        rw [← div_eq_mul_inv, le_div_iff₀ hTpos]
        linarith
      have := la_pr_le hζ ht
      linarith
    · have hmax : max t 1 = t := max_eq_left ht1
      rw [hmax] at hT
      have hPt := la_pr_big hζ ht1
      rw [hPt, Real.rpow_neg ht.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      have hT2 : T ^ 2 ≤ 9 * t ^ 2 := by nlinarith
      have hTpos : 0 < T ^ 2 := by positivity
      have htpos : 0 < t ^ 2 := by positivity
      have hq : 0 ≤ (T ^ 2)⁻¹ := by positivity
      have key : (t ^ 2)⁻¹ ≤ 9 * (T ^ 2)⁻¹ := by
        rw [show 9 * (T ^ 2)⁻¹ = 9 / T ^ 2 by ring, show (t ^ 2)⁻¹ = 1 / t ^ 2 by ring,
          div_le_div_iff₀ htpos hTpos]
        linarith
      linarith

/-- Softened force radius bound: `F(d) ≤ 72 F(ℓ)` for `0 < d ≤ ℓ ≤ 3 max(d, ε)`, where
`F(r) = ε^(-2) coreProfile ζ (r/ε)`. -/
theorem la_force_radius {ζ : ℝ → ℝ} (hζ : Cutoff ζ) {ε : ℝ} (hε : 0 < ε) {d ℓ : ℝ} (hd : 0 < d)
    (hdℓ : d ≤ ℓ) (hℓ : ℓ ≤ 3 * max d ε) :
    ε ^ (-2 : ℝ) * coreProfile ζ (d / ε) ≤ 72 * (ε ^ (-2 : ℝ) * coreProfile ζ (ℓ / ε)) := by
  have ht : 0 < d / ε := div_pos hd hε
  have htT : d / ε ≤ ℓ / ε := div_le_div_of_nonneg_right hdℓ hε.le
  have hT : ℓ / ε ≤ 3 * max (d / ε) 1 := by
    rcases le_total d ε with h | h
    · rw [max_eq_right h] at hℓ
      rw [max_eq_right (by rw [div_le_one hε]; exact h)]
      rw [div_le_iff₀ hε]
      linarith
    · rw [max_eq_left h] at hℓ
      rw [max_eq_left (by rw [le_div_iff₀ hε]; linarith)]
      rw [div_le_iff₀ hε]
      have : 3 * (d / ε) * ε = 3 * d := by field_simp
      linarith
  have h1 := la_pr_ratio hζ ht htT hT
  have hp : 0 < ε ^ (-2 : ℝ) := Real.rpow_pos_of_pos hε _
  nlinarith
