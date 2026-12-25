module

public import ChaosF.Section3.Proofs.LnT

/-! # Part F, Section 3: the pointwise three-particle bound of the mixing estimate (step 1 of `la_mix`)

`μ(r) = ε/(ε+r)`.  For distinct `a, b, c` (`a = x_i`, `b = x_l`, `c = x_j`):
`μ(|a-c|) F(a-b) ≤ 144 (p(a,b,c) + p(b,c,a) + p(a,c,b)) + [bad]`, where the bad term is present only
when `|a-b| < ε < |a-c|`.  Main results `la_tri_F`, `la_tri_big`, `la_mix_pt`. -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF

/-- The mixing weight `μ(r) = ε/(ε+r)`. -/
noncomputable def la_mu (ε r : ℝ) : ℝ := ε / (ε + r)

lemma la_mu_nonneg {ε : ℝ} (hε : 0 < ε) {r : ℝ} (hr : 0 ≤ r) : 0 ≤ la_mu ε r := by
  unfold la_mu; exact div_nonneg hε.le (by linarith)

lemma la_mu_le_one {ε : ℝ} (hε : 0 < ε) {r : ℝ} (hr : 0 ≤ r) : la_mu ε r ≤ 1 := by
  unfold la_mu; rw [div_le_one (by linarith)]; linarith

lemma la_tri_ineq (a b c : Pos) : ‖b - c‖ ≤ ‖a - b‖ + ‖a - c‖ := by
  calc ‖b - c‖ = ‖(b - a) + (a - c)‖ := by congr 1; abel
    _ ≤ ‖b - a‖ + ‖a - c‖ := norm_add_le _ _
    _ = ‖a - b‖ + ‖a - c‖ := by rw [norm_sub_rev b a]

/-- `F = q/|v|²` for `|v| ≥ ε`. -/
lemma la_F_big {ζ : ℝ → ℝ} (hζ : Cutoff ζ) {q ε : ℝ} (hε : 0 < ε) {v : Pos} (hv : ε ≤ ‖v‖) :
    la_F ζ q ε v = q / ‖v‖ ^ 2 := by
  have hv0 : v ≠ 0 := by
    intro h; rw [h, norm_zero] at hv; linarith
  have hr : 0 < ‖v‖ := norm_pos_iff.mpr hv0
  have hge : 1 ≤ ‖v‖ / ε := (one_le_div hε).2 hv
  have h1 : ∀ a : ℝ, 0 ≤ a → a ^ (-2 : ℝ) = (a ^ 2)⁻¹ := fun a ha => by
    rw [Real.rpow_neg ha, Real.rpow_two]
  unfold la_F
  rw [la_norm_coreForce hζ hε hv0, la_pr_big hζ hge, h1 ε hε.le, h1 (‖v‖ / ε) (by positivity)]
  field_simp

/-- Lemma A: a triangle with the two other sides at most `3 max(|a-b|, ε)`. -/
lemma la_tri_F {ζ : ℝ → ℝ} (hζ : Cutoff ζ) {q ε : ℝ} (hq : 0 ≤ q) (hε : 0 < ε) {a b c : Pos}
    (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
    (h1 : ‖a - c‖ ≤ 3 * max ‖a - b‖ ε) (h2 : ‖b - c‖ ≤ 3 * max ‖a - b‖ ε) :
    la_F ζ q ε (a - b) ≤ 144 * (la_p ζ q ε a b c + la_p ζ q ε b c a + la_p ζ q ε a c b) := by
  have P1 := la_p_nonneg (ζ := ζ) hq hε hab hac hbc
  have P2 := la_p_nonneg (ζ := ζ) hq hε hbc hab.symm hac.symm
  have P3 := la_p_nonneg (ζ := ζ) hq hε hac hab hbc.symm
  have hab0 : a - b ≠ 0 := sub_ne_zero.2 hab
  have hF := la_F_nonneg (ζ := ζ) (ε := ε) hq (a - b)
  by_cases hA : ‖a - c‖ ≤ ‖a - b‖ ∧ ‖b - c‖ ≤ ‖a - b‖
  · have := la_side (ζ := ζ) hε hq hab hac hbc hA.1 hA.2
    linarith
  · rcases le_total ‖a - c‖ ‖b - c‖ with hcb | hcb
    · have hw : ‖a - b‖ ≤ ‖b - c‖ := by
        by_contra h; push Not at h; exact hA ⟨by linarith, by linarith⟩
      have hF2 := la_F_le hζ hq hε hab0 hw h2
      have hs := la_side (ζ := ζ) hε hq hbc hab.symm hac.symm
        (by rw [norm_sub_rev b a]; exact hw) (by rw [norm_sub_rev c a]; exact hcb)
      linarith
    · have hw : ‖a - b‖ ≤ ‖a - c‖ := by
        by_contra h; push Not at h; exact hA ⟨by linarith, by linarith⟩
      have hF2 := la_F_le hζ hq hε hab0 hw h1
      have hs := la_side (ζ := ζ) hε hq hac hab hbc.symm hw
        (by rw [norm_sub_rev c b]; exact hcb)
      linarith

/-- Lemma B: all three sides in `[·, 4R]`, two sides at least `ε`: `q/R² ≤ 32 Σ p`. -/
lemma la_tri_big {ζ : ℝ → ℝ} (hζ : Cutoff ζ) {q ε R : ℝ} (hq : 0 ≤ q) (hε : 0 < ε) {a b c : Pos}
    (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
    (hA : ε ≤ ‖a - b‖) (hC : ε ≤ ‖a - c‖)
    (h1 : ‖a - b‖ ≤ 4 * R) (h2 : ‖a - c‖ ≤ 4 * R) (h3 : ‖b - c‖ ≤ 4 * R) :
    q / R ^ 2 ≤ 32 * (la_p ζ q ε a b c + la_p ζ q ε b c a + la_p ζ q ε a c b) := by
  have P1 := la_p_nonneg (ζ := ζ) hq hε hab hac hbc
  have P2 := la_p_nonneg (ζ := ζ) hq hε hbc hab.symm hac.symm
  have P3 := la_p_nonneg (ζ := ζ) hq hε hac hab hbc.symm
  have key : ∀ s : ℝ, ε ≤ s → s ≤ 4 * R → q / R ^ 2 ≤ 16 * (q / s ^ 2) := by
    intro s hs1 hs2
    have hR : 0 < R := by linarith
    have hs0 : 0 < s := by linarith
    rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_nonneg hq (by nlinarith : (0:ℝ) ≤ 16 * R ^ 2 - s ^ 2)]
  have L1 : ‖a - c‖ ≤ ‖a - b‖ → ‖b - c‖ ≤ ‖a - b‖ → q / R ^ 2 ≤ 32 * (la_p ζ q ε a b c
      + la_p ζ q ε b c a + la_p ζ q ε a c b) := by
    intro h1' h2'
    have hF := la_side (ζ := ζ) hε hq hab hac hbc h1' h2'
    rw [la_F_big hζ hε hA] at hF
    have hk := key (‖a - b‖) hA h1
    linarith
  have L2 : ‖a - b‖ ≤ ‖a - c‖ → ‖b - c‖ ≤ ‖a - c‖ → q / R ^ 2 ≤ 32 * (la_p ζ q ε a b c
      + la_p ζ q ε b c a + la_p ζ q ε a c b) := by
    intro h1' h2'
    have hF := la_side (ζ := ζ) hε hq hac hab hbc.symm h1' (by rw [norm_sub_rev c b]; exact h2')
    rw [la_F_big hζ hε hC] at hF
    have hk := key (‖a - c‖) hC h2
    linarith
  have L3 : ‖a - b‖ ≤ ‖b - c‖ → ‖a - c‖ ≤ ‖b - c‖ → q / R ^ 2 ≤ 32 * (la_p ζ q ε a b c
      + la_p ζ q ε b c a + la_p ζ q ε a c b) := by
    intro h1' h2'
    have hF := la_side (ζ := ζ) hε hq hbc hab.symm hac.symm
      (by rw [norm_sub_rev b a]; exact h1') (by rw [norm_sub_rev c a]; exact h2')
    rw [la_F_big hζ hε (le_trans hA h1')] at hF
    have hk := key (‖b - c‖) (le_trans hA h1') h3
    linarith
  rcases le_total ‖a - c‖ ‖a - b‖ with x | x <;> rcases le_total ‖b - c‖ ‖a - b‖ with y | y <;>
    rcases le_total ‖b - c‖ ‖a - c‖ with z | z <;>
    first
    | exact L1 (by linarith) (by linarith)
    | exact L2 (by linarith) (by linarith)
    | exact L3 (by linarith) (by linarith)

/-- Step 1 (pointwise): for distinct `a = x_i`, `b = x_l`, `c = x_j`,
`μ(|a-c|) F(a-b) ≤ 144 (p(a,b,c)+p(b,c,a)+p(a,c,b)) + [|a-b| < ε < |a-c|] μ(|a-c|) F(a-b)`. -/
theorem la_mix_pt {ζ : ℝ → ℝ} (hζ : Cutoff ζ) {q ε : ℝ} (hq : 0 ≤ q) (hε : 0 < ε) {a b c : Pos}
    (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
    la_mu ε ‖a - c‖ * la_F ζ q ε (a - b) ≤
      144 * (la_p ζ q ε a b c + la_p ζ q ε b c a + la_p ζ q ε a c b)
      + (if ‖a - b‖ < ε ∧ ε < ‖a - c‖ then la_mu ε ‖a - c‖ * la_F ζ q ε (a - b) else 0) := by
  have P1 := la_p_nonneg (ζ := ζ) hq hε hab hac hbc
  have P2 := la_p_nonneg (ζ := ζ) hq hε hbc hab.symm hac.symm
  have P3 := la_p_nonneg (ζ := ζ) hq hε hac hab hbc.symm
  have hF := la_F_nonneg (ζ := ζ) (ε := ε) hq (a - b)
  have hmu := la_mu_nonneg hε (norm_nonneg (a - c))
  have hmu1 := la_mu_le_one hε (norm_nonneg (a - c))
  have hmuF : la_mu ε ‖a - c‖ * la_F ζ q ε (a - b) ≤ la_F ζ q ε (a - b) :=
    mul_le_of_le_one_left hF hmu1
  have hI0 : 0 ≤ (if ‖a - b‖ < ε ∧ ε < ‖a - c‖ then la_mu ε ‖a - c‖ * la_F ζ q ε (a - b) else 0) := by
    split_ifs
    · exact mul_nonneg hmu hF
    · exact le_rfl
  have hab0 : a - b ≠ 0 := sub_ne_zero.2 hab
  have hac0 : a - c ≠ 0 := sub_ne_zero.2 hac
  have hbc0 : b - c ≠ 0 := sub_ne_zero.2 hbc
  have hT := la_tri_ineq a b c
  by_cases hA : ‖a - c‖ ≤ 2 * ‖a - b‖
  · have h1' : ‖a - c‖ ≤ 3 * max ‖a - b‖ ε := by
      have := le_max_left ‖a - b‖ ε; linarith [norm_nonneg (a - b)]
    have h2' : ‖b - c‖ ≤ 3 * max ‖a - b‖ ε := by
      have := le_max_left ‖a - b‖ ε; linarith [norm_nonneg (a - b)]
    have T := la_tri_F hζ hq hε hab hbc hac h1' h2'
    linarith
  · by_cases hB : ε ≤ ‖a - b‖
    · have hcl := la_inner_lower hε hac0 hbc0
      have e : a - c - (b - c) = a - b := by abel
      rw [e] at hcl
      have hpa : la_p ζ q ε a b c = la_F ζ q ε (a - b) *
          (inner ℝ (la_T ε (a - c) - la_T ε (b - c)) (a - b) / ‖a - b‖) := rfl
      have hr1 : 0 < ‖a - b‖ := norm_pos_iff.mpr hab0
      have hs0 : 0 < ε + ‖a - c‖ := by linarith [norm_nonneg (a - c)]
      have ht0 : 0 < ε + ‖a - c‖ + ‖b - c‖ := by linarith [norm_nonneg (a - c), norm_nonneg (b - c)]
      set I := inner ℝ (la_T ε (a - c) - la_T ε (b - c)) (a - b) with hI
      set t := ε + ‖a - c‖ + ‖b - c‖ with ht
      set s := ε + ‖a - c‖ with hs
      have A1 : ‖a - b‖ ^ 2 ≤ I * t := by
        rw [div_le_iff₀ ht0] at hcl; linarith
      have A2 : ε * t ≤ 3 * s * ‖a - b‖ := by
        rw [ht, hs]; nlinarith [norm_nonneg (a - c), norm_nonneg (b - c)]
      have A3 : ε * ‖a - b‖ * t ≤ 3 * s * I * t := by
        nlinarith [mul_le_mul_of_nonneg_left A2 hr1.le, mul_le_mul_of_nonneg_left A1 (by positivity : (0:ℝ) ≤ 3 * s)]
      have A4 : ε * ‖a - b‖ ≤ 3 * s * I := le_of_mul_le_mul_right A3 ht0
      have hmain : la_mu ε ‖a - c‖ * la_F ζ q ε (a - b) ≤ 3 * (la_F ζ q ε (a - b) * (I / ‖a - b‖)) := by
        unfold la_mu
        rw [← hs]
        rw [show 3 * (la_F ζ q ε (a - b) * (I / ‖a - b‖)) = (3 * la_F ζ q ε (a - b) * I) / ‖a - b‖ by
          ring]
        rw [div_mul_eq_mul_div, div_le_div_iff₀ hs0 hr1]
        nlinarith [mul_le_mul_of_nonneg_left A4 hF]
      rw [if_neg (fun h => absurd h.1 (not_lt.2 hB))]
      rw [← hpa] at hmain
      linarith
    · by_cases hC : ‖a - c‖ ≤ ε
      · have h1' : ‖a - c‖ ≤ 3 * max ‖a - b‖ ε := by
          have := le_max_right ‖a - b‖ ε; linarith
        have h2' : ‖b - c‖ ≤ 3 * max ‖a - b‖ ε := by
          have := le_max_right ‖a - b‖ ε; linarith
        have T := la_tri_F hζ hq hε hab hbc hac h1' h2'
        rw [if_neg (fun h => absurd h.2 (not_lt.2 hC))]
        linarith
      · rw [if_pos ⟨not_le.1 hB, not_le.1 hC⟩]
        linarith

end ChaosF.Proofs

end
