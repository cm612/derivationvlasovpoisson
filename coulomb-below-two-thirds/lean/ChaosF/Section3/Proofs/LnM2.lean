module

public import ChaosF.Section3.Proofs.LnM1

/-! # Part F, Section 3: step 2 of `la_mix_sum` (the row bound)

For a fixed label `i`, the bad part of `la_mix_pt` (pairs with `|x_i - x_l| < ε < |x_i - x_j|`) is
split into dyadic shells `2^n ε < |x_i - x_j| ≤ 2^(n+1) ε`, `n < n₀`.  On a shell, `μ ≤ ε/R`, and
AM-GM gives `(ε/R) a φ ≤ ½ q a²/R² + ½ ε² φ²/q` (`a` the count of the shell, `φ` the near mass).
The count is controlled by `la_qR_le` (diagonal) and `la_tri_big` (off-diagonal); the near mass by
`la_F_le_eps` and `la_tri_F`.  Main result `la_row_bd`. -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF

variable {ι : Type*} [DecidableEq ι]

/-- `S3(a,b,c) = p(a,b;c) + p(b,c;a) + p(a,c;b)` at the points `x a, x b, x c`. -/
noncomputable def la_S3 (ζ : ℝ → ℝ) (q ε : ℝ) (x : ι → Pos) (a b c : ι) : ℝ :=
  la_p ζ q ε (x a) (x b) (x c) + la_p ζ q ε (x b) (x c) (x a) + la_p ζ q ε (x a) (x c) (x b)

lemma la_S3_nonneg {ζ : ℝ → ℝ} {q ε : ℝ} (hq : 0 ≤ q) (hε : 0 < ε) {x : ι → Pos} {a b c : ι}
    (hab : x a ≠ x b) (hac : x a ≠ x c) (hbc : x b ≠ x c) : 0 ≤ la_S3 ζ q ε x a b c := by
  unfold la_S3
  have h1 := la_p_nonneg (ζ := ζ) hq hε hab hac hbc
  have h2 := la_p_nonneg (ζ := ζ) hq hε hbc hab.symm hac.symm
  have h3 := la_p_nonneg (ζ := ζ) hq hε hac hab hbc.symm
  linarith

lemma la_amgm2 {q R ε a φ : ℝ} (hq : 0 < q) (hR : 0 < R) :
    ε / R * a * φ ≤ 1 / 2 * (q * a ^ 2 / R ^ 2) + 1 / 2 * (ε ^ 2 * φ ^ 2 / q) := by
  have hq0 : q ≠ 0 := hq.ne'
  have hR0 : R ≠ 0 := hR.ne'
  have h : 0 ≤ (q * a / R - ε * φ) ^ 2 / (2 * q) := div_nonneg (sq_nonneg _) (by linarith)
  have e : (q * a / R - ε * φ) ^ 2 / (2 * q)
      = 1 / 2 * (q * a ^ 2 / R ^ 2) + 1 / 2 * (ε ^ 2 * φ ^ 2 / q) - ε / R * a * φ := by
    field_simp
    ring
  linarith

lemma la_F_le_eps {ζ : ℝ → ℝ} (hζ : Cutoff ζ) {q ε : ℝ} (hq : 0 ≤ q) (hε : 0 < ε) (v : Pos) :
    la_F ζ q ε v ≤ 8 * q / ε ^ 2 := by
  refine (la_F_soft hζ hq hε v).trans ?_
  apply div_le_div_of_nonneg_left (by linarith) (pow_pos hε 2)
  nlinarith [norm_nonneg v]

lemma la_qR_le {ζ : ℝ → ℝ} (hζ : Cutoff ζ) {q ε R : ℝ} (hq : 0 ≤ q) (hε : 0 < ε) (hR : ε ≤ R)
    {v : Pos} (h1 : R < ‖v‖) (h2 : ‖v‖ ≤ 2 * R) :
    q / R ^ 2 ≤ 4 * la_F ζ q ε v := by
  have hR0 : 0 < R := lt_of_lt_of_le hε hR
  have hv : ε ≤ ‖v‖ := by linarith
  rw [la_F_big hζ hε hv]
  have hpos : 0 < ‖v‖ ^ 2 := by nlinarith
  have hle : ‖v‖ ^ 2 ≤ 4 * R ^ 2 := by nlinarith [norm_nonneg v]
  have e : q / R ^ 2 = 4 * (q / (4 * R ^ 2)) := by
    field_simp <;> ring
  have := div_le_div_of_nonneg_left hq hpos hle
  linarith

lemma la_shell_cover (n₀ : ℕ) {r ε : ℝ} (hε : 0 < ε) (h1 : ε < r) (h2 : r ≤ 2 ^ n₀ * ε) :
    ∃ n ∈ Finset.range n₀, 2 ^ n * ε < r ∧ r ≤ 2 * (2 ^ n * ε) := by
  induction n₀ with
  | zero => simp at h2; linarith
  | succ k ih =>
    by_cases h : r ≤ 2 ^ k * ε
    · obtain ⟨n, hn, h'⟩ := ih h
      exact ⟨n, Finset.mem_range.2 (by have := Finset.mem_range.1 hn; omega), h'⟩
    · refine ⟨k, Finset.mem_range.2 (Nat.lt_succ_self k), not_le.1 h, ?_⟩
      have e : (2:ℝ) ^ (k + 1) * ε = 2 * (2 ^ k * ε) := by ring
      linarith

/-- Pointwise bound for the far (shell) pairs: `q/R² [j∈J][j'∈J] ≤ 4F_ij [j=j'] + 32 S3(i,j,j')`. -/
lemma la_shell_pt {ζ : ℝ → ℝ} (hζ : Cutoff ζ) {q ε R : ℝ} (hq : 0 < q) (hε : 0 < ε) (hR : ε ≤ R)
    {S : Finset ι} {x : ι → Pos} (hinj : ∀ a ∈ S, ∀ b ∈ S, x a = x b → a = b)
    {i j j' : ι} (hi : i ∈ S) (hj : j ∈ S) (hj' : j' ∈ S) :
    q / R ^ 2 * ((if i ≠ j ∧ R < ‖x i - x j‖ ∧ ‖x i - x j‖ ≤ 2 * R then (1:ℝ) else 0) *
        (if i ≠ j' ∧ R < ‖x i - x j'‖ ∧ ‖x i - x j'‖ ≤ 2 * R then (1:ℝ) else 0))
      ≤ (if j = j' then 4 * (if i ≠ j then la_F ζ q ε (x i - x j) else 0) else 0)
        + 32 * (if i ≠ j ∧ i ≠ j' ∧ j ≠ j' then la_S3 ζ q ε x i j j' else 0) := by
  have hq0 : 0 ≤ q := hq.le
  have hR0 : 0 < R := lt_of_lt_of_le hε hR
  by_cases hjj : j = j'
  · subst hjj
    by_cases hJ : i ≠ j ∧ R < ‖x i - x j‖ ∧ ‖x i - x j‖ ≤ 2 * R
    · have h4 := la_qR_le hζ hq0 hε hR hJ.2.1 hJ.2.2
      have e2 : (if i ≠ j ∧ i ≠ j ∧ j ≠ j then la_S3 ζ q ε x i j j else 0) = 0 :=
        if_neg (fun h => h.2.2 rfl)
      rw [if_pos rfl, if_pos hJ.1, e2, if_pos hJ]
      linarith
    · rw [if_neg hJ]
      have e2 : (if i ≠ j ∧ i ≠ j ∧ j ≠ j then la_S3 ζ q ε x i j j else 0) = 0 :=
        if_neg (fun h => h.2.2 rfl)
      have : 0 ≤ (if i ≠ j then la_F ζ q ε (x i - x j) else 0) := by
        split_ifs
        · exact la_F_nonneg hq0 _
        · exact le_rfl
      rw [if_pos rfl, e2]
      nlinarith
  · have hRHS : 0 ≤ (if j = j' then 4 * (if i ≠ j then la_F ζ q ε (x i - x j) else 0) else 0)
        + 32 * (if i ≠ j ∧ i ≠ j' ∧ j ≠ j' then la_S3 ζ q ε x i j j' else 0) := by
      rw [if_neg hjj, zero_add]
      split_ifs with hg
      · exact mul_nonneg (by norm_num)
          (la_S3_nonneg hq0 hε (fun h => hg.1 (hinj i hi j hj h))
            (fun h => hg.2.1 (hinj i hi j' hj' h)) (fun h => hg.2.2 (hinj j hj j' hj' h)))
      · norm_num
    by_cases hJ : i ≠ j ∧ R < ‖x i - x j‖ ∧ ‖x i - x j‖ ≤ 2 * R
    · by_cases hJ' : i ≠ j' ∧ R < ‖x i - x j'‖ ∧ ‖x i - x j'‖ ≤ 2 * R
      · have hab : x i ≠ x j := fun h => hJ.1 (hinj i hi j hj h)
        have hbc : x j ≠ x j' := fun h => hjj (hinj j hj j' hj' h)
        have hac : x i ≠ x j' := fun h => hJ'.1 (hinj i hi j' hj' h)
        have hA : ε ≤ ‖x i - x j‖ := by linarith [hJ.2.1]
        have hC : ε ≤ ‖x i - x j'‖ := by linarith [hJ'.2.1]
        have h1 : ‖x i - x j‖ ≤ 4 * R := by linarith [hJ.2.2]
        have h2 : ‖x i - x j'‖ ≤ 4 * R := by linarith [hJ'.2.2]
        have h3 : ‖x j - x j'‖ ≤ 4 * R :=
          le_trans (la_tri_ineq (x i) (x j) (x j')) (by linarith [hJ.2.2, hJ'.2.2])
        have hT := la_tri_big hζ hq0 hε hab hbc hac hA hC h1 h2 h3
        have e : (if i ≠ j ∧ i ≠ j' ∧ j ≠ j' then la_S3 ζ q ε x i j j' else 0)
            = la_S3 ζ q ε x i j j' := if_pos ⟨hJ.1, hJ'.1, hjj⟩
        rw [if_neg hjj, e, if_pos hJ, if_pos hJ']
        unfold la_S3
        linarith
      · have : (if i ≠ j' ∧ R < ‖x i - x j'‖ ∧ ‖x i - x j'‖ ≤ 2 * R then (1:ℝ) else 0) = 0 :=
          if_neg hJ'
        rw [this, mul_zero, mul_zero]
        exact hRHS
    · have : (if i ≠ j ∧ R < ‖x i - x j‖ ∧ ‖x i - x j‖ ≤ 2 * R then (1:ℝ) else 0) = 0 :=
        if_neg hJ
      rw [this, zero_mul, mul_zero]
      exact hRHS

/-- Pointwise bound for the near pairs: `F_il F_il' ≤ 8q/ε² ([l=l'] F_il + 144 S3(i,l,l'))`. -/
lemma la_near_pt {ζ : ℝ → ℝ} (hζ : Cutoff ζ) {q ε : ℝ} (hq : 0 < q) (hε : 0 < ε)
    {S : Finset ι} {x : ι → Pos} (hinj : ∀ a ∈ S, ∀ b ∈ S, x a = x b → a = b)
    {i l l' : ι} (hi : i ∈ S) (hl : l ∈ S) (hl' : l' ∈ S) :
    (if i ≠ l ∧ ‖x i - x l‖ < ε then la_F ζ q ε (x i - x l) else 0) *
        (if i ≠ l' ∧ ‖x i - x l'‖ < ε then la_F ζ q ε (x i - x l') else 0)
      ≤ 8 * q / ε ^ 2 * ((if l = l' then (if i ≠ l then la_F ζ q ε (x i - x l) else 0) else 0)
        + 144 * (if i ≠ l ∧ i ≠ l' ∧ l ≠ l' then la_S3 ζ q ε x i l l' else 0)) := by
  have hq0 : 0 ≤ q := hq.le
  have hc : 0 ≤ 8 * q / ε ^ 2 := by positivity
  by_cases hll : l = l'
  · subst hll
    by_cases hL : i ≠ l ∧ ‖x i - x l‖ < ε
    · have hF8 := la_F_le_eps hζ hq0 hε (x i - x l)
      have hF0 := la_F_nonneg (ζ := ζ) (ε := ε) hq0 (x i - x l)
      rw [if_pos hL, if_pos rfl, if_pos hL.1,
        if_neg (show ¬(i ≠ l ∧ i ≠ l ∧ l ≠ l) from fun h => h.2.2 rfl)]
      nlinarith [mul_le_mul_of_nonneg_left hF8 hF0]
    · rw [if_neg hL]
      have : 0 ≤ (if i ≠ l then la_F ζ q ε (x i - x l) else 0) := by
        split_ifs
        · exact la_F_nonneg hq0 _
        · exact le_rfl
      rw [if_neg (show ¬(i ≠ l ∧ i ≠ l ∧ l ≠ l) from fun h => h.2.2 rfl), if_pos rfl]
      nlinarith
  · by_cases hL : i ≠ l ∧ ‖x i - x l‖ < ε
    · by_cases hL' : i ≠ l' ∧ ‖x i - x l'‖ < ε
      · have hab : x i ≠ x l := fun h => hL.1 (hinj i hi l hl h)
        have hbc : x l ≠ x l' := fun h => hll (hinj l hl l' hl' h)
        have hac : x i ≠ x l' := fun h => hL'.1 (hinj i hi l' hl' h)
        have hr : 0 ≤ ‖x i - x l‖ := norm_nonneg _
        have h1 : ‖x i - x l'‖ ≤ 3 * max ‖x i - x l‖ ε := by
          have := le_max_right ‖x i - x l‖ ε; linarith [hL'.2]
        have h2 : ‖x l - x l'‖ ≤ 3 * max ‖x i - x l‖ ε := by
          have := le_max_right ‖x i - x l‖ ε
          have := la_tri_ineq (x i) (x l) (x l')
          linarith [hL.2, hL'.2]
        have hT := la_tri_F hζ hq0 hε hab hbc hac h1 h2
        have hF8 := la_F_le_eps hζ hq0 hε (x i - x l')
        have hF0 := la_F_nonneg (ζ := ζ) (ε := ε) hq0 (x i - x l)
        have e : (if i ≠ l ∧ i ≠ l' ∧ l ≠ l' then la_S3 ζ q ε x i l l' else 0)
            = la_S3 ζ q ε x i l l' := if_pos ⟨hL.1, hL'.1, hll⟩
        rw [if_pos hL, if_pos hL', if_neg hll, e]
        have hS : la_F ζ q ε (x i - x l) ≤ 144 * la_S3 ζ q ε x i l l' := by
          unfold la_S3; linarith
        have hm : la_F ζ q ε (x i - x l) * la_F ζ q ε (x i - x l')
            ≤ la_F ζ q ε (x i - x l) * (8 * q / ε ^ 2) :=
          mul_le_mul_of_nonneg_left hF8 hF0
        nlinarith [mul_le_mul_of_nonneg_left hS hc]
      · rw [if_neg hL']
        rw [mul_zero]
        have hR : 0 ≤ (if l = l' then (if i ≠ l then la_F ζ q ε (x i - x l) else 0) else 0)
            + 144 * (if i ≠ l ∧ i ≠ l' ∧ l ≠ l' then la_S3 ζ q ε x i l l' else 0) := by
          rw [if_neg hll, zero_add]
          split_ifs with hg
          · exact mul_nonneg (by norm_num)
              (la_S3_nonneg hq0 hε (fun h => hg.1 (hinj i hi l hl h))
                (fun h => hg.2.1 (hinj i hi l' hl' h)) (fun h => hg.2.2 (hinj l hl l' hl' h)))
          · norm_num
        exact mul_nonneg hc hR
    · rw [if_neg hL, zero_mul]
      have hR : 0 ≤ (if l = l' then (if i ≠ l then la_F ζ q ε (x i - x l) else 0) else 0)
          + 144 * (if i ≠ l ∧ i ≠ l' ∧ l ≠ l' then la_S3 ζ q ε x i l l' else 0) := by
        rw [if_neg hll, zero_add]
        split_ifs with hg
        · exact mul_nonneg (by norm_num)
            (la_S3_nonneg hq0 hε (fun h => hg.1 (hinj i hi l hl h))
              (fun h => hg.2.1 (hinj i hi l' hl' h)) (fun h => hg.2.2 (hinj l hl l' hl' h)))
        · norm_num
      exact mul_nonneg hc hR

/-- One dyadic shell `R < |x_i - x_j| ≤ 2R` (with `R ≥ ε`) of the bad part of row `i`. -/
lemma la_shell_bd {ζ : ℝ → ℝ} (hζ : Cutoff ζ) {q ε : ℝ} (hq : 0 < q) (hε : 0 < ε) {R : ℝ}
    (hR : ε ≤ R) {S : Finset ι} {x : ι → Pos} (hinj : ∀ a ∈ S, ∀ b ∈ S, x a = x b → a = b)
    {i : ι} (hi : i ∈ S) :
    ∑ j ∈ S, ∑ l ∈ S, (if i ≠ j ∧ R < ‖x i - x j‖ ∧ ‖x i - x j‖ ≤ 2 * R ∧ i ≠ l ∧
        ‖x i - x l‖ < ε then la_mu ε ‖x i - x j‖ * la_F ζ q ε (x i - x l) else 0)
      ≤ 6 * (∑ l ∈ S, (if i ≠ l then la_F ζ q ε (x i - x l) else 0))
        + 592 * ∑ j ∈ S, ∑ l ∈ S, (if i ≠ j ∧ i ≠ l ∧ j ≠ l then la_S3 ζ q ε x i j l else 0) := by
  have hq0 : 0 ≤ q := hq.le
  have hR0 : 0 < R := lt_of_lt_of_le hε hR
  have hε0 : ε ≠ 0 := hε.ne'
  set a : ℝ := ∑ j ∈ S, (if i ≠ j ∧ R < ‖x i - x j‖ ∧ ‖x i - x j‖ ≤ 2 * R then (1:ℝ) else 0) with ha
  set φ : ℝ := ∑ l ∈ S, (if i ≠ l ∧ ‖x i - x l‖ < ε then la_F ζ q ε (x i - x l) else 0) with hφ
  set A : ℝ := ∑ l ∈ S, (if i ≠ l then la_F ζ q ε (x i - x l) else 0) with hA
  set B : ℝ := ∑ j ∈ S, ∑ l ∈ S, (if i ≠ j ∧ i ≠ l ∧ j ≠ l then la_S3 ζ q ε x i j l else 0) with hB
  -- step 1: μ ≤ ε/R on the shell
  have step1 : ∑ j ∈ S, ∑ l ∈ S, (if i ≠ j ∧ R < ‖x i - x j‖ ∧ ‖x i - x j‖ ≤ 2 * R ∧ i ≠ l ∧
        ‖x i - x l‖ < ε then la_mu ε ‖x i - x j‖ * la_F ζ q ε (x i - x l) else 0)
      ≤ ε / R * (a * φ) := by
    calc _ ≤ ∑ j ∈ S, ∑ l ∈ S, ε / R * ((if i ≠ j ∧ R < ‖x i - x j‖ ∧ ‖x i - x j‖ ≤ 2 * R then
            (1:ℝ) else 0) * (if i ≠ l ∧ ‖x i - x l‖ < ε then la_F ζ q ε (x i - x l) else 0)) := by
          apply Finset.sum_le_sum; intro j _; apply Finset.sum_le_sum; intro l _
          by_cases hJ : i ≠ j ∧ R < ‖x i - x j‖ ∧ ‖x i - x j‖ ≤ 2 * R
          · by_cases hL : i ≠ l ∧ ‖x i - x l‖ < ε
            · have hc : i ≠ j ∧ R < ‖x i - x j‖ ∧ ‖x i - x j‖ ≤ 2 * R ∧ i ≠ l ∧ ‖x i - x l‖ < ε :=
                ⟨hJ.1, hJ.2.1, hJ.2.2, hL.1, hL.2⟩
              rw [if_pos hc, if_pos hJ, if_pos hL, one_mul]
              have hμ : la_mu ε ‖x i - x j‖ ≤ ε / R := by
                unfold la_mu
                exact div_le_div_of_nonneg_left hε.le hR0 (by linarith [hJ.2.1])
              exact mul_le_mul_of_nonneg_right hμ (la_F_nonneg hq0 _)
            · have nc : ¬ (i ≠ j ∧ R < ‖x i - x j‖ ∧ ‖x i - x j‖ ≤ 2 * R ∧ i ≠ l ∧
                  ‖x i - x l‖ < ε) := fun h => hL ⟨h.2.2.2.1, h.2.2.2.2⟩
              rw [if_neg nc, if_pos hJ, if_neg hL]; simp
          · have nc : ¬ (i ≠ j ∧ R < ‖x i - x j‖ ∧ ‖x i - x j‖ ≤ 2 * R ∧ i ≠ l ∧
                ‖x i - x l‖ < ε) := fun h => hJ ⟨h.1, h.2.1, h.2.2.1⟩
            rw [if_neg nc, if_neg hJ]; simp
      _ = ε / R * (a * φ) := by rw [ha, hφ, Finset.sum_mul_sum]; simp only [Finset.mul_sum]
  -- step 3: the count
  have hsq : q * a ^ 2 / R ^ 2 = ∑ j ∈ S, ∑ j' ∈ S, q / R ^ 2 *
      ((if i ≠ j ∧ R < ‖x i - x j‖ ∧ ‖x i - x j‖ ≤ 2 * R then (1:ℝ) else 0) *
        (if i ≠ j' ∧ R < ‖x i - x j'‖ ∧ ‖x i - x j'‖ ≤ 2 * R then (1:ℝ) else 0)) := by
    rw [show q * a ^ 2 / R ^ 2 = q / R ^ 2 * (a * a) by ring, ha, Finset.sum_mul_sum]
    simp only [Finset.mul_sum]
  have hsum : ∑ j ∈ S, ∑ j' ∈ S, q / R ^ 2 *
      ((if i ≠ j ∧ R < ‖x i - x j‖ ∧ ‖x i - x j‖ ≤ 2 * R then (1:ℝ) else 0) *
        (if i ≠ j' ∧ R < ‖x i - x j'‖ ∧ ‖x i - x j'‖ ≤ 2 * R then (1:ℝ) else 0))
      ≤ ∑ j ∈ S, ∑ j' ∈ S, ((if j = j' then 4 * (if i ≠ j then la_F ζ q ε (x i - x j) else 0)
          else 0) + 32 * (if i ≠ j ∧ i ≠ j' ∧ j ≠ j' then la_S3 ζ q ε x i j j' else 0)) :=
    Finset.sum_le_sum fun j hj => Finset.sum_le_sum fun j' hj' =>
      la_shell_pt hζ hq hε hR hinj hi hj hj'
  have hsplit : ∑ j ∈ S, ∑ j' ∈ S, ((if j = j' then 4 * (if i ≠ j then la_F ζ q ε (x i - x j)
      else 0) else 0) + 32 * (if i ≠ j ∧ i ≠ j' ∧ j ≠ j' then la_S3 ζ q ε x i j j' else 0))
      = 4 * A + 32 * B := by
    simp only [Finset.sum_add_distrib]
    congr 1
    · rw [hA, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro j hj
      rw [Finset.sum_ite_eq, if_pos hj]
    · rw [hB, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro j _
      rw [Finset.mul_sum]
  have hqa : q * a ^ 2 / R ^ 2 ≤ 4 * A + 32 * B := by
    rw [hsq]; exact hsum.trans hsplit.le
  -- step 4: the near mass
  have hφsq : φ ^ 2 = ∑ l ∈ S, ∑ l' ∈ S, (if i ≠ l ∧ ‖x i - x l‖ < ε then la_F ζ q ε (x i - x l)
      else 0) * (if i ≠ l' ∧ ‖x i - x l'‖ < ε then la_F ζ q ε (x i - x l') else 0) := by
    rw [pow_two]; simp only [hφ, Finset.sum_mul_sum]
  have hφ2 : φ ^ 2 ≤ 8 * q / ε ^ 2 * (A + 144 * B) := by
    rw [hφsq]
    have hbd : ∑ l ∈ S, ∑ l' ∈ S, (if i ≠ l ∧ ‖x i - x l‖ < ε then la_F ζ q ε (x i - x l) else 0) *
        (if i ≠ l' ∧ ‖x i - x l'‖ < ε then la_F ζ q ε (x i - x l') else 0)
        ≤ ∑ l ∈ S, ∑ l' ∈ S, 8 * q / ε ^ 2 * ((if l = l' then (if i ≠ l then la_F ζ q ε
            (x i - x l) else 0) else 0) + 144 * (if i ≠ l ∧ i ≠ l' ∧ l ≠ l' then
            la_S3 ζ q ε x i l l' else 0)) :=
      Finset.sum_le_sum fun l hl => Finset.sum_le_sum fun l' hl' =>
        la_near_pt hζ hq hε hinj hi hl hl'
    have hX : ∑ l ∈ S, ∑ l' ∈ S, ((if l = l' then (if i ≠ l then la_F ζ q ε (x i - x l) else 0)
        else 0) + 144 * (if i ≠ l ∧ i ≠ l' ∧ l ≠ l' then la_S3 ζ q ε x i l l' else 0))
        = A + 144 * B := by
      simp only [Finset.sum_add_distrib]
      congr 1
      · rw [hA]
        apply Finset.sum_congr rfl; intro l hl
        rw [Finset.sum_ite_eq, if_pos hl]
      · rw [hB, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro l _
        rw [Finset.mul_sum]
    have hc : ∑ l ∈ S, ∑ l' ∈ S, 8 * q / ε ^ 2 * ((if l = l' then (if i ≠ l then la_F ζ q ε
            (x i - x l) else 0) else 0) + 144 * (if i ≠ l ∧ i ≠ l' ∧ l ≠ l' then
            la_S3 ζ q ε x i l l' else 0)) = 8 * q / ε ^ 2 * (A + 144 * B) := by
      rw [← hX, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro l _
      rw [Finset.mul_sum]
    exact hbd.trans hc.le
  -- step 5
  have h8 : ε ^ 2 * φ ^ 2 / q ≤ 8 * (A + 144 * B) := by
    have hm : ε ^ 2 * φ ^ 2 ≤ ε ^ 2 * (8 * q / ε ^ 2 * (A + 144 * B)) :=
      mul_le_mul_of_nonneg_left hφ2 (sq_nonneg ε)
    have e : ε ^ 2 * (8 * q / ε ^ 2 * (A + 144 * B)) = q * (8 * (A + 144 * B)) := by
      field_simp
    rw [div_le_iff₀ hq]
    linarith
  have step2 := la_amgm2 (ε := ε) (a := a) (φ := φ) hq hR0
  linarith [step1, step2, hqa, h8]

/-- Row bound: the bad part of row `i` is at most `n₀` times one shell bound. -/
theorem la_row_bd {ζ : ℝ → ℝ} (hζ : Cutoff ζ) {q ε : ℝ} (hq : 0 < q) (hε : 0 < ε) (n₀ : ℕ)
    {S : Finset ι} {x : ι → Pos} (hinj : ∀ a ∈ S, ∀ b ∈ S, x a = x b → a = b)
    (hd : ∀ a ∈ S, ∀ b ∈ S, ‖x a - x b‖ ≤ 2 ^ n₀ * ε) {i : ι} (hi : i ∈ S) :
    ∑ j ∈ S, ∑ l ∈ S, (if i ≠ j ∧ i ≠ l ∧ ‖x i - x l‖ < ε ∧ ε < ‖x i - x j‖ then
        la_mu ε ‖x i - x j‖ * la_F ζ q ε (x i - x l) else 0)
      ≤ (n₀ : ℝ) * (6 * (∑ l ∈ S, (if i ≠ l then la_F ζ q ε (x i - x l) else 0))
        + 592 * ∑ j ∈ S, ∑ l ∈ S, (if i ≠ j ∧ i ≠ l ∧ j ≠ l then la_S3 ζ q ε x i j l else 0)) := by
  have hq0 : 0 ≤ q := hq.le
  have hsh : ∀ n : ℕ, ε ≤ 2 ^ n * ε := fun n =>
    le_mul_of_one_le_left hε.le (one_le_pow₀ (by norm_num))
  calc _ ≤ ∑ j ∈ S, ∑ l ∈ S, ∑ n ∈ Finset.range n₀, (if i ≠ j ∧ 2 ^ n * ε < ‖x i - x j‖ ∧
          ‖x i - x j‖ ≤ 2 * (2 ^ n * ε) ∧ i ≠ l ∧ ‖x i - x l‖ < ε then
          la_mu ε ‖x i - x j‖ * la_F ζ q ε (x i - x l) else 0) := by
        apply Finset.sum_le_sum; intro j hj; apply Finset.sum_le_sum; intro l hl
        by_cases h : i ≠ j ∧ i ≠ l ∧ ‖x i - x l‖ < ε ∧ ε < ‖x i - x j‖
        · obtain ⟨n, hn, hn1, hn2⟩ := la_shell_cover n₀ hε h.2.2.2 (hd i hi j hj)
          have hc2 : i ≠ j ∧ 2 ^ n * ε < ‖x i - x j‖ ∧ ‖x i - x j‖ ≤ 2 * (2 ^ n * ε) ∧
              i ≠ l ∧ ‖x i - x l‖ < ε := ⟨h.1, hn1, hn2, h.2.1, h.2.2.1⟩
          have key := Finset.single_le_sum (f := fun m => (if i ≠ j ∧ 2 ^ m * ε <
              ‖x i - x j‖ ∧ ‖x i - x j‖ ≤ 2 * (2 ^ m * ε) ∧ i ≠ l ∧ ‖x i - x l‖ < ε then
              la_mu ε ‖x i - x j‖ * la_F ζ q ε (x i - x l) else 0))
            (fun m _ => by
              split_ifs with hm
              · exact mul_nonneg (la_mu_nonneg hε (norm_nonneg _)) (la_F_nonneg hq0 _)
              · exact le_rfl) hn
          rw [if_pos h]
          calc _ = (if i ≠ j ∧ 2 ^ n * ε < ‖x i - x j‖ ∧ ‖x i - x j‖ ≤ 2 * (2 ^ n * ε) ∧
                i ≠ l ∧ ‖x i - x l‖ < ε then la_mu ε ‖x i - x j‖ * la_F ζ q ε (x i - x l) else 0) :=
                (if_pos hc2).symm
            _ ≤ _ := key
        · rw [if_neg h]
          apply Finset.sum_nonneg; intro m _
          split_ifs with hm
          · exact mul_nonneg (la_mu_nonneg hε (norm_nonneg _)) (la_F_nonneg hq0 _)
          · exact le_rfl
    _ = ∑ j ∈ S, ∑ n ∈ Finset.range n₀, ∑ l ∈ S, (if i ≠ j ∧ 2 ^ n * ε < ‖x i - x j‖ ∧
          ‖x i - x j‖ ≤ 2 * (2 ^ n * ε) ∧ i ≠ l ∧ ‖x i - x l‖ < ε then
          la_mu ε ‖x i - x j‖ * la_F ζ q ε (x i - x l) else 0) :=
        Finset.sum_congr rfl (fun j _ => Finset.sum_comm)
    _ = ∑ n ∈ Finset.range n₀, ∑ j ∈ S, ∑ l ∈ S, (if i ≠ j ∧ 2 ^ n * ε < ‖x i - x j‖ ∧
          ‖x i - x j‖ ≤ 2 * (2 ^ n * ε) ∧ i ≠ l ∧ ‖x i - x l‖ < ε then
          la_mu ε ‖x i - x j‖ * la_F ζ q ε (x i - x l) else 0) := Finset.sum_comm
    _ ≤ ∑ n ∈ Finset.range n₀, (6 * (∑ l ∈ S, (if i ≠ l then la_F ζ q ε (x i - x l) else 0))
          + 592 * ∑ j ∈ S, ∑ l ∈ S, (if i ≠ j ∧ i ≠ l ∧ j ≠ l then la_S3 ζ q ε x i j l
            else 0)) :=
        Finset.sum_le_sum fun n _ => la_shell_bd hζ hq hε (hsh n) hinj hi
    _ = (n₀ : ℝ) * (6 * (∑ l ∈ S, (if i ≠ l then la_F ζ q ε (x i - x l) else 0))
          + 592 * ∑ j ∈ S, ∑ l ∈ S, (if i ≠ j ∧ i ≠ l ∧ j ≠ l then la_S3 ζ q ε x i j l
            else 0)) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

end ChaosF.Proofs

end
