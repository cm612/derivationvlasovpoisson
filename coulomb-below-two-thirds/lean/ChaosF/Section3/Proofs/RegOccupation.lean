module

public import ChaosF.Section3.Proofs.RegBasicRef

/-! # Part F, Section 3: the occupation bound for the regular particles (FILE 2 of the regular bounds)

Balls of the reference positions are covered by lattice cubes of side `ℓ`; the labels of a cube lie in one ball of radius `10 ℓ`.
Dyadic shells of the reference distances give `∑ (1 + |x - X_j|/ε)^{-3}` as a sum of counts. -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF S3 MeasureTheory Set Classical Filter Topology
open scoped ENNReal

section Cube

variable {N : ℕ}

lemma ro_sq_le {ℓ a : ℝ} (hℓ : 0 ≤ ℓ) (h : |a| ≤ ℓ) : a ^ 2 ≤ ℓ ^ 2 := by
  have := sq_abs a
  nlinarith [abs_nonneg a]

lemma ro_norm_le_of_coord {ℓ : ℝ} (hℓ : 0 ≤ ℓ) (v : Pos) (h : ∀ i, |v i| ≤ ℓ) : ‖v‖ ≤ 10 * ℓ := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
  apply Real.sqrt_le_iff.2
  refine ⟨by positivity, ?_⟩
  have h0 := ro_sq_le hℓ (h 0)
  have h1 := ro_sq_le hℓ (h 1)
  have h2 := ro_sq_le hℓ (h 2)
  simp only [Real.norm_eq_abs, sq_abs]
  nlinarith

/-- The point of the lattice of side `ℓ` with integer coordinates `b`. -/
noncomputable def ro_pt (ℓ : ℝ) (b : Fin 3 → ℤ) : Pos :=
  (EuclideanSpace.equiv (Fin 3) ℝ).symm (fun i => ℓ * (b i : ℝ))

lemma ro_pt_apply (ℓ : ℝ) (b : Fin 3 → ℤ) (i : Fin 3) : ro_pt ℓ b i = ℓ * (b i : ℝ) := by
  unfold ro_pt
  simp

lemma ro_cube_norm {ℓ : ℝ} (hℓ : 0 < ℓ) (y : Pos) (b : Fin 3 → ℤ)
    (hb : ∀ i, (b i : ℝ) * ℓ ≤ y i ∧ y i < ((b i : ℝ) + 1) * ℓ) : ‖y - ro_pt ℓ b‖ ≤ 10 * ℓ := by
  apply ro_norm_le_of_coord hℓ.le
  intro i
  rw [PiLp.sub_apply, ro_pt_apply, abs_le]
  constructor
  · nlinarith [(hb i).1, (hb i).2]
  · nlinarith [(hb i).1, (hb i).2]

lemma ro_floor_coord {ℓ R : ℝ} (hℓ : 0 < ℓ) {y x : Pos} (hyx : ‖y - x‖ ≤ R) (i : Fin 3) :
    ⌊(x i - R) / ℓ⌋ ≤ ⌊y i / ℓ⌋ ∧ ⌊y i / ℓ⌋ ≤ ⌊(x i + R) / ℓ⌋ := by
  have h1 : |y i - x i| ≤ R := by
    have := PiLp.norm_apply_le (y - x) i
    rw [PiLp.sub_apply, Real.norm_eq_abs] at this
    linarith
  rw [abs_le] at h1
  constructor
  · apply Int.floor_mono
    apply div_le_div_of_nonneg_right _ hℓ.le
    linarith [h1.1]
  · apply Int.floor_mono
    apply div_le_div_of_nonneg_right _ hℓ.le
    linarith [h1.2]

lemma ro_toNat_le {ℓ R : ℝ} (hℓ : 0 < ℓ) (hR : 0 ≤ R) (x : ℝ) (a b : ℤ) (ha : a = ⌊(x - R) / ℓ⌋)
    (hb : b = ⌊(x + R) / ℓ⌋) : (((b + 1 - a).toNat : ℕ) : ℝ) ≤ 2 * R / ℓ + 2 := by
  have hbR : (b : ℝ) ≤ (x + R) / ℓ := by
    rw [hb]
    exact Int.floor_le _
  have haR : (x - R) / ℓ < (a : ℝ) + 1 := by
    rw [ha]
    exact Int.lt_floor_add_one _
  have hz : ((b + 1 - a : ℤ) : ℝ) ≤ 2 * R / ℓ + 2 := by
    push_cast
    have : 2 * R / ℓ = (x + R) / ℓ - (x - R) / ℓ := by ring
    rw [this]
    linarith
  have hpos : (0 : ℝ) ≤ 2 * R / ℓ + 2 := by positivity
  rcases le_total (b + 1 - a) 0 with h | h
  · rw [Int.toNat_of_nonpos h]
    simpa using hpos
  · have h' : ((b + 1 - a).toNat : ℤ) = b + 1 - a := Int.toNat_of_nonneg h
    have : (((b + 1 - a).toNat : ℕ) : ℝ) = (((b + 1 - a).toNat : ℤ) : ℝ) := by norm_cast
    rw [this, h']
    exact hz

/-- Counting the labels of a set whose reference points lie in a ball, by covering with cubes of side `ℓ`. -/
lemma ro_count (S : Finset (Fin N)) (y : Fin N → Pos) {ℓ : ℝ} (hℓ : 0 < ℓ) {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ p : Pos, ((S.filter fun j => ‖y j - p‖ ≤ 10 * ℓ).card : ℝ) ≤ B) (x : Pos) {R : ℝ} (hR : 0 ≤ R) :
    ((S.filter fun j => ‖y j - x‖ ≤ R).card : ℝ) ≤ B * (2 * R / ℓ + 2) ^ 3 := by
  set T := S.filter fun j => ‖y j - x‖ ≤ R with hT
  set box : Finset (Fin 3 → ℤ) :=
    Fintype.piFinset fun i => Finset.Icc ⌊(x i - R) / ℓ⌋ ⌊(x i + R) / ℓ⌋ with hbox
  have hmaps : ∀ j ∈ T, (fun i : Fin 3 => ⌊y j i / ℓ⌋) ∈ box := by
    intro j hj
    rw [hT, Finset.mem_filter] at hj
    rw [hbox, Fintype.mem_piFinset]
    intro i
    rw [Finset.mem_Icc]
    exact ro_floor_coord hℓ hj.2 i
  have hfib : ∀ b ∈ box, ((T.filter fun j => (fun i : Fin 3 => ⌊y j i / ℓ⌋) = b).card : ℝ) ≤ B := by
    intro b _
    refine le_trans (Nat.cast_le.2 (Finset.card_le_card ?_)) (hB (ro_pt ℓ b))
    intro j hj
    rw [Finset.mem_filter, hT, Finset.mem_filter] at hj
    rw [Finset.mem_filter]
    refine ⟨hj.1.1, ?_⟩
    have hb : ∀ i, (b i : ℝ) * ℓ ≤ y j i ∧ y j i < ((b i : ℝ) + 1) * ℓ := by
      intro i
      have hi : ⌊y j i / ℓ⌋ = b i := congrFun hj.2 i
      have h2 := Int.floor_eq_iff.1 hi
      constructor
      · have h3 := h2.1
        rw [le_div_iff₀ hℓ] at h3
        linarith
      · have h3 := h2.2
        rw [div_lt_iff₀ hℓ] at h3
        linarith
    exact ro_cube_norm hℓ (y j) b hb
  have hsum : (T.card : ℝ) = ∑ b ∈ box,
      ((T.filter fun j => (fun i : Fin 3 => ⌊y j i / ℓ⌋) = b).card : ℝ) := by
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    push_cast
    rfl
  have hbox_card : (box.card : ℝ) ≤ (2 * R / ℓ + 2) ^ 3 := by
    rw [hbox, Fintype.card_piFinset]
    have hfac : ∀ i : Fin 3, ((Finset.Icc ⌊(x i - R) / ℓ⌋ ⌊(x i + R) / ℓ⌋).card : ℝ) ≤ 2 * R / ℓ + 2 := by
      intro i
      rw [Int.card_Icc]
      exact ro_toNat_le hℓ hR (x i) _ _ rfl rfl
    calc ((∏ i : Fin 3, (Finset.Icc ⌊(x i - R) / ℓ⌋ ⌊(x i + R) / ℓ⌋).card : ℕ) : ℝ)
        = ∏ i : Fin 3, (((Finset.Icc ⌊(x i - R) / ℓ⌋ ⌊(x i + R) / ℓ⌋).card : ℕ) : ℝ) := by push_cast; rfl
      _ ≤ ∏ _i : Fin 3, (2 * R / ℓ + 2) :=
          Finset.prod_le_prod₀ (fun i _ => by positivity) (fun i _ => hfac i)
      _ = (2 * R / ℓ + 2) ^ 3 := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  calc (T.card : ℝ) = ∑ b ∈ box, ((T.filter fun j => (fun i : Fin 3 => ⌊y j i / ℓ⌋) = b).card : ℝ) := hsum
    _ ≤ ∑ _b ∈ box, B := Finset.sum_le_sum hfib
    _ = (box.card : ℝ) * B := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 * R / ℓ + 2) ^ 3 * B := mul_le_mul_of_nonneg_right hbox_card hB0
    _ = B * (2 * R / ℓ + 2) ^ 3 := by ring

end Cube

section Shell

/-- Summing the counts over the dyadic shells. -/
lemma ro_shell_sum {α : Type*} (S : Finset α) (ρ w : α → ℝ) (R c : ℕ → ℝ) (K : ℕ)
    (hc : ∀ k, 0 ≤ c k) (hRmono : ∀ k ≤ K, R k ≤ R K)
    (hpt : ∀ a ∈ S, ρ a ≤ R K → ∃ k ∈ Finset.range (K + 1), ρ a ≤ R k ∧ w a ≤ c k) :
    ∑ a ∈ S.filter (fun a => ρ a ≤ R K), w a ≤
      ∑ k ∈ Finset.range (K + 1), c k * ((S.filter fun a => ρ a ≤ R k).card : ℝ) := by
  have h1 : ∑ a ∈ S.filter (fun a => ρ a ≤ R K), w a ≤
      ∑ a ∈ S.filter (fun a => ρ a ≤ R K), ∑ k ∈ Finset.range (K + 1), (if ρ a ≤ R k then c k else 0) := by
    apply Finset.sum_le_sum
    intro a ha
    rw [Finset.mem_filter] at ha
    obtain ⟨k, hk, hρk, hwk⟩ := hpt a ha.1 ha.2
    calc w a ≤ c k := hwk
      _ = (if ρ a ≤ R k then c k else 0) := by rw [if_pos hρk]
      _ ≤ _ := Finset.single_le_sum (f := fun k => if ρ a ≤ R k then c k else 0)
          (fun k _ => by
            split_ifs
            · exact hc k
            · exact le_rfl) hk
  refine h1.trans (le_of_eq ?_)
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k hk
  have hkK : k ≤ K := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
  have hfilt : (S.filter (fun a => ρ a ≤ R K)).filter (fun a => ρ a ≤ R k) = S.filter (fun a => ρ a ≤ R k) := by
    ext a
    simp only [Finset.mem_filter]
    constructor
    · intro h; exact ⟨h.1.1, h.2⟩
    · intro h; exact ⟨⟨h.1, h.2.trans (hRmono k hkK)⟩, h.2⟩
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hfilt, mul_comm]

end Shell

section Class

variable {N : ℕ}

/-- The occupation weight `((1 + r/ε)^3)⁻¹`. -/
noncomputable def ro_w (ε r : ℝ) : ℝ := ((1 + r / ε) ^ 3)⁻¹

lemma ro_w_le_one {ε r : ℝ} (hε : 0 < ε) (hr : 0 ≤ r) : ro_w ε r ≤ 1 := by
  unfold ro_w
  have h1 : 1 ≤ (1 + r / ε) ^ 3 := one_le_pow₀ (by have := div_nonneg hr hε.le; linarith)
  exact inv_le_one_of_one_le₀ h1

lemma ro_w_le_pow {ε r : ℝ} (hε : 0 < ε) (hr : 0 < r) : ro_w ε r ≤ (ε / r) ^ 3 := by
  unfold ro_w
  have hp : 0 < r / ε := div_pos hr hε
  have h1 : (r / ε) ^ 3 ≤ (1 + r / ε) ^ 3 := pow_le_pow_left₀ hp.le (by linarith) 3
  calc ((1 + r / ε) ^ 3)⁻¹ ≤ ((r / ε) ^ 3)⁻¹ := inv_anti₀ (by positivity) h1
    _ = (ε / r) ^ 3 := by rw [← inv_pow, inv_div]

lemma ro_w_le_eps {ε r : ℝ} (hε : 0 < ε) (hr : 1 ≤ r) : ro_w ε r ≤ ε ^ 3 := by
  have hr0 : 0 < r := by linarith
  refine (ro_w_le_pow hε hr0).trans ?_
  apply pow_le_pow_left₀ (div_nonneg hε.le hr0.le)
  exact div_le_self hε.le hr

lemma ro_term_bound {ℓ ε : ℝ} (hℓ : 0 < ℓ) (hε : 0 < ε) (hεℓ : ε ≤ ℓ) (k : ℕ) :
    (if k = 0 then (1 : ℝ) else (4 * ε / (2 ^ k * (8 * ℓ))) ^ 3) * (2 * (2 ^ k * (8 * ℓ)) / ℓ + 2) ^ 3 ≤ 6000 := by
  by_cases hk : k = 0
  · subst hk
    simp only [if_pos rfl, pow_zero, one_mul]
    have h18 : 2 * (8 * ℓ) / ℓ + 2 = 18 := by
      field_simp
      ring
    rw [h18]
    norm_num
  · rw [if_neg hk]
    have hR1 : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
    have hRpos : 0 < 2 ^ k * (8 * ℓ) := by positivity
    have hR8 : 8 * ℓ ≤ 2 ^ k * (8 * ℓ) := by nlinarith
    set R := 2 ^ k * (8 * ℓ) with hRdef
    have key : (4 * ε / R) * (2 * R / ℓ + 2) = 8 * ε / ℓ + 8 * ε / R := by
      field_simp
      ring
    rw [← mul_pow, key]
    have a1 : 8 * ε / ℓ ≤ 8 := by
      rw [div_le_iff₀ hℓ]
      linarith
    have a2 : 8 * ε / R ≤ 1 := by
      rw [div_le_iff₀ hRpos]
      linarith
    have a3 : 0 ≤ 8 * ε / ℓ + 8 * ε / R := add_nonneg (div_nonneg (by linarith) hℓ.le)
      (div_nonneg (by linarith) hRpos.le)
    have a4 : 8 * ε / ℓ + 8 * ε / R ≤ 9 := by linarith
    have := pow_le_pow_left₀ a3 a4 3
    norm_num at this
    linarith

/-- The occupation count of one class of labels: the sum of the weights is at most `6000 (K+1)` times the count of a cube,
plus the far labels, which are bounded by `ε^3` each. -/
lemma ro_class_bound {S : Finset (Fin N)} (y X : Fin N → Pos) (x : Pos) {ℓ δ ε B : ℝ} {K : ℕ}
    (hℓ : 0 < ℓ) (hε : 0 < ε) (hεℓ : ε ≤ ℓ) (hδ0 : 0 ≤ δ) (hδℓ : 2 * δ ≤ 8 * ℓ) (hB0 : 0 ≤ B)
    (hK : 2 + δ ≤ 2 ^ K * (8 * ℓ))
    (hB : ∀ p : Pos, ((S.filter fun j => ‖y j - p‖ ≤ 10 * ℓ).card : ℝ) ≤ B)
    (hdisp : ∀ j ∈ S, ‖X j - y j‖ ≤ δ) :
    ∑ j ∈ S, ro_w ε ‖x - X j‖ ≤ 6000 * ((K : ℝ) + 1) * B + (S.card : ℝ) * ε ^ 3 := by
  have hw : ∑ j ∈ S, ro_w ε ‖x - X j‖ = ∑ j ∈ S, ro_w ε ‖X j - x‖ :=
    Finset.sum_congr rfl fun j _ => by rw [norm_sub_rev]
  rw [hw]
  set R : ℕ → ℝ := fun k => 2 ^ k * (8 * ℓ) with hRdef
  set c : ℕ → ℝ := fun k => if k = 0 then 1 else (4 * ε / R k) ^ 3 with hcdef
  have hRpos : ∀ k, 0 < R k := fun k => by
    simp only [hRdef]
    have : (0 : ℝ) < 2 ^ k := by positivity
    positivity
  have hRmono : ∀ k ≤ K, R k ≤ R K := fun k hk => by
    simp only [hRdef]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hk) (by linarith)
  have hc : ∀ k, 0 ≤ c k := fun k => by
    simp only [hcdef]
    split_ifs
    · norm_num
    · exact pow_nonneg (div_nonneg (by linarith) (hRpos k).le) 3
  have hr_ge : ∀ j ∈ S, ‖y j - x‖ - δ ≤ ‖X j - x‖ := by
    intro j hj
    have h1 := norm_sub_norm_le (y j - x) (X j - x)
    have h2 : (y j - x) - (X j - x) = y j - X j := by abel
    have h3 : ‖y j - X j‖ = ‖X j - y j‖ := norm_sub_rev _ _
    rw [h2, h3] at h1
    linarith [hdisp j hj]
  have hpt : ∀ j ∈ S, ‖y j - x‖ ≤ R K → ∃ k ∈ Finset.range (K + 1), ‖y j - x‖ ≤ R k ∧ ro_w ε ‖X j - x‖ ≤ c k := by
    intro j hj hρK
    have hge := hr_ge j hj
    by_cases h0 : ‖y j - x‖ ≤ R 0
    · refine ⟨0, Finset.mem_range.2 (Nat.succ_pos K), h0, ?_⟩
      simp only [hcdef, if_pos rfl]
      exact ro_w_le_one hε (norm_nonneg _)
    · have hex : ∃ k, ‖y j - x‖ ≤ R k := ⟨K, hρK⟩
      classical
      have hk_spec : ‖y j - x‖ ≤ R (Nat.find hex) := Nat.find_spec hex
      have hk_le : Nat.find hex ≤ K := Nat.find_min' hex hρK
      have hk_ne : Nat.find hex ≠ 0 := by
        intro h
        rw [h] at hk_spec
        exact h0 hk_spec
      have hprev : ¬ ‖y j - x‖ ≤ R (Nat.find hex - 1) :=
        Nat.find_min hex (Nat.sub_lt (Nat.pos_of_ne_zero hk_ne) one_pos)
      set k := Nat.find hex with hkdef
      have hRk1 : R (k - 1) < ‖y j - x‖ := not_le.1 hprev
      have hRk : R k = 2 * R (k - 1) := by
        have hk1 : k = (k - 1) + 1 := by omega
        simp only [hRdef]
        rw [hk1]
        simp only [Nat.add_sub_cancel]
        rw [pow_succ]
        ring
      have hRle : R 0 ≤ R (k - 1) := by
        simp only [hRdef]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (Nat.zero_le _)) (by linarith)
      have hδρ : δ ≤ ‖y j - x‖ / 2 := by
        have : R 0 = 8 * ℓ := by simp [hRdef]
        linarith
      have hr_pos : 0 < ‖X j - x‖ := by
        have : 0 < R (k - 1) := hRpos (k - 1)
        linarith
      have hrk : R k / 4 ≤ ‖X j - x‖ := by
        linarith
      refine ⟨k, Finset.mem_range.2 (Nat.lt_succ_of_le hk_le), hk_spec, ?_⟩
      have hcK : c k = (4 * ε / R k) ^ 3 := by
        simp only [hcdef, if_neg hk_ne]
      rw [hcK]
      refine (ro_w_le_pow hε hr_pos).trans ?_
      apply pow_le_pow_left₀ (div_nonneg hε.le hr_pos.le)
      rw [div_le_div_iff₀ hr_pos (hRpos k)]
      nlinarith [hRpos k]
  have hfar : ∑ j ∈ S.filter (fun j => ¬ ‖y j - x‖ ≤ R K), ro_w ε ‖X j - x‖ ≤ (S.card : ℝ) * ε ^ 3 := by
    calc ∑ j ∈ S.filter (fun j => ¬ ‖y j - x‖ ≤ R K), ro_w ε ‖X j - x‖
        ≤ ∑ _j ∈ S.filter (fun j => ¬ ‖y j - x‖ ≤ R K), ε ^ 3 := by
          apply Finset.sum_le_sum
          intro j hj
          rw [Finset.mem_filter] at hj
          apply ro_w_le_eps hε
          have hge := hr_ge j hj.1
          have hR : ¬ ‖y j - x‖ ≤ R K := hj.2
          have : R K = 2 ^ K * (8 * ℓ) := rfl
          linarith [not_le.1 hR, hδ0]
      _ = ((S.filter (fun j => ¬ ‖y j - x‖ ≤ R K)).card : ℝ) * ε ^ 3 := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (S.card : ℝ) * ε ^ 3 :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_filter_le _ _) (by positivity)
  have hnear := ro_shell_sum S (fun j => ‖y j - x‖) (fun j => ro_w ε ‖X j - x‖) R c K hc hRmono hpt
  have hterm : ∀ k ∈ Finset.range (K + 1),
      c k * ((S.filter fun j => ‖y j - x‖ ≤ R k).card : ℝ) ≤ 6000 * B := by
    intro k _
    have hcard := ro_count S y hℓ hB0 hB x (hRpos k).le
    have ht := ro_term_bound hℓ hε hεℓ k
    calc c k * ((S.filter fun j => ‖y j - x‖ ≤ R k).card : ℝ)
        ≤ c k * (B * (2 * R k / ℓ + 2) ^ 3) := mul_le_mul_of_nonneg_left hcard (hc k)
      _ = B * (c k * (2 * R k / ℓ + 2) ^ 3) := by ring
      _ ≤ B * 6000 := mul_le_mul_of_nonneg_left ht hB0
      _ = 6000 * B := by ring
  have hsplit := Finset.sum_filter_add_sum_filter_not S (fun j => ‖y j - x‖ ≤ R K) (fun j => ro_w ε ‖X j - x‖)
  calc ∑ j ∈ S, ro_w ε ‖X j - x‖
      = ∑ j ∈ S.filter (fun j => ‖y j - x‖ ≤ R K), ro_w ε ‖X j - x‖
        + ∑ j ∈ S.filter (fun j => ¬ ‖y j - x‖ ≤ R K), ro_w ε ‖X j - x‖ := hsplit.symm
    _ ≤ (∑ k ∈ Finset.range (K + 1), c k * ((S.filter fun j => ‖y j - x‖ ≤ R k).card : ℝ))
        + (S.card : ℝ) * ε ^ 3 := add_le_add hnear hfar
    _ ≤ (∑ _k ∈ Finset.range (K + 1), 6000 * B) + (S.card : ℝ) * ε ^ 3 :=
        add_le_add_left (Finset.sum_le_sum hterm) _
    _ = 6000 * ((K : ℝ) + 1) * B + (S.card : ℝ) * ε ^ 3 := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        push_cast
        ring

end Class

end ChaosF.Proofs
