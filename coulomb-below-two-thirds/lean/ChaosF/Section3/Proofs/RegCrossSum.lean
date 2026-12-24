module

public import ChaosF.Section3.Proofs.RegCrossAux
public import ChaosF.Section3.Proofs.RegOccupation2

/-! # Part F, Section 3: dyadic sums for the cross integrals (prefix `rx_`, summation part)

Dyadic bands `[2^l a, 2·2^l a]`, a geometric bound for the sum of the inverse band widths over the bands that
reach a given level, and the number of bands needed up to `2 L²`, which is `O(logScale N)`. -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF S3 MeasureTheory Set Classical Filter Topology Finset

/-- The sum of `1/(2^l a)` over the bands `l` with `b ≤ 2·2^l a` is at most `4/b`. -/
lemma rx_geo (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (M : ℕ) :
    ∑ l ∈ range M, (if b ≤ 2 * (2 ^ l * a) then 1 / (2 ^ l * a) else 0) ≤ 4 / b := by
  classical
  by_cases hex : ∃ l : ℕ, b ≤ 2 * (2 ^ l * a)
  · set l0 := Nat.find hex with hl0
    have hspec : b ≤ 2 * (2 ^ l0 * a) := Nat.find_spec hex
    have hinc : ∀ l : ℕ, b ≤ 2 * (2 ^ l * a) ↔ l0 ≤ l := by
      intro l
      constructor
      · intro h; exact Nat.find_min' hex h
      · intro h
        have hp : (2 : ℝ) ^ l0 ≤ 2 ^ l := pow_le_pow_right₀ (by norm_num) h
        have : 2 ^ l0 * a ≤ 2 ^ l * a := mul_le_mul_of_nonneg_right hp ha.le
        linarith
    have hT : ∀ n : ℕ, ∑ l ∈ range (l0 + n), (if b ≤ 2 * (2 ^ l * a) then 1 / (2 ^ l * a) else 0) =
        2 * (1 / (2 ^ l0 * a)) * (1 - (1 / 2) ^ n) := by
      intro n
      induction n with
      | zero =>
        rw [Nat.add_zero, Finset.sum_eq_zero]
        · simp
        · intro l hl
          rw [if_neg]
          intro h
          have := (hinc l).1 h
          have hl' : l < l0 := Finset.mem_range.1 hl
          omega
      | succ n ih =>
        rw [← Nat.add_assoc, Finset.sum_range_succ, ih, if_pos ((hinc _).2 (by omega))]
        have e1 : (1 : ℝ) / (2 ^ (l0 + n) * a) = 1 / (2 ^ l0 * a) * (1 / 2) ^ n := by
          rw [pow_add, one_div_pow]
          field_simp
        rw [e1, pow_succ]
        ring
    have hx0 : 1 / (2 ^ l0 * a) ≤ 2 / b := by
      rw [div_le_div_iff₀ (by positivity) hb]
      nlinarith [hspec]
    have hsub : ∑ l ∈ range M, (if b ≤ 2 * (2 ^ l * a) then 1 / (2 ^ l * a) else 0) ≤
        ∑ l ∈ range (l0 + M), (if b ≤ 2 * (2 ^ l * a) then 1 / (2 ^ l * a) else 0) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro x hx; rw [Finset.mem_range] at hx ⊢; omega
      · intro l _ _
        split_ifs
        · exact div_nonneg zero_le_one (by positivity)
        · exact le_rfl
    have hpow : (0 : ℝ) ≤ (1 / 2) ^ M := by positivity
    have hpow1 : (1 / 2 : ℝ) ^ M ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    rw [hT M] at hsub
    have hx0' : 0 ≤ 1 / (2 ^ l0 * a) := by positivity
    have e4 : (4 : ℝ) / b = 2 * (2 / b) := by ring
    rw [e4]
    nlinarith [mul_nonneg hx0' hpow, hsub, hx0]
  · have hzero : ∀ l ∈ range M, (if b ≤ 2 * (2 ^ l * a) then 1 / (2 ^ l * a) else 0) = 0 := by
      intro l _
      rw [if_neg]
      exact fun h => hex ⟨l, h⟩
    rw [Finset.sum_eq_zero hzero]
    positivity

/-- Every value in `[a, 2^(M+1) a]` lies in some dyadic band `[2^l a, 2·2^l a]` with `l ≤ M`. -/
lemma rx_cover (a : ℝ) (ha : 0 < a) (M : ℕ) : ∀ w : ℝ, a ≤ w → w ≤ 2 ^ (M + 1) * a →
    ∃ l < M + 1, 2 ^ l * a ≤ w ∧ w ≤ 2 * (2 ^ l * a) := by
  induction M with
  | zero =>
    intro w hw1 hw2
    refine ⟨0, by norm_num, ?_, ?_⟩
    · simpa using hw1
    · norm_num at hw2 ⊢; linarith
  | succ M ih =>
    intro w hw1 hw2
    by_cases hle : w ≤ 2 ^ (M + 1) * a
    · obtain ⟨l, hl, h1, h2⟩ := ih w hw1 hle
      exact ⟨l, by omega, h1, h2⟩
    · push_neg at hle
      refine ⟨M + 1, by omega, hle.le, ?_⟩
      rw [pow_succ 2 (M + 1)] at hw2
      linarith

/-- The explicit constant of the number of dyadic bands. -/
noncomputable def rxK : ℝ := (2 - eUm) / Real.log 2

lemma rxK_nonneg : 0 ≤ rxK := by
  have heU : eUm ≤ 0 := by unfold eUm eU lStar eP eta; norm_num
  exact div_nonneg (by linarith) (Real.log_pos (by norm_num)).le

/-- The number of bands up to `2 L²` is at most a constant times `L = logScale N`. -/
lemma rx_M_bound : ∀ N : ℕ, 2 ≤ N → ∃ M : ℕ,
    2 * logScale N ^ 2 ≤ 2 ^ (M + 1) * sc eUm N ∧ (M : ℝ) ≤ rxK * logScale N + 1 := by
  have heU : eUm ≤ 0 := by unfold eUm eU lStar eP eta; norm_num
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  intro N hN
  have hK : rxK = (2 - eUm) / Real.log 2 := rfl
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hL1 : 1 ≤ logScale N := ro_logScale_ge hN
  have hLdef : logScale N = Real.log (2 * (N : ℝ)) := rfl
  have hlogN : Real.log N ≤ logScale N := by
    rw [hLdef]; exact Real.log_le_log hN0 (by linarith)
  have hlogL : Real.log (logScale N) ≤ logScale N :=
    (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have hKnn : 0 ≤ (2 - eUm) * logScale N / Real.log 2 := by
    apply div_nonneg _ hlog2.le
    apply mul_nonneg _ (by linarith)
    linarith
  set M : ℕ := ⌈(2 - eUm) * logScale N / Real.log 2⌉₊ with hM
  have hMge : (2 - eUm) * logScale N / Real.log 2 ≤ M := Nat.le_ceil _
  have hMlt : (M : ℝ) < (2 - eUm) * logScale N / Real.log 2 + 1 := Nat.ceil_lt_add_one hKnn
  have hMlog : (2 - eUm) * logScale N ≤ M * Real.log 2 := (div_le_iff₀ hlog2).1 hMge
  refine ⟨M, ?_, ?_⟩
  · have ha : 0 < sc eUm N := rs_sc_pos eUm N (by omega)
    have hpos1 : 0 < 2 * logScale N ^ 2 := by positivity
    have hpos2 : 0 < 2 ^ (M + 1) * sc eUm N := by positivity
    rw [← Real.log_le_log_iff hpos1 hpos2]
    have hsc : Real.log (sc eUm N) = eUm * Real.log N := by
      unfold sc; exact Real.log_rpow hN0 _
    rw [Real.log_mul (by positivity) ha.ne', Real.log_pow, hsc,
      Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    have h2 : eUm * logScale N ≤ eUm * Real.log N := mul_le_mul_of_nonpos_left hlogN heU
    push_cast
    nlinarith
  · have : (M : ℝ) < (2 - eUm) / Real.log 2 * logScale N + 1 := by
      have e : (2 - eUm) * logScale N / Real.log 2 = (2 - eUm) / Real.log 2 * logScale N := by ring
      linarith
    rw [hK]
    exact this.le

end ChaosF.Proofs
