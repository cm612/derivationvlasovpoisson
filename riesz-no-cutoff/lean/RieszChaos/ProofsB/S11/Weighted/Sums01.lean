module

public import RieszChaos.ProofsB.S11.Weighted.Dyadic
public import RieszChaos.ProofsB.S11.Weighted.Spatial

/-!
# S11 auxiliary dyadic sum bounds

Cutoff and tail versions of the dyadic sums, used in the force-weighted
estimate: the sharp `a^{-β} M^3` bound when the dyadic scale is below `a`,
the `β = 3` logarithmic cutoff bound, and the finite prefix bound for
negative exponents.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal

namespace RieszChaos.ProofsB.S11

open RieszChaos
open RieszChaos.ProofsB.S7

/-! ## Sharp cutoff bound for `β ∈ (0,3)` -/

lemma tsum_dyadic_rpow_mul_cube_cutoff_le {a M β : ℝ} (ha : 0 < a) (hM : 0 < M)
    (hβ0 : 0 < β) (hβ3 : β < 3) :
    (∑' n : ℕ, (a + M * (1 / 2 : ℝ) ^ n) ^ (-β) * (M * (1 / 2 : ℝ) ^ n) ^ 3) ≤
      (1 / (1 - (1 / 2 : ℝ) ^ (3 - β)) + 8 / 7) *
        (M ^ 3 * (max a M) ^ (-β)) := by
  by_cases hMa : M ≤ a
  · have hsumm : Summable (fun n : ℕ =>
        (a + M * (1 / 2 : ℝ) ^ n) ^ (-β) * (M * (1 / 2 : ℝ) ^ n) ^ 3) :=
      summable_dyadic_rpow_mul_cube ha hM.le hβ0
    have hgeom : Summable (fun n : ℕ => (1 / 8 : ℝ) ^ n) :=
      summable_geometric_of_lt_one (by norm_num) (by norm_num)
    have hterm : ∀ n : ℕ, (a + M * (1 / 2 : ℝ) ^ n) ^ (-β) *
        (M * (1 / 2 : ℝ) ^ n) ^ 3 ≤ (a ^ (-β) * M ^ 3) * (1 / 8 : ℝ) ^ n := by
      intro n
      have hr : 0 ≤ M * (1 / 2 : ℝ) ^ n := by positivity
      have h1 : (a + M * (1 / 2 : ℝ) ^ n) ^ (-β) ≤ a ^ (-β) :=
        Real.rpow_le_rpow_of_nonpos ha (by linarith) (by linarith)
      have h2 : (M * (1 / 2 : ℝ) ^ n) ^ 3 = M ^ 3 * (1 / 8 : ℝ) ^ n := by
        rw [mul_pow, ← half_pow_cube]
      calc (a + M * (1 / 2 : ℝ) ^ n) ^ (-β) * (M * (1 / 2 : ℝ) ^ n) ^ 3
          ≤ a ^ (-β) * (M ^ 3 * (1 / 8 : ℝ) ^ n) := by
            rw [h2]
            exact mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = (a ^ (-β) * M ^ 3) * (1 / 8 : ℝ) ^ n := by ring
    have hle := hsumm.tsum_le_tsum (fun n => hterm n) (hgeom.mul_left _)
    have hsum_geom : (∑' n : ℕ, (1 / 8 : ℝ) ^ n) = (8 / 7 : ℝ) := by
      rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
      norm_num
    have hbound : (∑' n : ℕ, (a + M * (1 / 2 : ℝ) ^ n) ^ (-β) *
        (M * (1 / 2 : ℝ) ^ n) ^ 3) ≤ (8 / 7 : ℝ) * (a ^ (-β) * M ^ 3) := by
      calc (∑' n : ℕ, (a + M * (1 / 2 : ℝ) ^ n) ^ (-β) *
            (M * (1 / 2 : ℝ) ^ n) ^ 3)
          ≤ ∑' n : ℕ, (a ^ (-β) * M ^ 3) * (1 / 8 : ℝ) ^ n := hle
        _ = (a ^ (-β) * M ^ 3) * (8 / 7 : ℝ) := by
            rw [tsum_mul_left, hsum_geom]
        _ = (8 / 7 : ℝ) * (a ^ (-β) * M ^ 3) := by ring
    have hmax : max a M = a := max_eq_left hMa
    have hmul_eq : M ^ 3 * (max a M) ^ (-β) = M ^ 3 * a ^ (-β) := by rw [hmax]
    have hconst : (8 / 7 : ℝ) ≤ 1 / (1 - (1 / 2 : ℝ) ^ (3 - β)) + 8 / 7 := by
      have hpos : 0 < 1 - (1 / 2 : ℝ) ^ (3 - β) :=
        one_sub_half_rpow_pos (by linarith)
      have hnonneg : 0 ≤ 1 / (1 - (1 / 2 : ℝ) ^ (3 - β)) := by positivity
      linarith
    calc (∑' n : ℕ, (a + M * (1 / 2 : ℝ) ^ n) ^ (-β) *
          (M * (1 / 2 : ℝ) ^ n) ^ 3)
        ≤ (8 / 7 : ℝ) * (a ^ (-β) * M ^ 3) := hbound
      _ = (8 / 7 : ℝ) * (M ^ 3 * (max a M) ^ (-β)) := by rw [hmul_eq]; ring
      _ ≤ (1 / (1 - (1 / 2 : ℝ) ^ (3 - β)) + 8 / 7) *
            (M ^ 3 * (max a M) ^ (-β)) := by
          exact mul_le_mul_of_nonneg_right hconst (by positivity)
  · have haM : a ≤ M := le_of_not_ge hMa
    have h := tsum_dyadic_rpow_mul_cube_le ha hM hβ0 hβ3
    have hmax : max a M = M := max_eq_right haM
    have hpow_le : a ^ (3 - β) ≤ M ^ (3 - β) :=
      Real.rpow_le_rpow ha.le haM (by linarith)
    have hMcube : M ^ 3 * (max a M) ^ (-β) = M ^ (3 - β) := by
      rw [hmax, ← Real.rpow_natCast M 3, ← Real.rpow_add hM]
      congr 1
    calc (∑' n : ℕ, (a + M * (1 / 2 : ℝ) ^ n) ^ (-β) *
          (M * (1 / 2 : ℝ) ^ n) ^ 3)
        ≤ M ^ (3 - β) / (1 - (1 / 2 : ℝ) ^ (3 - β)) + (8 / 7 : ℝ) * a ^ (3 - β) := h
      _ ≤ M ^ (3 - β) / (1 - (1 / 2 : ℝ) ^ (3 - β)) + (8 / 7 : ℝ) * M ^ (3 - β) := by
          have hpos : 0 < 1 - (1 / 2 : ℝ) ^ (3 - β) :=
            one_sub_half_rpow_pos (by linarith)
          have h1 : M ^ (3 - β) / (1 - (1 / 2 : ℝ) ^ (3 - β)) =
              (1 / (1 - (1 / 2 : ℝ) ^ (3 - β))) * M ^ (3 - β) := by
            field_simp
          rw [h1]
          exact add_le_add le_rfl
            (mul_le_mul_of_nonneg_left hpow_le (by norm_num : (0 : ℝ) ≤ 8 / 7))
      _ = (1 / (1 - (1 / 2 : ℝ) ^ (3 - β)) + 8 / 7) * M ^ (3 - β) := by ring
      _ = (1 / (1 - (1 / 2 : ℝ) ^ (3 - β)) + 8 / 7) *
            (M ^ 3 * (max a M) ^ (-β)) := by rw [hMcube]

/-! ## Cutoff bound at the borderline exponent `β = 3` -/

lemma tsum_dyadic_rpow_mul_cube_three_cutoff_le {a M : ℝ} (ha : 0 < a) (hM : 0 < M) :
    (∑' n : ℕ, (a + M * (1 / 2 : ℝ) ^ n) ^ (-3 : ℝ) *
        (M * (1 / 2 : ℝ) ^ n) ^ 3) ≤
      if M ≤ a then (8 / 7 : ℝ) * (M / a) ^ 3
      else 4 * (1 + Real.log (M / a)) := by
  by_cases hMa : M ≤ a
  · rw [if_pos hMa]
    have hsumm : Summable (fun n : ℕ =>
        (a + M * (1 / 2 : ℝ) ^ n) ^ (-3 : ℝ) * (M * (1 / 2 : ℝ) ^ n) ^ 3) := by
      have h := summable_dyadic_rpow_mul_cube (a := a) (L := M) (β := 3) ha hM.le (by norm_num)
      simpa using h
    have hgeom : Summable (fun n : ℕ => (1 / 8 : ℝ) ^ n) :=
      summable_geometric_of_lt_one (by norm_num) (by norm_num)
    have hterm : ∀ n : ℕ, (a + M * (1 / 2 : ℝ) ^ n) ^ (-3 : ℝ) *
        (M * (1 / 2 : ℝ) ^ n) ^ 3 ≤ (a ^ (-3 : ℝ) * M ^ 3) * (1 / 8 : ℝ) ^ n := by
      intro n
      have h1 : (a + M * (1 / 2 : ℝ) ^ n) ^ (-3 : ℝ) ≤ a ^ (-3 : ℝ) :=
        Real.rpow_le_rpow_of_nonpos ha (by linarith [show 0 ≤ M * (1 / 2 : ℝ) ^ n by positivity])
          (by norm_num)
      have h2 : (M * (1 / 2 : ℝ) ^ n) ^ 3 = M ^ 3 * (1 / 8 : ℝ) ^ n := by
        rw [mul_pow, ← half_pow_cube]
      calc (a + M * (1 / 2 : ℝ) ^ n) ^ (-3 : ℝ) * (M * (1 / 2 : ℝ) ^ n) ^ 3
          ≤ a ^ (-3 : ℝ) * (M ^ 3 * (1 / 8 : ℝ) ^ n) := by
            rw [h2]
            exact mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = (a ^ (-3 : ℝ) * M ^ 3) * (1 / 8 : ℝ) ^ n := by ring
    have hle := hsumm.tsum_le_tsum (fun n => hterm n) (hgeom.mul_left _)
    have hsum_geom : (∑' n : ℕ, (1 / 8 : ℝ) ^ n) = (8 / 7 : ℝ) := by
      rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
      norm_num
    calc (∑' n : ℕ, (a + M * (1 / 2 : ℝ) ^ n) ^ (-3 : ℝ) *
          (M * (1 / 2 : ℝ) ^ n) ^ 3)
        ≤ ∑' n : ℕ, (a ^ (-3 : ℝ) * M ^ 3) * (1 / 8 : ℝ) ^ n := hle
      _ = (a ^ (-3 : ℝ) * M ^ 3) * (8 / 7 : ℝ) := by rw [tsum_mul_left, hsum_geom]
      _ = (8 / 7 : ℝ) * (M / a) ^ 3 := by
          have h3r : a ^ (3 : ℝ) = a ^ 3 := by
            rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
          rw [Real.rpow_neg ha.le 3, h3r, div_pow, div_eq_mul_inv]
          field_simp
  · rw [if_neg hMa]
    exact tsum_dyadic_rpow_mul_cube_three_le ha hM (le_of_not_ge hMa)

/-! ## Power cutoff sums -/

lemma dyadic_pow_cutoff_le {L M s : ℝ} (hL : 0 < L) (hM : 0 < M) (hs : 0 < s) :
    (∑' n : ℕ, if L * (1 / 2 : ℝ) ^ n ≤ M then (L * (1 / 2 : ℝ) ^ n) ^ s else 0) ≤
      (1 - (1 / 2 : ℝ) ^ s)⁻¹ * M ^ s := by
  set q : ℝ := 1 / 2 with hq
  have hq0 : (0 : ℝ) ≤ q := by rw [hq]; norm_num
  have hq1 : q < 1 := by rw [hq]; norm_num
  have hqs : 1 < q⁻¹ ^ s := by
    rw [hq, show (1 / 2 : ℝ)⁻¹ = 2 by norm_num]
    exact Real.one_lt_rpow (by norm_num) hs
  have hqspos : 0 < q ^ s := half_rpow_pos s
  have hqs_lt : q ^ s < 1 := half_rpow_lt_one hs
  have hex : ∃ n : ℕ, L * q ^ n ≤ M := by
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (div_pos hM hL) (by norm_num : q < 1)
    refine ⟨n, ?_⟩
    have hlt : L * q ^ n < L * (M / L) := mul_lt_mul_of_pos_left hn hL
    have hlt' : L * q ^ n < M := by rwa [mul_div_cancel₀ _ hL.ne'] at hlt
    exact le_of_lt hlt'
  set K : ℕ := Nat.find hex with hKdef
  have hKspec : L * q ^ K ≤ M := Nat.find_spec hex
  have hKmin : ∀ m < K, M < L * q ^ m := fun m hm => not_le.mp (Nat.find_min hex hm)
  set f : ℕ → ℝ := fun n => (L * q ^ n) ^ s with hf
  have hfs : Summable f := by
    have hgeom : Summable (fun n : ℕ => (q ^ s) ^ n) :=
      summable_geometric_of_lt_one hqspos.le hqs_lt
    have hcomp : Summable (fun n : ℕ => L ^ s * (q ^ s) ^ n) := hgeom.mul_left _
    refine hcomp.congr ?_
    intro n
    dsimp [f]
    rw [Real.mul_rpow hL.le (pow_nonneg hq0 n), ← half_pow_rpow s n]
  set g : ℕ → ℝ := fun n => if L * q ^ n ≤ M then f n else 0 with hg
  have hgs : Summable g := by
    refine Summable.of_nonneg_of_le (f := f) (fun n => ?_) (fun n => ?_) hfs
    · by_cases h : L * q ^ n ≤ M
      · simp [g, h, f, Real.rpow_nonneg (mul_nonneg hL.le (pow_nonneg hq0 n)) s]
      · simp [g, h]
    · by_cases h : L * q ^ n ≤ M
      · simp [g, h]
      · simp [g, h, f, Real.rpow_nonneg (mul_nonneg hL.le (pow_nonneg hq0 n)) s]
  have hsplit := hgs.sum_add_tsum_nat_add K
  have hprefix0 : (∑ n ∈ Finset.range K, g n) = 0 := by
    refine Finset.sum_eq_zero fun n hn => ?_
    have hnlt : n < K := Finset.mem_range.mp hn
    have hnot : ¬ L * q ^ n ≤ M := not_le.mpr (hKmin n hnlt)
    simp [g, hnot]
  have hshift : (∑' m : ℕ, g (m + K)) = ∑' m : ℕ, f (m + K) := by
    apply tsum_congr
    intro m
    have hcond : L * q ^ (m + K) ≤ M := by
      have hqle : q ^ (m + K) ≤ q ^ K :=
        pow_le_pow_of_le_one hq0 hq1.le (Nat.le_add_left K m)
      exact le_trans (mul_le_mul_of_nonneg_left hqle hL.le) hKspec
    simp [g, hcond]
  rw [hprefix0, zero_add, hshift] at hsplit
  rw [← hsplit]
  have hfs_shift : Summable (fun m : ℕ => f (m + K)) :=
    (summable_nat_add_iff K).2 hfs
  have hgeom : Summable (fun m : ℕ => (q ^ s) ^ m) :=
    summable_geometric_of_lt_one hqspos.le hqs_lt
  have hterm : ∀ m : ℕ, f (m + K) ≤ M ^ s * (q ^ s) ^ m := by
    intro m
    have hprod : L * q ^ (m + K) = (L * q ^ K) * q ^ m := by
      rw [pow_add]; ring
    have hle : L * q ^ (m + K) ≤ M * q ^ m := by
      rw [hprod]
      exact mul_le_mul_of_nonneg_right hKspec (pow_nonneg hq0 m)
    have hbase : 0 ≤ L * q ^ (m + K) := by positivity
    have hr := Real.rpow_le_rpow hbase hle hs.le
    have hrhs : (M * q ^ m) ^ s = M ^ s * (q ^ s) ^ m := by
      rw [Real.mul_rpow hM.le (pow_nonneg hq0 m), half_pow_rpow s m]
    rw [hrhs] at hr
    dsimp [f]
    rw [hq] at hr
    exact hr
  have hle := hfs_shift.tsum_le_tsum (fun m => hterm m) (hgeom.mul_left (M ^ s))
  calc (∑' m : ℕ, f (m + K))
      ≤ ∑' m : ℕ, M ^ s * (q ^ s) ^ m := hle
    _ = M ^ s * (1 - q ^ s)⁻¹ := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one hqspos.le hqs_lt]
    _ = (1 - (1 / 2 : ℝ) ^ s)⁻¹ * M ^ s := by rw [hq]; ring

/-! ## Finite prefix bound for a negative exponent -/

lemma pow_rpow_general {x : ℝ} (hx : 0 ≤ x) (y : ℝ) (n : ℕ) :
    ((x ^ n : ℝ) ^ y) = (x ^ y) ^ n := by
  calc ((x ^ n : ℝ) ^ y) = ((x : ℝ) ^ (n : ℝ)) ^ y := by rw [Real.rpow_natCast]
    _ = x ^ ((n : ℝ) * y) := (Real.rpow_mul hx (n : ℝ) y).symm
    _ = x ^ (y * (n : ℝ)) := by congr 1; ring
    _ = (x ^ y) ^ (n : ℝ) := Real.rpow_mul hx y (n : ℝ)
    _ = (x ^ y) ^ n := by rw [Real.rpow_natCast]

lemma dyadic_pow_prefix_finset_le {L M τ : ℝ} (hL : 0 < L) (hM : 0 < M) (hτ : τ < 0)
    {K : ℕ} (hK : ∀ m < K, M ≤ L * (1 / 2 : ℝ) ^ m) :
    (∑ n ∈ Finset.range K, (L * (1 / 2 : ℝ) ^ n) ^ τ) ≤
      (1 - (2 : ℝ) ^ τ)⁻¹ * M ^ τ := by
  rcases Nat.eq_zero_or_pos K with hK0 | hKpos
  · subst hK0
    simp
    have hpos : 0 < (2 : ℝ) ^ τ := Real.rpow_pos_of_pos (by norm_num) τ
    have hden : 0 < 1 - (2 : ℝ) ^ τ := by
      have : (2 : ℝ) ^ τ < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) hτ
      linarith
    have hmpos : 0 < M ^ τ := Real.rpow_pos_of_pos hM τ
    have : 0 < (1 - (2 : ℝ) ^ τ)⁻¹ * M ^ τ := by positivity
    exact this.le
  · have hscale : ∀ j : ℕ, j ≤ K - 1 →
        L * (1 / 2 : ℝ) ^ (K - 1 - j) =
          (L * (1 / 2 : ℝ) ^ (K - 1)) * (2 : ℝ) ^ j := by
      intro j hj
      have hexp : (K - 1 - j) + j = K - 1 := by omega
      have hpow : (1 / 2 : ℝ) ^ (K - 1 - j) =
          (1 / 2 : ℝ) ^ (K - 1) * (2 : ℝ) ^ j := by
        have h2j : (1 / 2 : ℝ) ^ j * (2 : ℝ) ^ j = 1 := by
          rw [← mul_pow]; norm_num
        calc (1 / 2 : ℝ) ^ (K - 1 - j)
            = ((1 / 2 : ℝ) ^ (K - 1 - j) * ((1 / 2 : ℝ) ^ j * (2 : ℝ) ^ j)) := by
              rw [h2j, mul_one]
          _ = ((1 / 2 : ℝ) ^ (K - 1 - j) * (1 / 2 : ℝ) ^ j) * (2 : ℝ) ^ j := by ring
          _ = (1 / 2 : ℝ) ^ (K - 1) * (2 : ℝ) ^ j := by
              rw [← pow_add, hexp]
      rw [hpow]; ring
    have hbase_ge : M ≤ L * (1 / 2 : ℝ) ^ (K - 1) := hK (K - 1) (by omega)
    have hbase_pos : 0 < L * (1 / 2 : ℝ) ^ (K - 1) := by positivity
    have hterm : ∀ n ∈ Finset.range K,
        (L * (1 / 2 : ℝ) ^ n) ^ τ ≤ M ^ τ * ((2 : ℝ) ^ τ) ^ (K - 1 - n) := by
      intro n hn
      have hnlt : n < K := Finset.mem_range.mp hn
      have hj : K - 1 - n ≤ K - 1 := by omega
      have hEq := hscale (K - 1 - n) hj
      have hsub : K - 1 - (K - 1 - n) = n := by omega
      rw [hsub] at hEq
      have hge : M * (2 : ℝ) ^ (K - 1 - n) ≤ L * (1 / 2 : ℝ) ^ n := by
        rw [hEq]
        exact mul_le_mul_of_nonneg_right hbase_ge (by positivity)
      have hpos2 : 0 < M * (2 : ℝ) ^ (K - 1 - n) := by positivity
      have hrpow := Real.rpow_le_rpow_of_nonpos hpos2 hge hτ.le
      -- hrpow : (L q^n)^τ ≤ (M * 2^...)^τ
      have hmul : (M * (2 : ℝ) ^ (K - 1 - n)) ^ τ =
          M ^ τ * ((2 : ℝ) ^ τ) ^ (K - 1 - n) := by
        rw [Real.mul_rpow hM.le (by positivity), pow_rpow_general (by norm_num : (0 : ℝ) ≤ 2) τ (K - 1 - n)]
      rw [hmul] at hrpow
      exact hrpow
    calc (∑ n ∈ Finset.range K, (L * (1 / 2 : ℝ) ^ n) ^ τ)
        ≤ ∑ n ∈ Finset.range K, M ^ τ * ((2 : ℝ) ^ τ) ^ (K - 1 - n) :=
          Finset.sum_le_sum hterm
      _ = M ^ τ * ∑ n ∈ Finset.range K, ((2 : ℝ) ^ τ) ^ (K - 1 - n) := by
          rw [Finset.mul_sum]
      _ = M ^ τ * ∑ j ∈ Finset.range K, ((2 : ℝ) ^ τ) ^ j := by
          rw [Finset.sum_range_reflect (fun j => ((2 : ℝ) ^ τ) ^ j) K]
      _ ≤ M ^ τ * (1 - (2 : ℝ) ^ τ)⁻¹ := by
          have hpos : 0 < (2 : ℝ) ^ τ := Real.rpow_pos_of_pos (by norm_num) τ
          have hlt : (2 : ℝ) ^ τ < 1 :=
            Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) hτ
          have hgeom : Summable (fun j : ℕ => ((2 : ℝ) ^ τ) ^ j) :=
            summable_geometric_of_lt_one hpos.le hlt
          have hle := hgeom.sum_le_tsum (Finset.range K)
            (fun j _ => pow_nonneg hpos.le j)
          rw [tsum_geometric_of_lt_one hpos.le hlt] at hle
          exact mul_le_mul_of_nonneg_left hle (Real.rpow_nonneg hM.le τ)
      _ = (1 - (2 : ℝ) ^ τ)⁻¹ * M ^ τ := by ring

/-! ## Tail sum `∑_{u < r_n} (a + r_n)^{-β} r_n^s` with `s < β` -/


end RieszChaos.ProofsB.S11
