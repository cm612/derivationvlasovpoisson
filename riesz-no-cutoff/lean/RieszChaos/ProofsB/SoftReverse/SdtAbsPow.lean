module

public import RieszChaos.ProofsB.SoftReverse.SdtAbsTri
public import RieszChaos.Setting.Prelude

/-! # Power sums on the dyadic grid and shell indices (prefix `sdt_`)

Triangle sums `∑_{l<j} a_l^s ≲ a_j^s` (or `∑_{l ≤ j}`), the shell index of a radius, and the comparison
`H^e ≤ 2^{-e}(d+h)^e` used to pass from `H = max h d` to `d + h`. -/

@[expose] public section

open Set Finset
open scoped ENNReal

namespace RieszChaos.ProofsB

lemma sdt_rpow_add_nat (a s : ℝ) (ha : 0 < a) : a ^ (s + 3) = a ^ s * a ^ (3 : ℕ) := by
  rw [Real.rpow_add ha]
  congr 1
  exact_mod_cast Real.rpow_natCast a 3

lemma sdtG_mono {d : ℝ} (hd : 0 < d) {j l : ℕ} (hjl : j ≤ l) : sdtG d j ≤ sdtG d l := by
  unfold sdtG
  have : (2:ℝ) ^ j ≤ 2 ^ l := pow_le_pow_right₀ (by norm_num) hjl
  exact mul_le_mul_of_nonneg_right this hd.le

lemma sdtG_ge {d : ℝ} (hd : 0 < d) (j : ℕ) : d ≤ sdtG d j := by
  unfold sdtG
  have : (1:ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
  nlinarith

lemma sdtG_rpow_succ (s d : ℝ) (hd : 0 < d) (j : ℕ) :
    (sdtG d (j + 1)) ^ s = (2:ℝ) ^ s * (sdtG d j) ^ s := by
  rw [sdtG_succ, Real.mul_rpow (by norm_num) (sdtG_pos hd j).le]

/-- Upward triangle sums on the grid, strict form: `∑_{l<j} a_l^s ≤ (1-2^{-s})⁻¹ a_j^s`. -/
lemma sdt_pow_tri_lt (s : ℝ) (hs : 0 < s) (d : ℝ) (hd : 0 < d) (j : ℕ) :
    ∑' l, (if l < j then ENNReal.ofReal ((sdtG d l) ^ s) else 0)
      ≤ ENNReal.ofReal ((1 - (2:ℝ) ^ (-s))⁻¹ * (sdtG d j) ^ s) := by
  have ht1 : (2:ℝ) ^ (-s) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have ht0 : 0 ≤ (2:ℝ) ^ (-s) := by positivity
  have hfin : ∑' l, (if l < j then ENNReal.ofReal ((sdtG d l) ^ s) else 0)
      = ∑ l ∈ range j, ENNReal.ofReal ((sdtG d l) ^ s) := by
    rw [tsum_eq_sum (s := range j)]
    · apply Finset.sum_congr rfl
      intro l hl
      rw [if_pos (Finset.mem_range.mp hl)]
    · intro b hb
      rw [if_neg (fun h => hb (Finset.mem_range.mpr h))]
  have hx : ∀ l, ENNReal.ofReal ((sdtG d l) ^ s)
      ≤ ENNReal.ofReal ((2:ℝ) ^ (-s)) * ENNReal.ofReal ((sdtG d (l + 1)) ^ s) := by
    intro l
    rw [← ENNReal.ofReal_mul ht0]
    apply ENNReal.ofReal_le_ofReal
    rw [sdtG_rpow_succ s d hd l, ← mul_assoc, ← Real.rpow_add (by norm_num : (0:ℝ) < 2),
      show -s + s = 0 by ring, Real.rpow_zero, one_mul]
  have ht : ENNReal.ofReal ((2:ℝ) ^ (-s)) < 1 := ENNReal.ofReal_lt_one.mpr ht1
  rw [hfin]
  calc ∑ l ∈ range j, ENNReal.ofReal ((sdtG d l) ^ s)
      ≤ (1 - ENNReal.ofReal ((2:ℝ) ^ (-s)))⁻¹ * ENNReal.ofReal ((sdtG d j) ^ s) :=
        sdt_tri_up ht (fun l => ENNReal.ofReal ((sdtG d l) ^ s)) hx j
    _ = ENNReal.ofReal ((1 - (2:ℝ) ^ (-s))⁻¹) * ENNReal.ofReal ((sdtG d j) ^ s) := by
        rw [sdt_one_sub_inv_ofReal _ ht0 ht1]
    _ = ENNReal.ofReal ((1 - (2:ℝ) ^ (-s))⁻¹ * (sdtG d j) ^ s) := by
        rw [ENNReal.ofReal_mul (inv_nonneg.mpr (by linarith))]

/-- Upward triangle sums on the grid, non-strict form: `∑_{l≤j} a_l^s ≤ ((1-2^{-s})⁻¹ + 1) a_j^s`. -/
lemma sdt_pow_tri_le (s : ℝ) (hs : 0 < s) (d : ℝ) (hd : 0 < d) (j : ℕ) :
    ∑' l, (if l ≤ j then ENNReal.ofReal ((sdtG d l) ^ s) else 0)
      ≤ ENNReal.ofReal (((1 - (2:ℝ) ^ (-s))⁻¹ + 1) * (sdtG d j) ^ s) := by
  have ht1 : (2:ℝ) ^ (-s) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have ht0 : 0 ≤ (2:ℝ) ^ (-s) := by positivity
  have hK : 0 ≤ (1 - (2:ℝ) ^ (-s))⁻¹ := inv_nonneg.mpr (by linarith)
  have hxj : 0 ≤ (sdtG d j) ^ s := Real.rpow_nonneg (sdtG_pos hd j).le _
  have hfin : ∑' l, (if l ≤ j then ENNReal.ofReal ((sdtG d l) ^ s) else 0)
      = ∑ l ∈ range (j + 1), ENNReal.ofReal ((sdtG d l) ^ s) := by
    rw [tsum_eq_sum (s := range (j + 1))]
    · apply Finset.sum_congr rfl
      intro l hl
      rw [if_pos (Nat.lt_succ_iff.mp (Finset.mem_range.mp hl))]
    · intro b hb
      rw [if_neg (fun h => hb (Finset.mem_range.mpr (Nat.lt_succ_of_le h)))]
  have hlt := sdt_pow_tri_lt s hs d hd j
  have hlt' : ∑ l ∈ range j, ENNReal.ofReal ((sdtG d l) ^ s)
      ≤ ENNReal.ofReal ((1 - (2:ℝ) ^ (-s))⁻¹ * (sdtG d j) ^ s) := by
    have : ∑' l, (if l < j then ENNReal.ofReal ((sdtG d l) ^ s) else 0)
        = ∑ l ∈ range j, ENNReal.ofReal ((sdtG d l) ^ s) := by
      rw [tsum_eq_sum (s := range j)]
      · apply Finset.sum_congr rfl
        intro l hl
        rw [if_pos (Finset.mem_range.mp hl)]
      · intro b hb
        rw [if_neg (fun h => hb (Finset.mem_range.mpr h))]
    rw [← this]; exact hlt
  rw [hfin, Finset.sum_range_succ]
  calc ∑ l ∈ range j, ENNReal.ofReal ((sdtG d l) ^ s) + ENNReal.ofReal ((sdtG d j) ^ s)
      ≤ ENNReal.ofReal ((1 - (2:ℝ) ^ (-s))⁻¹ * (sdtG d j) ^ s) + ENNReal.ofReal ((sdtG d j) ^ s) :=
        add_le_add hlt' le_rfl
    _ = ENNReal.ofReal (((1 - (2:ℝ) ^ (-s))⁻¹ + 1) * (sdtG d j) ^ s) := by
        rw [add_mul, one_mul, ENNReal.ofReal_add (mul_nonneg hK hxj) hxj]

/-- The shell index: for `x ≥ 0` there is a grid radius `a_j ≥ x` with `max(x,d)^{-p} ≤ 2^p a_j^{-p}`. -/
lemma sdt_shell_index (p d x : ℝ) (hp : 0 ≤ p) (hd : 0 < d) (hx : 0 ≤ x) :
    ∃ j : ℕ, x ≤ sdtG d j ∧ (max x d) ^ (-p) ≤ (2:ℝ) ^ p * (sdtG d j) ^ (-p) := by
  by_cases hxd : x ≤ d
  · refine ⟨0, ?_, ?_⟩
    · have : sdtG d 0 = d := by unfold sdtG; simp
      rw [this]; exact hxd
    · have h0 : sdtG d 0 = d := by unfold sdtG; simp
      rw [h0, max_eq_right hxd]
      have h1 : (1:ℝ) ≤ (2:ℝ) ^ p := Real.one_le_rpow (by norm_num) hp
      have h2 : 0 ≤ d ^ (-p) := Real.rpow_nonneg hd.le _
      nlinarith
  · push_neg at hxd
    have hx1 : (1:ℝ) ≤ x / d := by rw [le_div_iff₀ hd]; linarith
    obtain ⟨n, hn1, hn2⟩ := exists_nat_pow_near hx1 (by norm_num : (1:ℝ) < 2)
    refine ⟨n + 1, ?_, ?_⟩
    · have := (div_lt_iff₀ hd).mp hn2
      unfold sdtG; linarith [show (2:ℝ) ^ (n + 1) = 2 ^ (n + 1) from rfl]
    · have hmax : max x d = x := max_eq_left (by linarith)
      have hge : sdtG d (n + 1) ≤ 2 * x := by
        have := (le_div_iff₀ hd).mp hn1
        unfold sdtG; rw [pow_succ]; nlinarith
      have hpos : 0 < sdtG d (n + 1) := sdtG_pos hd _
      have h1 : (2 * x) ^ (-p) ≤ (sdtG d (n + 1)) ^ (-p) :=
        Real.rpow_le_rpow_of_nonpos hpos hge (by linarith)
      have h2 : (2 * x) ^ (-p) = (2:ℝ) ^ (-p) * x ^ (-p) := Real.mul_rpow (by norm_num) hx
      have h3 : (2:ℝ) ^ p * (2:ℝ) ^ (-p) = 1 := by
        rw [← Real.rpow_add (by norm_num : (0:ℝ) < 2)]; simp
      rw [hmax]
      calc x ^ (-p) = (2:ℝ) ^ p * ((2:ℝ) ^ (-p) * x ^ (-p)) := by rw [← mul_assoc, h3, one_mul]
        _ = (2:ℝ) ^ p * (2 * x) ^ (-p) := by rw [h2]
        _ ≤ (2:ℝ) ^ p * (sdtG d (n + 1)) ^ (-p) := mul_le_mul_of_nonneg_left h1 (by positivity)

/-- `x^e ≤ 2^{-e} y^e` when `y ≤ 2x` and `e ≤ 0`. -/
lemma sdt_rpow_le_of_le_two_mul (e x y : ℝ) (he : e ≤ 0) (hx : 0 < x) (hy : 0 < y) (hxy : y ≤ 2 * x) :
    x ^ e ≤ (2:ℝ) ^ (-e) * y ^ e := by
  have h1 : (2 * x) ^ e ≤ y ^ e := Real.rpow_le_rpow_of_nonpos hy hxy he
  have h2 : (2 * x) ^ e = (2:ℝ) ^ e * x ^ e := Real.mul_rpow (by norm_num) hx.le
  have h3 : (2:ℝ) ^ (-e) * (2:ℝ) ^ e = 1 := by
    rw [← Real.rpow_add (by norm_num : (0:ℝ) < 2)]; simp
  calc x ^ e = (2:ℝ) ^ (-e) * ((2:ℝ) ^ e * x ^ e) := by rw [← mul_assoc, h3, one_mul]
    _ = (2:ℝ) ^ (-e) * (2 * x) ^ e := by rw [h2]
    _ ≤ (2:ℝ) ^ (-e) * y ^ e := mul_le_mul_of_nonneg_left h1 (by positivity)

end RieszChaos.ProofsB
