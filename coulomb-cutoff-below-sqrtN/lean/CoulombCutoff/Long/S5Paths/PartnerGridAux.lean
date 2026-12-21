module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum

@[expose] public section

namespace CoulombCutoff

/-- The size of the grid of tests of the partner impulse: the two dyadic indices range from
zero to three times the ceiling of the base-two logarithm of the number of particles. -/
noncomputable def partnerGrid (N : ℕ) : ℕ := 3 * ⌈Real.logb 2 N⌉₊

/-- The partner grid covers ratios up to `N³`. -/
theorem partnerGrid_cube_le {N : ℕ} (hN : 2 ≤ N) :
    (N : ℝ) ^ 3 ≤ 2 ^ partnerGrid N := by
  have hn : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have he : (2 : ℝ) ^ Real.logb 2 N = N := Real.rpow_logb (by norm_num) (by norm_num) hn
  have hc : (2 : ℝ) ^ Real.logb 2 N ≤ (2 : ℝ) ^ (⌈Real.logb 2 N⌉₊ : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.le_ceil _)
  rw [he, Real.rpow_natCast] at hc
  calc (N : ℝ) ^ 3 ≤ ((2 : ℝ) ^ ⌈Real.logb 2 N⌉₊) ^ 3 := by gcongr
       _ = _ := by rw [← pow_mul, Nat.mul_comm, partnerGrid]

/-- The lower endpoint of a dyadic test for speeds in `[V,N²]`. -/
theorem partnerGrid_speed {N : ℕ} (hN : 2 ≤ N) {V w : ℝ}
    (hV : (N : ℝ)⁻¹ ≤ V) (hl : V ≤ w) (hu : w ≤ (N : ℝ) ^ 2) :
    ∃ m ≤ partnerGrid N, V * 2 ^ m ≤ w ∧ w ≤ 2 * (V * 2 ^ m) := by
  have hn : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hv : 0 < V := (inv_pos.mpr hn).trans_le hV
  have ht1 : 1 ≤ w / V := by rwa [le_div_iff₀ hv, one_mul]
  have ht0 : 0 < w / V := by linarith
  let t := Real.logb 2 (w / V)
  have ht : 0 ≤ t := Real.logb_nonneg (by norm_num) ht1
  have hp : (2 : ℝ) ^ t = w / V := Real.rpow_logb (by norm_num) (by norm_num) ht0
  have hc : w ≤ V * 2 ^ partnerGrid N := by
    calc w ≤ (N : ℝ) ^ 2 := hu
         _ = (N : ℝ)⁻¹ * (N : ℝ) ^ 3 := by field_simp
         _ ≤ V * 2 ^ partnerGrid N := mul_le_mul hV (partnerGrid_cube_le hN) (by positivity) hv.le
  have htG : t ≤ partnerGrid N := by
    change Real.logb 2 (w / V) ≤ _
    rw [Real.logb_le_iff_le_rpow (by norm_num) ht0, Real.rpow_natCast, div_le_iff₀ hv, mul_comm]
    exact hc
  refine ⟨⌊t⌋₊, Nat.le_of_lt_succ (by
    have hh := Nat.floor_le ht
    exact_mod_cast (show (⌊t⌋₊ : ℝ) < (partnerGrid N : ℝ) + 1 by linarith)), ?_, ?_⟩
  · have hb := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (Nat.floor_le ht)
    rw [hp, Real.rpow_natCast, le_div_iff₀ hv, mul_comm] at hb
    exact hb
  · have hb := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (Nat.lt_floor_add_one t).le
    rw [hp, Real.rpow_add (by norm_num), Real.rpow_one, Real.rpow_natCast, div_le_iff₀ hv] at hb
    linarith

/-- The upper radius grid covers the regularized ball and every shell in the cutoff support. -/
theorem partnerGrid_radius {N : ℕ} (hN : 2 ≤ N) {ε b l : ℝ}
    (hεN : (N : ℝ)⁻¹ ≤ ε) (hε : ε ≤ l) (hl : l ≤ b) (hb : b ≤ 1) :
    ∃ p ≤ partnerGrid N, l ≤ min (ε * 2 ^ p) b ∧ min (ε * 2 ^ p) b ≤ 2 * l := by
  have hn : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hn1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have he : 0 < ε := (inv_pos.mpr hn).trans_le hεN
  have ht1 : 1 ≤ l / ε := by rwa [le_div_iff₀ he, one_mul]
  have ht0 : 0 < l / ε := by linarith
  let t := Real.logb 2 (l / ε)
  have ht : 0 ≤ t := Real.logb_nonneg (by norm_num) ht1
  have hp : (2 : ℝ) ^ t = l / ε := Real.rpow_logb (by norm_num) (by norm_num) ht0
  have hc : l ≤ ε * 2 ^ partnerGrid N := by
    calc l ≤ 1 := hl.trans hb
         _ ≤ (N : ℝ) ^ 2 := by nlinarith
         _ = (N : ℝ)⁻¹ * (N : ℝ) ^ 3 := by field_simp
         _ ≤ ε * 2 ^ partnerGrid N := mul_le_mul hεN (partnerGrid_cube_le hN) (by positivity) he.le
  have htG : t ≤ partnerGrid N := by
    change Real.logb 2 (l / ε) ≤ _
    rw [Real.logb_le_iff_le_rpow (by norm_num) ht0, Real.rpow_natCast, div_le_iff₀ he, mul_comm]
    exact hc
  refine ⟨⌈t⌉₊, Nat.ceil_le.mpr htG, le_min ?_ hl, (min_le_left _ _).trans ?_⟩
  · have hh := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (Nat.le_ceil t)
    rw [hp, Real.rpow_natCast, div_le_iff₀ he, mul_comm] at hh
    exact hh
  · have hh := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
      (Nat.ceil_lt_add_one ht).le
    rw [Real.rpow_add (by norm_num), hp, Real.rpow_natCast, Real.rpow_one] at hh
    calc ε * 2 ^ ⌈t⌉₊ ≤ ε * (l / ε * 2) := mul_le_mul_of_nonneg_left hh he.le
         _ = _ := by field_simp

/-- The selected upper shell contains the contact, and its inverse-square weight bounds
the actual regularized weight up to a factor four. This also covers the core ball. -/
theorem partnerGrid_shell {N : ℕ} (hN : 2 ≤ N) {ε b r : ℝ}
    (hεN : (N : ℝ)⁻¹ ≤ ε) (hεb : ε ≤ b) (hr : 0 ≤ r) (hrb : r ≤ b) (hb : b ≤ 1) :
    ∃ p ≤ partnerGrid N, let l := min (ε * 2 ^ p) b
      r ≤ l ∧ 0 < l ∧ (ε + r) ^ (-(2 : ℝ)) ≤ 4 / l ^ 2 := by
  have hn : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have he : 0 < ε := (inv_pos.mpr hn).trans_le hεN
  obtain ⟨p, hp, hlo, hhi⟩ := partnerGrid_radius hN hεN (le_max_left ε r) (max_le hεb hrb) hb
  refine ⟨p, hp, (le_max_right ε r).trans hlo, he.trans_le ((le_max_left ε r).trans hlo), ?_⟩
  let l := min (ε * 2 ^ p) b
  change (ε + r) ^ (-(2 : ℝ)) ≤ 4 / l ^ 2
  have hl : 0 < l := he.trans_le ((le_max_left ε r).trans hlo)
  have hs : 0 < ε + r := add_pos_of_pos_of_nonneg he hr
  have hh : l ≤ 2 * (ε + r) := hhi.trans (by
    gcongr
    exact max_le (le_add_of_nonneg_right hr) (le_add_of_nonneg_left he.le))
  rw [Real.rpow_neg hs.le, Real.rpow_two, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
  have hsquare : l ^ 2 ≤ (2 * (ε + r)) ^ 2 := by gcongr
  nlinarith only [hsquare]

/-- The number of tests in each coordinate of the partner grid. -/
theorem partnerGrid_count_le {N : ℕ} (hN : 2 ≤ N) :
    (partnerGrid N + 1 : ℝ) ≤ 7 * (Real.log N / Real.log 2) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog : Real.log 2 ≤ Real.log N := Real.log_le_log (by norm_num) (by exact_mod_cast hN)
  have hLdiv : 1 ≤ Real.log N / Real.log 2 := (le_div_iff₀ hlog2).2 (by simpa using hlog)
  unfold partnerGrid
  push_cast
  have hlb : Real.logb 2 N = Real.log N / Real.log 2 := rfl
  have hc := Nat.ceil_lt_add_one (show 0 ≤ Real.logb 2 N by rw [hlb]; linarith)
  rw [hlb] at hc ⊢
  linarith

open Filter in
/-- The two-parameter grid loses less than any positive power of `N`. -/
theorem partnerGrid_eventually_le {e : ℝ} (he : 0 < e) (C : ℝ) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, C * (partnerGrid N + 1 : ℝ) ^ 2 ≤ (N : ℝ) ^ e := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let A := 49 * (|C| + 1) / Real.log 2 ^ 2
  have hA : 0 < A := by dsimp [A]; positivity
  have hlim := ((isLittleO_log_rpow_rpow_atTop 2 he).comp_tendsto
    tendsto_natCast_atTop_atTop).def (c := A⁻¹) (inv_pos.mpr hA)
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 hlim
  refine ⟨max N₀ 2, fun N hN => ?_⟩
  have hN2 : 2 ≤ N := (le_max_right _ _).trans hN
  have hq : (0 : ℝ) ≤ (N : ℝ) ^ e := by positivity
  have h := hN₀ N ((le_max_left _ _).trans hN)
  change ‖Real.log (N : ℝ) ^ (2 : ℝ)‖ ≤ A⁻¹ * ‖(N : ℝ) ^ e‖ at h
  rw [Real.rpow_two, Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg hq] at h
  have hmain : A * Real.log (N : ℝ) ^ 2 ≤ (N : ℝ) ^ e := by
    calc A * Real.log (N : ℝ) ^ 2 ≤ A * (A⁻¹ * (N : ℝ) ^ e) :=
      mul_le_mul_of_nonneg_left h hA.le
    _ = _ := by rw [← mul_assoc, mul_inv_cancel₀ hA.ne', one_mul]
  refine le_trans ?_ hmain
  calc C * (partnerGrid N + 1 : ℝ) ^ 2 ≤ (|C| + 1) * (partnerGrid N + 1 : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_right (by linarith [le_abs_self C]) (sq_nonneg _)
       _ ≤ (|C| + 1) * (7 * (Real.log N / Real.log 2)) ^ 2 := by
         gcongr
         exact partnerGrid_count_le hN2
       _ = _ := by dsimp [A]; field_simp; ring

end CoulombCutoff
