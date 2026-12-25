module
public import ChaosF.Section4.Proofs.TrpCtrU
public import ChaosF.Section4.Proofs.TrpPassN

/-! # `triple_sum_test`, the centred part: exponential bounds for the union over lists (helper prefix `ctr_`) -/

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Finset Classical
open scoped ENNReal

/-- Absorption of logarithms in the exponent: `y^{η/2} log(2y+2) + (a+3) ≤ (a+2) y^η` for large `y`. -/
theorem ctr_asym_real (η a : ℝ) (hη : 0 < η) (ha : 0 ≤ a) : ∃ X : ℝ, ∀ y : ℝ, X ≤ y →
    Real.log (2 * y + 2) * y ^ (η / 2) + (a + 3) ≤ (a + 2) * y ^ η := by
  have hlo : (fun y : ℝ => Real.log y) =o[Filter.atTop] (fun y : ℝ => y ^ (η / 4)) :=
    isLittleO_log_rpow_atTop (by linarith)
  have hb := hlo.bound (c := 1) one_pos
  have hu : Filter.Tendsto (fun y : ℝ => y ^ (η / 4)) Filter.atTop Filter.atTop :=
    tendsto_rpow_atTop (by linarith)
  have hev : ∀ᶠ y : ℝ in Filter.atTop, (‖Real.log y‖ ≤ 1 * ‖y ^ (η / 4)‖ ∧ a + 7 ≤ y ^ (η / 4)) ∧ 1 ≤ y :=
    ((hb.and (hu.eventually_ge_atTop (a + 7))).and (Filter.eventually_ge_atTop 1))
  obtain ⟨X, hX⟩ := Filter.eventually_atTop.1 hev
  refine ⟨X, fun y hy => ?_⟩
  obtain ⟨⟨h1, h2⟩, h3⟩ := hX y hy
  have hy0 : 0 < y := by linarith
  set u := y ^ (η / 4) with hudef
  have hu0 : 0 ≤ u := Real.rpow_nonneg hy0.le _
  have hlog1 : Real.log y ≤ u := by
    have := le_abs_self (Real.log y)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, one_mul, abs_of_nonneg hu0] at h1
    linarith [h1]
  have hlog2 : Real.log (2 * y + 2) ≤ 3 + 2 * u := by
    have hle : 2 * y + 2 ≤ 4 * y ^ 2 := by nlinarith
    have hl4 : Real.log 4 ≤ 3 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4); linarith
    calc Real.log (2 * y + 2) ≤ Real.log (4 * y ^ 2) := Real.log_le_log (by linarith) hle
      _ = Real.log 4 + 2 * Real.log y := by rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]; push_cast; ring
      _ ≤ 3 + 2 * u := by linarith
  have hyη2 : y ^ (η / 2) = u ^ 2 := by
    rw [hudef, ← Real.rpow_natCast, ← Real.rpow_mul hy0.le]; congr 1; push_cast; ring
  have hyη : y ^ η = u ^ 4 := by
    rw [hudef, ← Real.rpow_natCast, ← Real.rpow_mul hy0.le]; congr 1; push_cast; ring
  rw [hyη2, hyη]
  have hu7 : 7 ≤ u := by linarith
  have hu2 : 49 ≤ u ^ 2 := by nlinarith
  have hu3 : 343 ≤ u ^ 3 := by nlinarith
  have hu4 : u ^ 4 = u ^ 2 * u ^ 2 := by ring
  have hL : Real.log (2 * y + 2) * u ^ 2 ≤ (3 + 2 * u) * u ^ 2 :=
    mul_le_mul_of_nonneg_right hlog2 (by positivity)
  have e1 : 30 * u ^ 2 ≤ u ^ 4 := by nlinarith
  have e2 : 4 * u ^ 3 ≤ u ^ 4 := by nlinarith
  have e3 : a + 3 ≤ u := by linarith
  have e4 : 343 * u ≤ u ^ 4 := by nlinarith [mul_le_mul_of_nonneg_left hu3 hu0]
  have hu4' : 0 ≤ u ^ 4 := by positivity
  nlinarith

/-- **Exponential bound for the union over the lists** (`d ≤ x p`, `x ≤ N^{η/2}`, `p = likelihoodScale N`). -/
theorem ctr_exp_bound (a η : ℝ) (hη : 0 < η) (ha : 0 ≤ a) : ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    ∀ (x : ℝ) (d : ℕ), 0 ≤ x → x ≤ (N : ℝ) ^ (η / 2) → (d : ℝ) ≤ x * likelihoodScale N →
    ((2 * ((N : ℝ) + 1)) ^ d * Real.exp (-(a + 2) * (N : ℝ) ^ (100315 * eta + η))) / Real.exp (-likelihoodScale N)
      ≤ Real.exp (-(a + 1) * likelihoodScale N) / 2 := by
  obtain ⟨X, hX⟩ := ctr_asym_real η a hη ha
  refine ⟨⌈max X 2⌉₊, fun N hN x d hx0 hxN hdx => ?_⟩
  have hNr : max X 2 ≤ (N : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hN)
  have hyX : X ≤ (N : ℝ) := (le_max_left _ _).trans hNr
  have hy2 : (2 : ℝ) ≤ (N : ℝ) := (le_max_right _ _).trans hNr
  set y : ℝ := (N : ℝ) with hydef
  have hy0 : 0 < y := by linarith
  have hpy : likelihoodScale N = y ^ (100315 * eta) := trp_LS_eq N
  set p := likelihoodScale N with hp
  have hp1 : 1 ≤ p := by
    rw [hpy]; exact Real.one_le_rpow (by linarith) (by linarith [trp_eta_pos])
  have hp0 : 0 ≤ p := by linarith
  have hq : y ^ (100315 * eta + η) = p * y ^ η := by
    rw [hpy, Real.rpow_add hy0]
  rw [hq]
  have key := hX y hyX
  set L := Real.log (2 * (y + 1)) with hLdef
  have hL2 : 2 * y + 2 = 2 * (y + 1) := by ring
  rw [hL2] at key
  have hL0 : 0 ≤ L := Real.log_nonneg (by linarith)
  have hpow : (2 * (y + 1)) ^ d = Real.exp ((d : ℝ) * L) := by
    rw [← Real.exp_log (pow_pos (by linarith : (0 : ℝ) < 2 * (y + 1)) d), Real.log_pow]
  rw [hpow, div_le_div_iff₀ (Real.exp_pos _) two_pos]
  have hlhs : Real.exp ((d : ℝ) * L) * Real.exp (-(a + 2) * (p * y ^ η)) * 2
      = Real.exp ((d : ℝ) * L + -(a + 2) * (p * y ^ η) + Real.log 2) := by
    rw [Real.exp_add, Real.exp_add, Real.exp_log two_pos]
  have hrhs : Real.exp (-(a + 1) * p) * Real.exp (-p) = Real.exp (-(a + 1) * p + -p) := (Real.exp_add _ _).symm
  rw [hlhs, hrhs]
  apply Real.exp_le_exp.2
  have h1 : (d : ℝ) * L ≤ y ^ (η / 2) * p * L :=
    calc (d : ℝ) * L ≤ (x * p) * L := mul_le_mul_of_nonneg_right hdx hL0
      _ ≤ (y ^ (η / 2) * p) * L := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hxN hp0) hL0
  have h2 : L * y ^ (η / 2) * p + (a + 3) * p ≤ (a + 2) * p * y ^ η :=
    calc L * y ^ (η / 2) * p + (a + 3) * p = (L * y ^ (η / 2) + (a + 3)) * p := by ring
      _ ≤ (a + 2) * y ^ η * p := mul_le_mul_of_nonneg_right key hp0
      _ = (a + 2) * p * y ^ η := by ring
  have h3 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (two_pos : (0 : ℝ) < 2); linarith
  nlinarith

end ChaosF.Proofs
