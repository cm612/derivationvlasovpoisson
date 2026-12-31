module

public import VPFPChaos.Tracking.X2.DCompMax
public import VPFPChaos.Tracking.X2.DRowMoment

/-!
# X2: moment bound for the maximal component size

This file supplies the elementary real-variable comparison needed to convert the
geometric tail from `trkX2_maxCompSizeR_tail_le` into an `L^r` bound using the
linear-exponential tail-to-moment lemma `trkX2_exp_tail_moment_le`. The actual
moment conversion and the larger `D_*` estimate remain separate obligations.
-/

@[expose] public section

namespace VPFPChaos.Tracking.X2

open CoulombCutoff MeasureTheory ProbabilityTheory Set Classical
open VPFPChaos.Tracking.Interface
open scoped NNReal ENNReal

/-- Elementary linear-vs-exponential bound. -/
lemma trkX2_add_one_le_exp_mul {a x : ℝ} (ha : 0 < a) (hx : 0 ≤ x) :
    x + 1 ≤ max 1 (1 / a) * Real.exp (a * x) := by
  have hexp : a * x + 1 ≤ Real.exp (a * x) := Real.add_one_le_exp (a * x)
  rcases le_total (1 : ℝ) a with ha1 | ha1
  · have hmax : max 1 (1 / a) = 1 := by
      rw [max_eq_left]
      simpa [one_div] using inv_le_one_of_one_le₀ ha1
    rw [hmax, one_mul]
    have hxle : x ≤ a * x := le_mul_of_one_le_left hx ha1
    linarith
  · have hmax : max 1 (1 / a) = 1 / a := by
      rw [max_eq_right]
      simpa [one_div] using (one_le_inv₀ ha).mpr ha1
    rw [hmax]
    have hxle : x + 1 ≤ (1 / a) * (a * x + 1) := by
      have hinv : 1 ≤ 1 / a := by
        rw [le_div_iff₀ ha]
        linarith
      have hcalc : (1 / a) * (a * x + 1) = x + 1 / a := by
        field_simp [ha.ne']
      rw [hcalc]
      linarith
    have hmul := mul_le_mul_of_nonneg_left hexp (by positivity : 0 ≤ 1 / a)
    exact hxle.trans hmul

/-- Real-variable comparison of the integer tail bound with a linear exponential tail. -/
lemma trkX2_comp_real_tail_bound {N j : ℕ} {u ρ lam : ℝ}
    (hN : 0 < N) (hρpos : 0 < ρ) (hρle : ρ ≤ 1 / 2) (hlam : lam = -Real.log ρ)
    (hu : 2 ≤ u) (hj : j = Nat.ceil u) :
    (N : ℝ) * (j : ℝ) * ρ ^ (j - 1)
      ≤ (N : ℝ) * (3 * max 1 (2 / lam)) *
          Real.exp (-((lam / 2) * (u - 2))) := by
  have hu0 : 0 ≤ u := by linarith
  have hlampos : 0 < lam := by
    rw [hlam]
    have hlog : Real.log ρ < 0 := Real.log_neg hρpos (by linarith)
    linarith
  have hu1 : (u : ℝ) ≤ (j : ℝ) := by
    rw [hj]; exact Nat.le_ceil u
  have hjge2 : 2 ≤ j := by
    have : (2 : ℝ) ≤ (j : ℝ) := le_trans hu hu1
    exact_mod_cast this
  have hjlt : (j : ℝ) < u + 1 := by
    rw [hj]; exact Nat.ceil_lt_add_one hu0
  have hx0 : 0 ≤ u - 2 := by linarith
  -- power comparison
  have hpow1 : ρ ^ (j - 1) = ρ ^ ((j - 1 : ℕ) : ℝ) := (Real.rpow_natCast ρ (j - 1)).symm
  have hexp_le : ρ ^ ((j - 1 : ℕ) : ℝ) ≤ ρ ^ (u - 2) := by
    have hle_exp : (u - 2) ≤ ((j - 1 : ℕ) : ℝ) := by
      have hj1 : ((j - 1 : ℕ) : ℝ) = (j : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ j), Nat.cast_one]
      rw [hj1]
      linarith
    exact Real.rpow_le_rpow_of_exponent_ge hρpos (by linarith) hle_exp
  have hpow_le : ρ ^ (j - 1) ≤ Real.exp (-(lam * (u - 2))) := by
    rw [hpow1]
    refine hexp_le.trans ?_
    rw [Real.rpow_def_of_pos hρpos]
    apply Real.exp_le_exp.mpr
    rw [hlam]
    convert le_rfl using 1 <;> ring
  -- linear prefactor comparison
  have hlin : (j : ℝ) ≤ 3 * max 1 (2 / lam) * Real.exp ((lam / 2) * (u - 2)) := by
    have h1 := trkX2_add_one_le_exp_mul (a := lam / 2) (x := u - 2)
      (by linarith) hx0
    have hratio : (1 : ℝ) / (lam / 2) = 2 / lam := by
      field_simp [hlampos.ne']
    have h1' : u - 2 + 1 ≤ max 1 (2 / lam) * Real.exp ((lam / 2) * (u - 2)) := by
      simpa [hratio] using h1
    have h2 : u + 1 ≤ 3 * (u - 2 + 1) := by linarith
    have h3 := mul_le_mul_of_nonneg_left h1' (by norm_num : (0 : ℝ) ≤ 3)
    have h4 : 3 * (max 1 (2 / lam) * Real.exp ((lam / 2) * (u - 2)))
        = 3 * max 1 (2 / lam) * Real.exp ((lam / 2) * (u - 2)) := by ring
    rw [h4] at h3
    exact (le_of_lt hjlt).trans (h2.trans h3)
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hprod_nn : 0 ≤ (N : ℝ) * (j : ℝ) := by positivity
  have hmax_nn : 0 ≤ max 1 (2 / lam) := le_trans zero_le_one (le_max_left _ _)
  have hexp_pos : 0 < Real.exp ((lam / 2) * (u - 2)) := Real.exp_pos _
  calc (N : ℝ) * (j : ℝ) * ρ ^ (j - 1)
      ≤ (N : ℝ) * (j : ℝ) * Real.exp (-(lam * (u - 2))) :=
        mul_le_mul_of_nonneg_left hpow_le hprod_nn
    _ ≤ ((N : ℝ) * (3 * max 1 (2 / lam))) * Real.exp ((lam / 2) * (u - 2)) *
          Real.exp (-(lam * (u - 2))) := by
        have hmul := mul_le_mul_of_nonneg_left hlin hNpos.le
        have hmul2 := mul_le_mul_of_nonneg_right hmul (Real.exp_pos (-(lam * (u - 2)))).le
        simpa [mul_assoc] using hmul2
    _ = ((N : ℝ) * (3 * max 1 (2 / lam))) *
          Real.exp (-((lam / 2) * (u - 2))) := by
        rw [mul_assoc, ← Real.exp_add]
        congr 2
        ring

end VPFPChaos.Tracking.X2
