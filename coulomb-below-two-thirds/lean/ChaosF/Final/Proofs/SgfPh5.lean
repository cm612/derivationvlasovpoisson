module

public import ChaosF.Final.Proofs.SgfPh4
public import ChaosF.Gen.Defs
public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

/-! # Part B (sgf): slice facts for `ChaosData` and the constant arithmetic for `sgf_quad`. -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory Set Filter Metric
open scoped ENNReal

/-- `v ↦ exp(-b|v|)` is integrable on `Pos` (copy of `pb_exp_integrable`). -/
lemma sgp_exp_integrable {b : ℝ} (hb : 0 < b) : Integrable (fun v : Pos => Real.exp (-b * ‖v‖)) volume := by
  have hI : Integrable (fun v : Pos => ((1 : ℝ) + ‖v‖ ^ 2) ^ (-(4 : ℝ) / 2)) volume :=
    integrable_rpow_neg_one_add_norm_sq (by rw [finrank_euclideanSpace_fin]; norm_num)
  refine Integrable.mono' (hI.const_mul (2 + 48 / b ^ 4)) ?_ ?_
  · exact (Real.continuous_exp.comp (continuous_const.mul continuous_norm)).aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun v => ?_
    have ht : 0 ≤ b * ‖v‖ := mul_nonneg hb.le (norm_nonneg v)
    have hE1 : 1 ≤ Real.exp (b * ‖v‖) := Real.one_le_exp ht
    have hE4 : (b * ‖v‖) ^ 4 / ((4 : ℕ).factorial : ℝ) ≤ Real.exp (b * ‖v‖) :=
      Real.pow_div_factorial_le_exp (b * ‖v‖) ht 4
    have hfac : ((4 : ℕ).factorial : ℝ) = 24 := by norm_num [Nat.factorial]
    rw [hfac] at hE4
    have hrw : ((1 : ℝ) + ‖v‖ ^ 2) ^ (-(4 : ℝ) / 2) = ((1 + ‖v‖ ^ 2) ^ 2)⁻¹ := by
      rw [show (-(4 : ℝ) / 2) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by positivity),
        Real.rpow_natCast]
    rw [hrw, Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _), show -b * ‖v‖ = -(b * ‖v‖) by ring,
      Real.exp_neg]
    set E := Real.exp (b * ‖v‖) with hEdef
    set t := ‖v‖ with htdef
    have hEpos : 0 < E := Real.exp_pos _
    have hQ : 0 < (1 + t ^ 2) ^ 2 := by positivity
    have hsq : 2 * t ^ 2 ≤ 1 + t ^ 4 := by nlinarith [sq_nonneg (t ^ 2 - 1)]
    have hb4 : 0 < b ^ 4 := by positivity
    have ht4 : t ^ 4 * b ^ 4 ≤ 24 * E := by nlinarith [hE4]
    have ht4' : 2 * t ^ 4 ≤ 48 / b ^ 4 * E := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hb4]; nlinarith [ht4]
    have key : (1 + t ^ 2) ^ 2 ≤ (2 + 48 / b ^ 4) * E := by nlinarith [hsq, ht4', hE1]
    rw [inv_eq_one_div, inv_eq_one_div, mul_one_div, div_le_div_iff₀ hEpos hQ, one_mul]
    linarith

/-- Constant arithmetic: with `D = Cm L / N`, `M = max 1 (Cs (1 + N^(1/2) L))`, the right-hand side of
`sgf_phase` is at most `K1 L^2 / N`, uniformly for `L >= 1`, `N >= 2`. -/
lemma sgp_arith2 {Cm Cs R : ℝ} (hCm : 0 < Cm) (hCs : 0 < Cs) (hR : 0 ≤ R) :
    ∃ K1 : ℝ, 0 < K1 ∧ ∀ L N : ℝ, 1 ≤ L → 2 ≤ N →
      (Cm * L / N) ^ (4 / 3 : ℝ) * (max 1 (Cs * (1 + N ^ (1 / 2 : ℝ) * L))) ^ (2 / 3 : ℝ) +
        (1 + R) * ((Cm * L / N) + (Cm * L / N) ^ (3 / 2 : ℝ)) ≤ K1 * (L ^ 2 / N) := by
  have hC2 : 0 < 1 + 2 * Cs := by linarith
  have hK1a : 0 < (Cm ^ 2 * (1 + 2 * Cs)) ^ (2 / 3 : ℝ) :=
    Real.rpow_pos_of_pos (mul_pos (pow_pos hCm 2) hC2) _
  have hK1b : 0 ≤ (1 + R) * (2 * Cm + Cm ^ 2) :=
    mul_nonneg (by linarith) (by nlinarith)
  refine ⟨(Cm ^ 2 * (1 + 2 * Cs)) ^ (2 / 3 : ℝ) + (1 + R) * (2 * Cm + Cm ^ 2), by linarith, ?_⟩
  intro L N hL hN
  have hN0 : 0 < N := by linarith
  have hN1 : 1 ≤ N := by linarith
  have hL0 : 0 < L := by linarith
  set s := N ^ (1 / 2 : ℝ) with hs_def
  have hs2 : s ^ 2 = N := by
    rw [hs_def, ← Real.rpow_natCast, ← Real.rpow_mul hN0.le]
    norm_num
  have hs1 : 1 ≤ s := Real.one_le_rpow (by linarith) (by norm_num)
  have hs0 : 0 < s := by linarith
  have hs0' : s ≠ 0 := hs0.ne'
  set D := Cm * L / N with hD_def
  have hD0 : 0 < D := div_pos (mul_pos hCm hL0) hN0
  have hsL : 1 ≤ s * L := by nlinarith
  have hM : max 1 (Cs * (1 + s * L)) ≤ (1 + 2 * Cs) * s * L := by
    apply max_le
    · nlinarith
    · nlinarith [mul_le_mul_of_nonneg_left hsL hCs.le]
  have hMpos : 0 < max 1 (Cs * (1 + s * L)) := lt_of_lt_of_le one_pos (le_max_left _ _)
  -- the `D^(4/3) M^(2/3)` term
  have hP3 : D ^ (4 / 3 : ℝ) * (max 1 (Cs * (1 + s * L))) ^ (2 / 3 : ℝ) ≤
      (Cm ^ 2 * (1 + 2 * Cs)) ^ (2 / 3 : ℝ) * (L ^ 2 / N) := by
    have e1 : D ^ (4 / 3 : ℝ) = (D ^ 2) ^ (2 / 3 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hD0.le]
      norm_num
    have e2 : D ^ 2 * max 1 (Cs * (1 + s * L)) ≤ Cm ^ 2 * (1 + 2 * Cs) * (L / s) ^ 3 := by
      have h1 : D ^ 2 * max 1 (Cs * (1 + s * L)) ≤ D ^ 2 * ((1 + 2 * Cs) * s * L) :=
        mul_le_mul_of_nonneg_left hM (sq_nonneg D)
      have h2 : D ^ 2 * ((1 + 2 * Cs) * s * L) = Cm ^ 2 * (1 + 2 * Cs) * (L / s) ^ 3 := by
        rw [hD_def, ← hs2]
        field_simp
      linarith
    have h1 : 0 ≤ Cm ^ 2 * (1 + 2 * Cs) := mul_nonneg (sq_nonneg _) hC2.le
    have h2 : 0 ≤ (L / s) ^ 3 := pow_nonneg (div_nonneg hL0.le hs0.le) 3
    have e4 : ((L / s) ^ 3) ^ (2 / 3 : ℝ) = (L / s) ^ 2 := by
      rw [← Real.rpow_natCast (L / s) 3, ← Real.rpow_mul (div_nonneg hL0.le hs0.le)]
      rw [show ((3 : ℕ) : ℝ) * (2 / 3) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have e3 : (Cm ^ 2 * (1 + 2 * Cs) * (L / s) ^ 3) ^ (2 / 3 : ℝ) =
        (Cm ^ 2 * (1 + 2 * Cs)) ^ (2 / 3 : ℝ) * (L / s) ^ 2 := by
      rw [Real.mul_rpow h1 h2, e4]
    calc D ^ (4 / 3 : ℝ) * (max 1 (Cs * (1 + s * L))) ^ (2 / 3 : ℝ)
        = (D ^ 2 * max 1 (Cs * (1 + s * L))) ^ (2 / 3 : ℝ) := by
          rw [e1, Real.mul_rpow (sq_nonneg D) hMpos.le]
      _ ≤ (Cm ^ 2 * (1 + 2 * Cs) * (L / s) ^ 3) ^ (2 / 3 : ℝ) :=
          Real.rpow_le_rpow (mul_nonneg (sq_nonneg _) hMpos.le) e2 (by norm_num)
      _ = (Cm ^ 2 * (1 + 2 * Cs)) ^ (2 / 3 : ℝ) * (L / s) ^ 2 := e3
      _ = (Cm ^ 2 * (1 + 2 * Cs)) ^ (2 / 3 : ℝ) * (L ^ 2 / N) := by
          rw [div_pow, hs2]
  -- the `D + D^(3/2)` term
  have hDle : D ≤ Cm * L ^ 2 / N := by
    rw [hD_def]
    apply div_le_div_of_nonneg_right _ hN0.le
    exact mul_le_mul_of_nonneg_left (by nlinarith) hCm.le
  have hD2 : D ^ 2 ≤ Cm ^ 2 * L ^ 2 / N := by
    rw [hD_def, div_pow, div_le_div_iff₀ (pow_pos hN0 2) hN0]
    nlinarith [mul_nonneg (mul_nonneg (sq_nonneg (Cm * L)) hN0.le) (sub_nonneg.2 hN1)]
  have hD32 : D ^ (3 / 2 : ℝ) ≤ D + D ^ 2 := by
    have e : D ^ (3 / 2 : ℝ) = D * D ^ (1 / 2 : ℝ) := by
      rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hD0, Real.rpow_one]
    have hsq : D ^ (1 / 2 : ℝ) ≤ 1 + D := by
      rw [← Real.sqrt_eq_rpow]
      nlinarith [Real.sq_sqrt hD0.le, Real.sqrt_nonneg D, sq_nonneg (Real.sqrt D - 1 / 2)]
    rw [e]
    nlinarith [mul_le_mul_of_nonneg_left hsq hD0.le]
  have hfin : D + D ^ (3 / 2 : ℝ) ≤ (2 * Cm + Cm ^ 2) * (L ^ 2 / N) := by
    have h1 : Cm * L ^ 2 / N = Cm * (L ^ 2 / N) := by ring
    have h2 : Cm ^ 2 * L ^ 2 / N = Cm ^ 2 * (L ^ 2 / N) := by ring
    rw [h1] at hDle
    rw [h2] at hD2
    nlinarith
  have hT : (1 + R) * (D + D ^ (3 / 2 : ℝ)) ≤ (1 + R) * ((2 * Cm + Cm ^ 2) * (L ^ 2 / N)) :=
    mul_le_mul_of_nonneg_left hfin (by linarith)
  calc D ^ (4 / 3 : ℝ) * (max 1 (Cs * (1 + s * L))) ^ (2 / 3 : ℝ) +
        (1 + R) * (D + D ^ (3 / 2 : ℝ))
      ≤ (Cm ^ 2 * (1 + 2 * Cs)) ^ (2 / 3 : ℝ) * (L ^ 2 / N) +
          (1 + R) * ((2 * Cm + Cm ^ 2) * (L ^ 2 / N)) := add_le_add hP3 hT
    _ = ((Cm ^ 2 * (1 + 2 * Cs)) ^ (2 / 3 : ℝ) + (1 + R) * (2 * Cm + Cm ^ 2)) * (L ^ 2 / N) := by
        ring

/-- A `ChaosData` density is continuous in `z` for each admissible time. -/
lemma sgp_slice_cont {T pad C c : ℝ} {f : ℝ → Phase → ℝ} (hd : BaseData T pad C c f) {t : ℝ}
    (ht : t ∈ paddedWindow T pad) : Continuous (fun z : Phase => f t z) := by
  have h1 : ContinuousOn (fun z : Phase => f t z) univ := by
    have hc := hd.smooth.continuousOn
    have hm : MapsTo (fun z : Phase => (t, z)) univ (paddedWindow T pad ×ˢ (univ : Set Phase)) :=
      fun z _ => ⟨ht, mem_univ _⟩
    exact hc.comp (continuous_const.prodMk continuous_id).continuousOn hm
  exact continuousOn_univ.1 h1

/-- Pointwise decay of a `ChaosData` density on the slice `{x} x Pos`, in norm. -/
lemma sgp_slice_norm {T pad C c : ℝ} {f : ℝ → Phase → ℝ} (hd : BaseData T pad C c f) {t : ℝ}
    (ht : t ∈ paddedWindow T pad) (x v : Pos) :
    ‖f t (x, v)‖ ≤ C * Real.exp (-c * ‖v‖) := by
  have hb := hd.density_derivatives t ht (x, v) 0 (Nat.zero_le _)
  rw [norm_iteratedFDeriv_zero] at hb
  have hE : Real.exp (-c * (‖x‖ + ‖v‖)) ≤ Real.exp (-c * ‖v‖) :=
    Real.exp_le_exp.2 (by nlinarith [mul_nonneg hd.c_pos.le (norm_nonneg x)])
  have hC : C * Real.exp (-c * (‖x‖ + ‖v‖)) ≤ C * Real.exp (-c * ‖v‖) :=
    mul_le_mul_of_nonneg_left hE hd.C_pos.le
  exact hb.trans hC

lemma sgp_slice_bound {T pad C c : ℝ} {f : ℝ → Phase → ℝ} (hd : BaseData T pad C c f) {t : ℝ}
    (ht : t ∈ paddedWindow T pad) (x v : Pos) :
    f t (x, v) ≤ C * Real.exp (-c * ‖v‖) :=
  le_trans (le_abs_self _) (by rw [← Real.norm_eq_abs]; exact sgp_slice_norm hd ht x v)

/-- Slices of a `ChaosData` density are integrable. -/
lemma sgp_slice_int {T pad C c : ℝ} {f : ℝ → Phase → ℝ} (hd : BaseData T pad C c f) {t : ℝ}
    (ht : t ∈ paddedWindow T pad) (x : Pos) :
    Integrable (fun v : Pos => f t (x, v)) volume :=
  Integrable.mono' ((sgp_exp_integrable hd.c_pos).const_mul C)
    ((sgp_slice_cont hd ht).measurable.comp measurable_prodMk_left).aestronglyMeasurable
    (ae_of_all _ fun v => sgp_slice_norm hd ht x v)

/-- The slice mass of a `ChaosData` density is bounded uniformly in the space variable. -/
lemma sgp_slice_mass {T pad C c : ℝ} {f : ℝ → Phase → ℝ} (hd : BaseData T pad C c f) {t : ℝ}
    (ht : t ∈ paddedWindow T pad) (x : Pos) :
    ∫ v, f t (x, v) ≤ C * ∫ v : Pos, Real.exp (-c * ‖v‖) := by
  rw [← integral_const_mul]
  exact integral_mono (sgp_slice_int hd ht x)
    ((sgp_exp_integrable hd.c_pos).const_mul C)
    (fun v => sgp_slice_bound hd ht x v)

end ChaosF.Proofs
