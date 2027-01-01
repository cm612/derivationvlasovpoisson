module

public import VPFPChaos.Tracking.Interface.R1
public import Mathlib.Analysis.MeanInequalitiesPow
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Block R1: finite `ℓ^p` norm algebra

Elementary lemmas for the frozen norm `avgNorm p` on `Fin N`: conversion from
real nonnegative vectors, monotonicity, constants, and the triangle inequality
with the harmless factor `2`.
-/

@[expose] public section

noncomputable section

namespace VPFPChaos.Tracking.R1

open CoulombCutoff MeasureTheory Set Classical
open scoped NNReal ENNReal

open VPFPChaos.Tracking.Interface

/-- For a nonnegative real vector, `avgNorm p` of its `ofReal` image is the `ofReal` of
the real normalized `ℓ^p` norm. -/
lemma trkR1_avgNorm_ofReal {N : ℕ} (hN : 1 ≤ N) {p : ℝ} (hp : 0 ≤ p) (f : Fin N → ℝ)
    (hf : ∀ i, 0 ≤ f i) :
    avgNorm p (fun i => ENNReal.ofReal (f i)) =
      ENNReal.ofReal (((N : ℝ)⁻¹ * ∑ i : Fin N, (f i) ^ p) ^ (1 / p)) := by
  unfold avgNorm
  have hterm : (fun i => ENNReal.ofReal (f i) ^ p) =
      fun i => ENNReal.ofReal ((f i) ^ p) := by
    funext i
    exact ENNReal.ofReal_rpow_of_nonneg (hf i) hp
  rw [hterm]
  have hsum : (∑ i : Fin N, ENNReal.ofReal ((f i) ^ p)) =
      ENNReal.ofReal (∑ i : Fin N, (f i) ^ p) := by
    symm
    exact ENNReal.ofReal_sum_of_nonneg (fun i _ => Real.rpow_nonneg (hf i) p)
  rw [hsum]
  have hNinv : (N : ℝ≥0∞)⁻¹ = ENNReal.ofReal ((N : ℝ)⁻¹) := by
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
    have hcast : (N : ℝ≥0∞) = ENNReal.ofReal (N : ℝ) := by norm_num
    rw [hcast, ENNReal.ofReal_inv_of_pos hNpos]
  rw [hNinv]
  have hsum_nonneg : 0 ≤ ∑ i : Fin N, (f i) ^ p :=
    Finset.sum_nonneg fun i _ => Real.rpow_nonneg (hf i) p
  rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ (N : ℝ)⁻¹)]
  rw [← ENNReal.ofReal_rpow_of_nonneg (by positivity : 0 ≤ (N : ℝ)⁻¹ *
    ∑ i : Fin N, (f i) ^ p) (by positivity : 0 ≤ 1 / p)]

/-- Monotonicity of `avgNorm p`. -/
lemma trkR1_avgNorm_mono {N : ℕ} {p : ℝ} (hp : 0 < p) {f g : Fin N → ℝ≥0∞}
    (h : ∀ i, f i ≤ g i) : avgNorm p f ≤ avgNorm p g := by
  unfold avgNorm
  refine ENNReal.rpow_le_rpow ?_ (by positivity)
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact Finset.sum_le_sum fun i _ => ENNReal.rpow_le_rpow (h i) hp.le

/-- `avgNorm p` of a constant nonnegative real sequence is that constant. -/
lemma trkR1_avgNorm_const {N : ℕ} (hN : 1 ≤ N) {p r : ℝ} (hp : 0 < p) (hr : 0 ≤ r) :
    avgNorm p (fun _ : Fin N => ENNReal.ofReal r) = ENNReal.ofReal r := by
  have h := trkR1_avgNorm_ofReal (N := N) hN (p := p) hp.le (fun _ : Fin N => r)
    (fun _ => hr)
  rw [h]
  congr 1
  have hNne : (N : ℝ) ≠ 0 := by
    exact_mod_cast (by omega : N ≠ 0)
  have hsum : (∑ i : Fin N, r ^ p) = (N : ℝ) * r ^ p := by
    simp [Finset.sum_const, nsmul_eq_mul]
  rw [hsum, ← mul_assoc, inv_mul_cancel₀ hNne, one_mul]
  by_cases hr0 : r = 0
  · subst hr0
    rw [Real.zero_rpow hp.ne']
    exact Real.zero_rpow (by positivity : (1 / p) ≠ 0)
  · rw [← Real.rpow_mul hr, mul_one_div_cancel hp.ne', Real.rpow_one]

/-- Triangle inequality for `avgNorm p` with the harmless factor `2`. -/
lemma trkR1_avgNorm_add_le {N : ℕ} {p : ℝ} (hp : 1 ≤ p) (f g : Fin N → ℝ≥0∞) :
    avgNorm p (fun i => f i + g i) ≤
      (2 : ℝ≥0∞) * (avgNorm p f + avgNorm p g) := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  unfold avgNorm
  let A : ℝ≥0∞ := (N : ℝ≥0∞)⁻¹ * ∑ i : Fin N, f i ^ p
  let B : ℝ≥0∞ := (N : ℝ≥0∞)⁻¹ * ∑ i : Fin N, g i ^ p
  let C : ℝ≥0∞ := (N : ℝ≥0∞)⁻¹ * ∑ i : Fin N, (f i + g i) ^ p
  have hsum_le : (∑ i : Fin N, (f i + g i) ^ p) ≤
      (2 : ℝ≥0∞) ^ (p - 1) * (∑ i : Fin N, f i ^ p + ∑ i : Fin N, g i ^ p) := by
    have h1 : (∑ i : Fin N, (f i + g i) ^ p) ≤
        ∑ i : Fin N, ((2 : ℝ≥0∞) ^ (p - 1) * (f i ^ p + g i ^ p)) := by
      refine Finset.sum_le_sum fun i _ => ?_
      exact ENNReal.rpow_add_le_mul_rpow_add_rpow (f i) (g i) hp
    rw [← Finset.mul_sum] at h1
    refine le_trans h1 ?_
    rw [Finset.sum_add_distrib]
  have hC_le : C ≤ (2 : ℝ≥0∞) ^ (p - 1) * (A + B) := by
    dsimp [C, A, B]
    calc (N : ℝ≥0∞)⁻¹ * (∑ i : Fin N, (f i + g i) ^ p)
        ≤ (N : ℝ≥0∞)⁻¹ *
            ((2 : ℝ≥0∞) ^ (p - 1) * (∑ i : Fin N, f i ^ p + ∑ i : Fin N, g i ^ p)) :=
          mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ = (2 : ℝ≥0∞) ^ (p - 1) *
            ((N : ℝ≥0∞)⁻¹ * (∑ i : Fin N, f i ^ p + ∑ i : Fin N, g i ^ p)) := by
          rw [← mul_assoc, mul_comm (N : ℝ≥0∞)⁻¹, mul_assoc]
      _ = (2 : ℝ≥0∞) ^ (p - 1) *
            ((N : ℝ≥0∞)⁻¹ * (∑ i : Fin N, f i ^ p) +
              (N : ℝ≥0∞)⁻¹ * (∑ i : Fin N, g i ^ p)) := by
          rw [mul_add]
  have hroot := ENNReal.rpow_le_rpow hC_le (by positivity : 0 ≤ 1 / p)
  have hfactor : ((2 : ℝ≥0∞) ^ (p - 1) * (A + B)) ^ (1 / p) =
      ((2 : ℝ≥0∞) ^ (p - 1)) ^ (1 / p) * (A + B) ^ (1 / p) :=
    ENNReal.mul_rpow_of_nonneg _ _ (by positivity)
  have hfactor_le : ((2 : ℝ≥0∞) ^ (p - 1)) ^ (1 / p) ≤ 2 := by
    rw [← ENNReal.rpow_mul]
    have hexp : (p - 1) * (1 / p) ≤ 1 := by
      rw [mul_one_div, div_le_one hp0]
      linarith
    calc (2 : ℝ≥0∞) ^ ((p - 1) * (1 / p))
        ≤ (2 : ℝ≥0∞) ^ (1 : ℝ) :=
          ENNReal.rpow_le_rpow_of_exponent_le (by norm_num) hexp
      _ = 2 := ENNReal.rpow_one 2
  have hsubadd : (A + B) ^ (1 / p) ≤ A ^ (1 / p) + B ^ (1 / p) :=
    ENNReal.rpow_add_le_add_rpow A B (by positivity) (by
      rw [div_le_iff₀ hp0]
      linarith)
  calc C ^ (1 / p)
      ≤ ((2 : ℝ≥0∞) ^ (p - 1) * (A + B)) ^ (1 / p) := hroot
    _ = ((2 : ℝ≥0∞) ^ (p - 1)) ^ (1 / p) * (A + B) ^ (1 / p) := hfactor
    _ ≤ 2 * (A ^ (1 / p) + B ^ (1 / p)) := by
        refine mul_le_mul hfactor_le hsubadd bot_le ?_
        exact bot_le
    _ = (2 : ℝ≥0∞) * (avgNorm p f + avgNorm p g) := by rfl

end VPFPChaos.Tracking.R1

end
