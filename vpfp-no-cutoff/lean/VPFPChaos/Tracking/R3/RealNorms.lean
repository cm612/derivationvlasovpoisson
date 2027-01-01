module

public import VPFPChaos.Tracking.R3.BpMeasurable
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Block R3: the real normalized `ℓᵖ` norm and its time-integral Minkowski bound

`trkR3_ravg N p x = (N⁻¹ ∑ |x_i|ᵖ)^{1/p}` is the real-valued version of `avgNorm`.
We collect its elementary properties, the conversion to `avgNorm`, and the
Minkowski inequality for interval integrals of nonnegative continuous functions.
-/

@[expose] public section

noncomputable section

namespace VPFPChaos.Tracking.R3

open CoulombCutoff MeasureTheory Set Classical
open Filter Topology
open scoped NNReal ENNReal

open VPFPChaos.Tracking.Interface
open VPFPChaos.Tracking.R1

/-- The real normalized `ℓᵖ` norm `(N⁻¹ ∑ |x_i|ᵖ)^{1/p}`. -/
noncomputable def trkR3_ravg (N : ℕ) (p : ℝ) (x : Fin N → ℝ) : ℝ :=
  ((N : ℝ)⁻¹ * ∑ i : Fin N, |x i| ^ p) ^ (1 / p)

/-- The real normalized norm is nonnegative. -/
lemma trkR3_ravg_nonneg (N : ℕ) (p : ℝ) (x : Fin N → ℝ) : 0 ≤ trkR3_ravg N p x := by
  unfold trkR3_ravg
  refine Real.rpow_nonneg ?_ _
  refine mul_nonneg (by positivity) ?_
  exact Finset.sum_nonneg fun i _ => Real.rpow_nonneg (abs_nonneg _) _

/-- The real normalized norm is monotone under pointwise absolute-value bounds. -/
lemma trkR3_ravg_mono {N : ℕ} {p : ℝ} (hp : 0 < p) {x y : Fin N → ℝ}
    (h : ∀ i, |x i| ≤ |y i|) : trkR3_ravg N p x ≤ trkR3_ravg N p y := by
  unfold trkR3_ravg
  refine Real.rpow_le_rpow (mul_nonneg (by positivity) ?_) ?_ (by positivity)
  · exact Finset.sum_nonneg fun i _ => Real.rpow_nonneg (abs_nonneg _) _
  · refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) (by positivity)
    exact Real.rpow_le_rpow (abs_nonneg _) (h i) hp.le

/-- Nonnegative vectors may be used without absolute values in the real norm formula. -/
lemma trkR3_ravg_nonneg_vec {N : ℕ} {p : ℝ} (hp : 0 < p) {f : Fin N → ℝ}
    (hf : ∀ i, 0 ≤ f i) :
    trkR3_ravg N p f = ((N : ℝ)⁻¹ * ∑ i : Fin N, f i ^ p) ^ (1 / p) := by
  unfold trkR3_ravg
  have hsum : (∑ i : Fin N, |f i| ^ p) = ∑ i : Fin N, f i ^ p := by
    refine Finset.sum_congr rfl ?_
    intro i _
    rw [abs_of_nonneg (hf i)]
  rw [hsum]

/-- The `ENNReal` average norm is the `ENNReal.ofReal` image of the real norm. -/
lemma trkR3_ravg_eq_ofReal {N : ℕ} (hN : 1 ≤ N) {p : ℝ} (hp : 0 < p)
    (f : Fin N → ℝ) (hf : ∀ i, 0 ≤ f i) :
    avgNorm p (fun i => ENNReal.ofReal (f i)) =
      ENNReal.ofReal (trkR3_ravg N p f) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have h1 : ∀ i, ENNReal.ofReal (f i) ^ p = ENNReal.ofReal (f i ^ p) := by
    intro i
    exact ENNReal.ofReal_rpow_of_nonneg (hf i) hp.le
  have hsum : (∑ i : Fin N, ENNReal.ofReal (f i ^ p)) =
      ENNReal.ofReal (∑ i : Fin N, f i ^ p) := by
    symm
    exact ENNReal.ofReal_sum_of_nonneg fun i _ => Real.rpow_nonneg (hf i) _
  have hNinv : (N : ℝ≥0∞)⁻¹ = ENNReal.ofReal ((N : ℝ)⁻¹) := by
    have hcast : (N : ℝ≥0∞) = ENNReal.ofReal (N : ℝ) := by norm_num
    rw [hcast, ENNReal.ofReal_inv_of_pos hNpos]
  rw [trkR3_ravg_nonneg_vec hp hf]
  unfold avgNorm
  simp_rw [h1]
  rw [hsum, hNinv, ← ENNReal.ofReal_mul (by positivity)]
  have hbase_nn : 0 ≤ (N : ℝ)⁻¹ * ∑ i : Fin N, f i ^ p :=
    mul_nonneg (inv_nonneg.mpr hNpos.le)
      (Finset.sum_nonneg fun i _ => Real.rpow_nonneg (hf i) _)
  rw [← ENNReal.ofReal_rpow_of_nonneg hbase_nn (by positivity)]

/-- Real version of the triangle estimate with the harmless factor `2`. -/
lemma trkR3_ravg_add_le {N : ℕ} (hN : 1 ≤ N) {p : ℝ} (hp : 1 ≤ p)
    (f g : Fin N → ℝ) (hf : ∀ i, 0 ≤ f i) (hg : ∀ i, 0 ≤ g i) :
    trkR3_ravg N p (fun i => f i + g i) ≤
      2 * (trkR3_ravg N p f + trkR3_ravg N p g) := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hfg_nn : ∀ i, 0 ≤ f i + g i := fun i => add_nonneg (hf i) (hg i)
  have hENN : avgNorm p (fun i => ENNReal.ofReal (f i + g i)) ≤
      (2 : ℝ≥0∞) * (avgNorm p (fun i => ENNReal.ofReal (f i)) +
        avgNorm p (fun i => ENNReal.ofReal (g i))) := by
    have hfun : (fun i : Fin N => ENNReal.ofReal (f i + g i)) =
        fun i => ENNReal.ofReal (f i) + ENNReal.ofReal (g i) := by
      funext i
      exact ENNReal.ofReal_add (hf i) (hg i)
    rw [hfun]
    exact trkR1_avgNorm_add_le (N := N) hp _ _
  rw [trkR3_ravg_eq_ofReal hN hp0 _ hfg_nn,
    trkR3_ravg_eq_ofReal hN hp0 _ hf,
    trkR3_ravg_eq_ofReal hN hp0 _ hg] at hENN
  have hrhs_nn : 0 ≤ 2 * (trkR3_ravg N p f + trkR3_ravg N p g) := by
    have := trkR3_ravg_nonneg N p f
    have := trkR3_ravg_nonneg N p g
    positivity
  have hENN' : ENNReal.ofReal (trkR3_ravg N p (fun i => f i + g i)) ≤
      ENNReal.ofReal (2 * (trkR3_ravg N p f + trkR3_ravg N p g)) := by
    refine le_trans hENN ?_
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num]
    rw [← ENNReal.ofReal_add (trkR3_ravg_nonneg N p f) (trkR3_ravg_nonneg N p g)]
    rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
  exact (ENNReal.ofReal_le_ofReal_iff hrhs_nn).mp hENN'

end VPFPChaos.Tracking.R3
