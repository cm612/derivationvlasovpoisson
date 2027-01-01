module

public import VPFPChaos.Tracking.Interface.R2
public import VPFPChaos.Tracking.Kit.Kit
public import VPFPChaos.Tracking.R2.R2StarsComb
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Block R2: Markov reduction of the star tail to a high moment bound

The interface estimate `trkR2Stars` requires a failure probability `O(N^{-12})`.
This file records the elementary Markov step: if the `q`-th moment of the star
weight `S` is bounded by `(C_m (L^4 + N x^j))^q`, then with
`A = C_m exp 13` and `q ≥ log N`, the event `{A rhs < S}` has probability at
most `N^{-12}`.  The remaining analytic obligation of the R2 star estimate is
exactly the displayed moment bound.
-/

@[expose] public section

noncomputable section

namespace VPFPChaos.Tracking.R2

open CoulombCutoff MeasureTheory Set Classical
open scoped NNReal ENNReal BigOperators

open VPFPChaos.Tracking.Interface

/-- Markov reduction: a `q`-th moment bound for a nonnegative real statistic `S`
gives an `N^{-12}` tail bound at level `C_m exp 13 · rhs`, for `q ≥ log N`. -/
lemma trkR2_tail_of_moment {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {S : Ω → ℝ} (_hS_nonneg : ∀ ω, 0 ≤ S ω)
    (hS_ae : AEMeasurable (fun ω => ENNReal.ofReal (S ω)) P)
    {N : ℕ} (hN : 2 ≤ N) {rhs Cm : ℝ} (hrhs : 0 < rhs) (hCm : 0 < Cm)
    {q : ℕ} (hqpos : 0 < q) (hq : Real.log (N : ℝ) ≤ (q : ℝ))
    (hmom : ∫⁻ ω, (ENNReal.ofReal (S ω)) ^ (q : ℝ) ∂P ≤
      ENNReal.ofReal ((Cm * rhs) ^ (q : ℝ))) :
    P {ω | (Cm * Real.exp 13) * rhs < S ω} ≤
      ENNReal.ofReal ((N : ℝ) ^ (-12 : ℝ)) := by
  let A : ℝ := Cm * Real.exp 13
  have hApos : 0 < A := by dsimp [A]; positivity
  have harhs : 0 < A * rhs := mul_pos hApos hrhs
  have hsubset : {ω : Ω | A * rhs < S ω} ⊆
      {ω : Ω | ENNReal.ofReal (A * rhs) ≤ ENNReal.ofReal (S ω)} := by
    intro ω hω
    exact ENNReal.ofReal_le_ofReal (le_of_lt hω)
  refine le_trans (measure_mono hsubset) ?_
  have hmark := trkKit_meas_ge_le_of_lintegral_rpow_le (P := P)
    (f := fun ω => ENNReal.ofReal (S ω)) hS_ae harhs
    (show (0 : ℝ) < (q : ℝ) by exact_mod_cast hqpos)
    (C := (Cm * rhs) ^ (q : ℝ)) hmom
  refine le_trans hmark ?_
  -- compute the resulting quotient
  have hquot : ((Cm * rhs) ^ (q : ℝ)) / ((A * rhs) ^ (q : ℝ)) =
      Real.exp (-13 * (q : ℝ)) := by
    rw [← Real.div_rpow (mul_nonneg hCm.le hrhs.le)
      (mul_nonneg hApos.le hrhs.le) (q : ℝ)]
    have hdiv : (Cm * rhs) / (A * rhs) = Cm / A := by
      field_simp [hrhs.ne']
    rw [hdiv]
    have hratio : Cm / A = Real.exp (-13) := by
      dsimp [A]
      rw [Real.exp_neg]
      field_simp
    rw [hratio, Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
  rw [hquot]
  refine ENNReal.ofReal_le_ofReal ?_
  have hlogN : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
  have hexp_le : Real.exp (-13 * (q : ℝ)) ≤ Real.exp (-12 * Real.log (N : ℝ)) := by
    refine Real.exp_le_exp.mpr ?_
    have hq' : 13 * Real.log (N : ℝ) ≤ 13 * (q : ℝ) := by linarith
    have hlogq : 12 * Real.log (N : ℝ) ≤ 13 * (q : ℝ) := by
      have : 12 * Real.log (N : ℝ) ≤ 13 * Real.log (N : ℝ) := by linarith
      linarith
    linarith
  refine le_trans hexp_le ?_
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  rw [Real.rpow_def_of_pos hNpos, mul_comm (Real.log (N : ℝ)) (-12)]


/-- The star right-hand side is positive for `N ≥ 1`, `h > 0`, `j ≥ 1`, `C > 0`. -/
lemma trkR2_starRHS_pos {N : ℕ} (hN : 1 ≤ N) {h C : ℝ} (hh : 0 < h) (hC : 0 < C)
    {j : ℕ} (hj : 1 ≤ j) : 0 < trkR2StarRHS C N h j := by
  unfold trkR2StarRHS
  have hL : 0 < trkR1LogN N := by
    unfold trkR1LogN
    refine Real.log_pos ?_
    have hE : (1 : ℝ) < Real.exp 1 := by simp
    have hN0 : (0 : ℝ) ≤ (N : ℝ) := by positivity
    linarith
  have hL4 : 0 < (trkR1LogN N) ^ 4 := by positivity
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hjpos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (by omega : 0 < j)
  have hbase : 0 ≤ C * (N : ℝ) * h ^ 3 / (j : ℝ) := by positivity
  have hpow : 0 ≤ (C * (N : ℝ) * h ^ 3 / (j : ℝ)) ^ j := pow_nonneg hbase j
  have hsecond : 0 ≤ (N : ℝ) * (C * (N : ℝ) * h ^ 3 / (j : ℝ)) ^ j :=
    mul_nonneg hNpos.le hpow
  linarith

/-- Markov reduction specialized to the R2 star statistic `trkR2StarLHS`. -/
lemma trkR2_stars_tail_of_moment {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : ℕ} (hN : 2 ≤ N) {h C : ℝ} (hh : 0 < h) (hC : 0 < C) {j : ℕ} (hj : 1 ≤ j)
    {X : Ω → Fin N → Pos}
    (hX_ae : AEMeasurable
      (fun ω => ENNReal.ofReal (trkR2StarLHS N h (X ω) j)) P)
    {Cm : ℝ} (hCm : 0 < Cm) {q : ℕ} (hqpos : 0 < q)
    (hq : Real.log (N : ℝ) ≤ (q : ℝ))
    (hmom : ∫⁻ ω, (ENNReal.ofReal (trkR2StarLHS N h (X ω) j)) ^ (q : ℝ) ∂P ≤
      ENNReal.ofReal ((Cm * trkR2StarRHS C N h j) ^ (q : ℝ))) :
    P {ω | (Cm * Real.exp 13) * trkR2StarRHS C N h j <
        trkR2StarLHS N h (X ω) j} ≤ ENNReal.ofReal ((N : ℝ) ^ (-12 : ℝ)) := by
  have hN1 : 1 ≤ N := by omega
  have hrhs : 0 < trkR2StarRHS C N h j := trkR2_starRHS_pos hN1 hh hC hj
  have hnonneg : ∀ ω : Ω, 0 ≤ trkR2StarLHS N h (X ω) j := fun ω => by
    unfold trkR2StarLHS
    exact Finset.sum_nonneg fun i _ => trkR2_starWeight_nonneg N h (X ω) j i
  exact trkR2_tail_of_moment hnonneg hX_ae hN hrhs hCm hqpos hq hmom

end VPFPChaos.Tracking.R2
