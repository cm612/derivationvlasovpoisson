module

public import VPFPChaos.Tracking.X2.MartingaleMajorant
public import VPFPChaos.Tracking.X2.DstarAssembly

/-!
# X2: asymptotic growth of the martingale budgets

This file records the deterministic growth bounds needed to fit the two
martingale majorants of `MartingaleMajorant.lean` into the six-part
`trkX2PartBound` contract:

* `trkX2_logMaxBudget_le`: the `L^r` budget of the maximal component
  `sqrt(H_J)` martingale is at most `C * log(e + N)` with a constant `C`
  depending only on `r` and the fixed variance scale `V = 2 * T`;
* `trkX2_gaussMomentBudget_pos` and `trkX2_gaussMomentBudget_le_mul_L`: the
  Gaussian maximal budget of the `sqrt(1 + E)` martingale is positive and at
  most `C * log(e + N)` (indeed already bounded independently of `N`).

No martingale or path-continuity hypothesis is used here; this is a purely
analytic estimate on the budget constants already defined in `MartingaleComp`
and `MartingaleTail`.
-/

@[expose] public section

namespace VPFPChaos.Tracking.X2

open VPFPChaos.Tracking.Interface CoulombCutoff MeasureTheory ProbabilityTheory Set Classical
open scoped NNReal ENNReal

/-- The Gaussian maximal budget is strictly positive for `r ≥ 1` and `V > 0`. -/
lemma trkX2_gaussMomentBudget_pos {r V : ℝ} (hr : 1 ≤ r) (hV : 0 < V) :
    0 < trkX2_gaussMomentBudget r V := by
  unfold trkX2_gaussMomentBudget
  apply Real.rpow_pos_of_pos
  unfold trkX2_gaussMaxMomentBound
  have hgamma : 0 < Real.Gamma (r / 2) := Real.Gamma_pos_of_pos (by linarith)
  have hpow : 0 < ((1 / (2 * V)) / 2) ^ (-(r / 2)) := by
    apply Real.rpow_pos_of_pos
    positivity
  have hr1 : (1 : ℝ) ^ r = 1 := Real.one_rpow r
  have h2r : 0 < (2 : ℝ) ^ r := Real.rpow_pos_of_pos (by norm_num) _
  have hbase : 0 < (r + 1) * 1 := by nlinarith
  positivity

/-- The log-threshold moment constant is bounded by a constant times `(log(e+N))^r`. -/
lemma trkX2_logMaxMomentBound_le_Lr {r V : ℝ} (hr : 1 ≤ r) (hV : 0 < V) (N : ℕ) :
    trkX2_logMaxMomentBound r V N ≤
      ((r + 1) * (1 + 2 * V) ^ r +
        2 * (r * 2 ^ r * (1 + 2 * V) ^ r +
          r * (1 / 2) * Real.Gamma (r / 2) * ((1 / (2 * V)) / 2) ^ (-(r / 2))))
        * (trkX2_L N) ^ r := by
  set L : ℝ := trkX2_L N with hLdef
  have hL1 : 1 ≤ L := by rw [hLdef]; exact trkX2_L_ge_one N
  have hL0 : 0 ≤ L := by linarith
  have hLr1 : 1 ≤ L ^ r := Real.one_le_rpow hL1 (by linarith)
  have hLr0 : 0 ≤ L ^ r := Real.rpow_nonneg hL0 r
  have hu0r : (trkX2_logMaxU0 V N) ^ r = (1 + 2 * V) ^ r * L ^ r := by
    unfold trkX2_logMaxU0
    rw [Real.mul_rpow (by positivity : (0 : ℝ) ≤ 1 + 2 * V) hL0]
  have hgamma : 0 ≤ Real.Gamma (r / 2) := (Real.Gamma_pos_of_pos (by linarith)).le
  have hpow0 : 0 ≤ ((1 / (2 * V)) / 2) ^ (-(r / 2)) := by
    apply Real.rpow_nonneg
    positivity
  have htail0 : 0 ≤ 2 * (r * (1 / 2) * Real.Gamma (r / 2) *
      ((1 / (2 * V)) / 2) ^ (-(r / 2))) := by positivity
  unfold trkX2_logMaxMomentBound
  rw [hu0r]
  set K : ℝ := (r + 1) * (1 + 2 * V) ^ r +
    2 * (r * 2 ^ r * (1 + 2 * V) ^ r +
      r * (1 / 2) * Real.Gamma (r / 2) * ((1 / (2 * V)) / 2) ^ (-(r / 2))) with hKdef
  have hexp : K * L ^ r = (r + 1) * ((1 + 2 * V) ^ r * L ^ r) +
      2 * (r * 2 ^ r * ((1 + 2 * V) ^ r * L ^ r)) +
      2 * (r * (1 / 2) * Real.Gamma (r / 2) * ((1 / (2 * V)) / 2) ^ (-(r / 2))) * L ^ r := by
    rw [hKdef]; ring
  rw [hexp]
  have hdiff : 0 ≤ 2 * (r * (1 / 2) * Real.Gamma (r / 2) *
      ((1 / (2 * V)) / 2) ^ (-(r / 2))) * (L ^ r - 1) :=
    mul_nonneg htail0 (sub_nonneg.mpr hLr1)
  linarith

/-- The `L^r` budget of the maximal component `sqrt(H_J)` martingale grows at most
linearly in `log(e + N)`, with a uniform constant depending only on `r` and `V`. -/
lemma trkX2_logMaxBudget_le {r V : ℝ} (hr : 1 ≤ r) (hV : 0 < V) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ,
      trkX2_logMaxBudget r V N ≤ C * trkX2_L N := by
  set K : ℝ := (r + 1) * (1 + 2 * V) ^ r +
    2 * (r * 2 ^ r * (1 + 2 * V) ^ r +
      r * (1 / 2) * Real.Gamma (r / 2) * ((1 / (2 * V)) / 2) ^ (-(r / 2))) with hKdef
  have hgamma : 0 < Real.Gamma (r / 2) := Real.Gamma_pos_of_pos (by linarith)
  have hpow : 0 < ((1 / (2 * V)) / 2) ^ (-(r / 2)) := by
    apply Real.rpow_pos_of_pos
    positivity
  have hKpos : 0 < K := by
    rw [hKdef]
    have hbase : 0 < (1 + 2 * V) ^ r := by positivity
    have h2r : 0 < (2 : ℝ) ^ r := Real.rpow_pos_of_pos (by norm_num) _
    positivity
  refine ⟨K ^ (1 / r), Real.rpow_pos_of_pos hKpos _, ?_⟩
  intro N
  set L : ℝ := trkX2_L N with hLdef
  have hL1 : 1 ≤ L := by rw [hLdef]; exact trkX2_L_ge_one N
  have hL0 : 0 ≤ L := by linarith
  have hmb := trkX2_logMaxMomentBound_le_Lr (r := r) (V := V) hr hV N
  have hpow := Real.rpow_le_rpow
    (trkX2_logMaxMomentBound_nonneg hr hV N) hmb (by positivity : 0 ≤ 1 / r)
  have hmul : (K * L ^ r) ^ (1 / r) = K ^ (1 / r) * L := by
    rw [Real.mul_rpow hKpos.le (Real.rpow_nonneg hL0 r)]
    congr 1
    rw [← Real.rpow_mul hL0]
    have hmulr : r * (1 / r) = 1 := by
      field_simp [ne_of_gt (by linarith : 0 < r)]
    rw [hmulr, Real.rpow_one]
  unfold trkX2_logMaxBudget
  calc (trkX2_logMaxMomentBound r V N) ^ (1 / r)
      ≤ (K * L ^ r) ^ (1 / r) := hpow
    _ = K ^ (1 / r) * L := hmul

/-- The Gaussian maximal budget is uniformly bounded by a positive constant,
and hence also by `C * log(e + N)` for every `N`. -/
lemma trkX2_gaussMomentBudget_le_mul_L {r V : ℝ} (hr : 1 ≤ r) (hV : 0 < V) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ,
      trkX2_gaussMomentBudget r V ≤ C * trkX2_L N := by
  refine ⟨trkX2_gaussMomentBudget r V, trkX2_gaussMomentBudget_pos hr hV, ?_⟩
  intro N
  have hL1 : 1 ≤ trkX2_L N := trkX2_L_ge_one N
  exact le_mul_of_one_le_right (trkX2_gaussMomentBudget_pos hr hV).le hL1

end VPFPChaos.Tracking.X2
