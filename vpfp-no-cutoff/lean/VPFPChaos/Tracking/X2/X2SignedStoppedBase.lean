module

public import VPFPChaos.Tracking.X2.X2ParamDeriv
public import VPFPChaos.Tracking.X2.DynkinClock
public import VPFPChaos.Tracking.X2.DynkinSigned
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# X2: signed killed Dynkin identity for a general stopping time

The unstopped signed identity of `DynkinSigned.lean` is extended to a system
`StoppedSys hk σ ν W ζ Z b C M` stopped at an arbitrary stopping time `ζ`.
The shift by a constant killing rate reduces the identity to the production
nonnegative `dynkin_killed`; the shift is removed by complex analyticity in the
shift parameter (entire parameter integral vanishing on a half-line).
-/

@[expose] public section

namespace VPFPChaos.Tracking.X2

open VPFPChaos.Dynkin CoulombCutoff MeasureTheory ProbabilityTheory Filter Topology Set Classical
open scoped NNReal ENNReal

/-- A stopping time is measurable in the ambient σ-algebra. -/
lemma trkX2_measurable_stopTime' {U : Type*} [MeasurableSpace U] {N : ℕ}
    {ζ : Samp U N → ℝ≥0∞} (hζ : IsStopTime ζ) : Measurable ζ := by
  refine measurable_of_Iic fun x => ?_
  by_cases hx : x = ⊤
  · subst hx
    simp
  · have hx' : x = ((x.toNNReal : ℝ≥0) : ℝ≥0∞) := (ENNReal.coe_toNNReal hx).symm
    have hs : MeasurableSet ({p | ζ p ≤ (x.toNNReal : ℝ≥0∞)}) :=
      Dynkin.filt_le _ _ (hζ _)
    rw [hx']
    exact hs

/-- Joint measurability of the live set in `(u, p)` with `u : ℝ≥0`. -/
lemma trkX2_measurableSet_live_nn {U : Type*} [MeasurableSpace U] {N : ℕ}
    {ζ : Samp U N → ℝ≥0∞} (hζ : IsStopTime ζ) :
    MeasurableSet {q : ℝ≥0 × Samp U N | live (ζ q.2) (q.1 : ℝ)} := by
  have heq : {q : ℝ≥0 × Samp U N | live (ζ q.2) (q.1 : ℝ)}
      = {q : ℝ≥0 × Samp U N | (q.1 : ℝ≥0∞) < ζ q.2} := by
    ext q
    simp [live, Real.toNNReal_coe]
  rw [heq]
  exact measurableSet_lt measurable_fst.coe_nnreal_ennreal
    ((trkX2_measurable_stopTime' hζ).comp measurable_snd)

/-- Joint measurability of the live set in `(u, p)` with `u : ℝ`. -/
lemma trkX2_measurableSet_live_real {U : Type*} [MeasurableSpace U] {N : ℕ}
    {ζ : Samp U N → ℝ≥0∞} (hζ : IsStopTime ζ) :
    MeasurableSet {q : ℝ × Samp U N | live (ζ q.2) q.1} := by
  have heq : {q : ℝ × Samp U N | live (ζ q.2) q.1}
      = {q : ℝ × Samp U N | (q.1.toNNReal : ℝ≥0∞) < ζ q.2} := rfl
  rw [heq]
  exact measurableSet_lt
    (measurable_real_toNNReal.comp measurable_fst).coe_nnreal_ennreal
    ((trkX2_measurable_stopTime' hζ).comp measurable_snd)

/-- The shifted cumulative rate `A + x * S` together with the shifted nonnegative
rate `c + x` is a production `KillRate` when `x ≥ max Cc 0`. -/
lemma trkX2_killRate_shift {U : Type*} [MeasurableSpace U] {k N : ℕ} {hk : k ≤ N} {σ : ℝ}
    {ν : Measure U} {W : Measure C(ℝ≥0, Pos)}
    {ζ : Samp U N → ℝ≥0∞} {Z : ℝ≥0 → Samp U N → Fin k → Phase}
    {b : ℝ≥0 → Samp U N → Fin k → Pos} {C M : ℝ} (hS : StoppedSys hk σ ν W ζ Z b C M)
    {c : ℝ≥0 → Samp U N → ℝ} {Cc : ℝ} (hCc : 0 ≤ Cc)
    (hcm : Measurable fun q : ℝ≥0 × Samp U N => c q.1 q.2)
    (hcb : ∀ u p, |c u p| ≤ Cc)
    {A : ℝ≥0 → Samp U N → ℝ}
    (hAdef : ∀ p (t : ℝ≥0), A t p = ∫ u in (0 : ℝ)..(t : ℝ),
      if live (ζ p) u then c u.toNNReal p else 0)
    (hAad : ∀ t, Measurable[filt (U := U) (N := N) t] (A t))
    {x : ℝ} (hx : max Cc 0 ≤ x) :
    KillRate ζ
      (fun u p => c u p + x)
      (Cc + x)
      (fun r p => A r p + x * trkX2_stopClock hk hS r p) := by
  have hx0 : 0 ≤ x := le_trans (le_max_right _ _) hx
  have hxC : Cc ≤ x := le_trans (le_max_left _ _) hx
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro u p
    have := (abs_le.mp (hcb u p)).1
    linarith
  · intro u p
    have := (abs_le.mp (hcb u p)).2
    linarith
  · exact hcm.add measurable_const
  · intro p r
    have hgmeas : Measurable fun u : ℝ => (if live (ζ p) u then c u.toNNReal p else 0) := by
      exact Measurable.ite (Dynkin.measurableSet_live (ζ p))
        (hcm.comp (measurable_real_toNNReal.prodMk measurable_const)) measurable_const
    have h1 : IntervalIntegrable (fun u : ℝ =>
        if live (ζ p) u then c u.toNNReal p else 0) volume 0 (r : ℝ) :=
      trkX2_intervalIntegrable_of_bound hgmeas (fun u => by
        split_ifs with h
        · exact hcb u.toNNReal p
        · have : (0 : ℝ) ≤ Cc := hCc
          simpa using this) 0 (r : ℝ)
    have hg1meas : Measurable fun u : ℝ => (if live (ζ p) u then (1 : ℝ) else 0) := by
      exact Measurable.ite (Dynkin.measurableSet_live (ζ p)) measurable_const measurable_const
    have h2 : IntervalIntegrable (fun u : ℝ =>
        x * (if live (ζ p) u then (1 : ℝ) else 0)) volume 0 (r : ℝ) :=
      trkX2_intervalIntegrable_of_bound (C := |x|) (hg1meas.const_mul x) (fun u => by
        have hxabs : 0 ≤ |x| := abs_nonneg x
        split_ifs with h
        · simp
        · simp) 0 (r : ℝ)
    calc A r p + x * trkX2_stopClock hk hS r p
        = (∫ u in (0 : ℝ)..(r : ℝ),
              if live (ζ p) u then c u.toNNReal p else 0)
            + x * (∫ u in (0 : ℝ)..(r : ℝ),
              if live (ζ p) u then (1 : ℝ) else 0) := by
              rw [hAdef p r, trkX2_stopClock_def hk hS r p]
      _ = (∫ u in (0 : ℝ)..(r : ℝ),
              if live (ζ p) u then c u.toNNReal p else 0)
            + (∫ u in (0 : ℝ)..(r : ℝ),
              x * (if live (ζ p) u then (1 : ℝ) else 0)) := by
              rw [← intervalIntegral.integral_const_mul]
      _ = ∫ u in (0 : ℝ)..(r : ℝ),
            ((if live (ζ p) u then c u.toNNReal p else 0)
              + x * (if live (ζ p) u then (1 : ℝ) else 0)) :=
              (intervalIntegral.integral_add h1 h2).symm
      _ = ∫ u in (0 : ℝ)..(r : ℝ),
            if live (ζ p) u then c u.toNNReal p + x else 0 := by
              refine intervalIntegral.integral_congr fun u _ => ?_
              by_cases h : live (ζ p) u <;> simp [h]
  · intro r
    have hA' := hAad r
    have hSs := VPFPChaos.Tracking.X2.trkX2_stopClock_adapted hk hS r
    exact hA'.add (measurable_const.mul hSs)
