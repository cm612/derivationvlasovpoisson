module

public import VPFPChaos.Infra.Dynkin.Formula

/-!
# Clock and stopped cumulative-rate identities for a general stopped system

Auxiliary facts used to pass from a positive killing rate to a bounded signed rate on a
`StoppedSys` with arbitrary stopping time.  The stopped clock is the integral of the live
indicator; after the stopping time it is constant, exactly as the cumulative rate is.
-/

@[expose] public section

namespace VPFPChaos.Tracking.X2

open VPFPChaos.Dynkin CoulombCutoff MeasureTheory ProbabilityTheory Filter Topology Set Classical
open scoped NNReal ENNReal

variable {U : Type*} [MeasurableSpace U] {N : ℕ}

/-- Bounded measurable real functions on a compact interval are interval integrable. -/
lemma trkX2_intervalIntegrable_of_bound {f : ℝ → ℝ} {C : ℝ}
    (hf : Measurable f) (hb : ∀ u, |f u| ≤ C) (a b : ℝ) :
    IntervalIntegrable f volume a b := by
  refine IntervalIntegrable.mono_fun' (intervalIntegrable_const (c := C))
    hf.aestronglyMeasurable (ae_of_all _ fun u => ?_)
  change ‖f u‖ ≤ C
  rw [Real.norm_eq_abs]
  exact hb u

/-- The stopped clock `∫ 1_{u < ζ} du` as a function of the path. -/
noncomputable def trkX2_stopClock {k : ℕ} (hk : k ≤ N) {σ : ℝ} {ν : Measure U}
    {W : Measure C(ℝ≥0, Pos)} {ζ : Samp U N → ℝ≥0∞}
    {Z : ℝ≥0 → Samp U N → Fin k → Phase} {b : ℝ≥0 → Samp U N → Fin k → Pos}
    {C M : ℝ} (_hS : StoppedSys hk σ ν W ζ Z b C M) (r : ℝ≥0) (p : Samp U N) : ℝ :=
  ∫ u in (0 : ℝ)..(r : ℝ), (if live (ζ p) u then (1 : ℝ) else 0)

/-- Definition unfolding of the stopped clock. -/
lemma trkX2_stopClock_def {k : ℕ} (hk : k ≤ N) {σ : ℝ} {ν : Measure U}
    {W : Measure C(ℝ≥0, Pos)} {ζ : Samp U N → ℝ≥0∞}
    {Z : ℝ≥0 → Samp U N → Fin k → Phase} {b : ℝ≥0 → Samp U N → Fin k → Pos}
    {C M : ℝ} (hS : StoppedSys hk σ ν W ζ Z b C M) (r : ℝ≥0) (p : Samp U N) :
    trkX2_stopClock hk hS r p =
      ∫ u in (0 : ℝ)..(r : ℝ), (if live (ζ p) u then (1 : ℝ) else 0) := rfl

/-- The stopped clock is nonnegative. -/
lemma trkX2_stopClock_nonneg {k : ℕ} (hk : k ≤ N) {σ : ℝ} {ν : Measure U}
    {W : Measure C(ℝ≥0, Pos)} {ζ : Samp U N → ℝ≥0∞}
    {Z : ℝ≥0 → Samp U N → Fin k → Phase} {b : ℝ≥0 → Samp U N → Fin k → Pos}
    {C M : ℝ} (hS : StoppedSys hk σ ν W ζ Z b C M) (r : ℝ≥0) (p : Samp U N) :
    0 ≤ trkX2_stopClock hk hS r p := by
  rw [trkX2_stopClock_def]
  refine intervalIntegral.integral_nonneg (by positivity) fun u _ => ?_
  split_ifs <;> norm_num

/-- The stopped clock is at most the elapsed time. -/
lemma trkX2_stopClock_le {k : ℕ} (hk : k ≤ N) {σ : ℝ} {ν : Measure U}
    {W : Measure C(ℝ≥0, Pos)} {ζ : Samp U N → ℝ≥0∞}
    {Z : ℝ≥0 → Samp U N → Fin k → Phase} {b : ℝ≥0 → Samp U N → Fin k → Pos}
    {C M : ℝ} (hS : StoppedSys hk σ ν W ζ Z b C M) (r : ℝ≥0) (p : Samp U N) :
    trkX2_stopClock hk hS r p ≤ (r : ℝ) := by
  rw [trkX2_stopClock_def]
  have h := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := (0 : ℝ)) (b := (r : ℝ)) (C := (1 : ℝ))
    (f := fun u : ℝ => (if live (ζ p) u then (1 : ℝ) else 0))
    (fun u _ => by split_ifs <;> norm_num)
  have hnn : 0 ≤ (∫ u in (0 : ℝ)..(r : ℝ),
      (if live (ζ p) u then (1 : ℝ) else 0)) :=
    intervalIntegral.integral_nonneg r.2 fun u _ => by split_ifs <;> norm_num
  rw [Real.norm_eq_abs, abs_of_nonneg hnn] at h
  simpa [sub_zero, abs_of_nonneg r.2] using h

/-- If the path is still live at time `r`, the stopped clock equals `r`. -/
lemma trkX2_stopClock_eq_of_live {k : ℕ} (hk : k ≤ N) {σ : ℝ} {ν : Measure U}
    {W : Measure C(ℝ≥0, Pos)} {ζ : Samp U N → ℝ≥0∞}
    {Z : ℝ≥0 → Samp U N → Fin k → Phase} {b : ℝ≥0 → Samp U N → Fin k → Pos}
    {C M : ℝ} (hS : StoppedSys hk σ ν W ζ Z b C M) {r : ℝ≥0} {p : Samp U N}
    (hr : (r : ℝ≥0∞) < ζ p) :
    trkX2_stopClock hk hS r p = (r : ℝ) := by
  rw [trkX2_stopClock_def]
  trans ∫ u in (0 : ℝ)..(r : ℝ), (1 : ℝ)
  · refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [Measure.ae_ne (volume : Measure ℝ) (r : ℝ)] with u hune hu
    rw [Set.uIoc_of_le (show (0 : ℝ) ≤ (r : ℝ) from r.2)] at hu
    have hu_lt : u < (r : ℝ) := lt_of_le_of_ne hu.2 hune
    have hnn : u.toNNReal < r := by
      rw [← NNReal.coe_lt_coe, Real.coe_toNNReal u (le_trans le_rfl hu.1.le)]
      exact hu_lt
    have hlive : live (ζ p) u := (ENNReal.coe_lt_coe.mpr hnn).trans hr
    simp [hlive]
  · simp [sub_zero]

/-- Once the stopping time has elapsed, the stopped clock equals `ζ` (as a real). -/
lemma trkX2_stopClock_eq_of_stopped {k : ℕ} (hk : k ≤ N) {σ : ℝ} {ν : Measure U}
    {W : Measure C(ℝ≥0, Pos)} {ζ : Samp U N → ℝ≥0∞}
    {Z : ℝ≥0 → Samp U N → Fin k → Phase} {b : ℝ≥0 → Samp U N → Fin k → Pos}
    {C M : ℝ} (hS : StoppedSys hk σ ν W ζ Z b C M) {r : ℝ≥0} {p : Samp U N}
    (hr : ¬ (r : ℝ≥0∞) < ζ p) :
    trkX2_stopClock hk hS r p = (ζ p).toReal := by
  have hne : ζ p ≠ ⊤ := ne_top_of_le_ne_top ENNReal.coe_ne_top (not_lt.mp hr)
  let τ : ℝ≥0 := (ζ p).toNNReal
  have hτlt : (τ : ℝ≥0∞) = ζ p := ENNReal.coe_toNNReal hne
  have hτle : τ ≤ r := by
    rw [← ENNReal.coe_le_coe, hτlt]
    exact not_lt.mp hr
  have hτcoe : (τ : ℝ) = (ζ p).toReal := by
    exact ENNReal.coe_toNNReal_eq_toReal (ζ p)
  let f : ℝ → ℝ := fun u => (if live (ζ p) u then (1 : ℝ) else 0)
  have hfmeas : Measurable f := by
    classical
    refine Measurable.ite ?_ measurable_const measurable_const
    exact measurableSet_lt (Measurable.coe_nnreal_ennreal measurable_real_toNNReal) measurable_const
  have hfint : IntervalIntegrable f volume 0 (r : ℝ) :=
    trkX2_intervalIntegrable_of_bound (C := 1) hfmeas (fun u => by
      dsimp [f]; split_ifs <;> norm_num) 0 (r : ℝ)
  have hsplit : (∫ u in (0 : ℝ)..(r : ℝ), f u) =
      (∫ u in (0 : ℝ)..(τ : ℝ), f u) + (∫ u in (τ : ℝ)..(r : ℝ), f u) := by
    have h1 : IntervalIntegrable f volume 0 (τ : ℝ) :=
      trkX2_intervalIntegrable_of_bound (C := 1) hfmeas (fun u => by
        dsimp [f]; split_ifs <;> norm_num) 0 (τ : ℝ)
    have h2 : IntervalIntegrable f volume (τ : ℝ) (r : ℝ) :=
      trkX2_intervalIntegrable_of_bound (C := 1) hfmeas (fun u => by
        dsimp [f]; split_ifs <;> norm_num) (τ : ℝ) (r : ℝ)
    exact (intervalIntegral.integral_add_adjacent_intervals h1 h2).symm
  have hleft : (∫ u in (0 : ℝ)..(τ : ℝ), f u) = (τ : ℝ) := by
    trans ∫ u in (0 : ℝ)..(τ : ℝ), (1 : ℝ)
    · refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [Measure.ae_ne (volume : Measure ℝ) (τ : ℝ)] with u hune hu
      rw [Set.uIoc_of_le (show (0 : ℝ) ≤ (τ : ℝ) from τ.2)] at hu
      have hu_lt : u < (τ : ℝ) := lt_of_le_of_ne hu.2 hune
      have hnn : u.toNNReal < τ := by
        rw [← NNReal.coe_lt_coe, Real.coe_toNNReal u (le_trans le_rfl hu.1.le)]
        exact hu_lt
      have hlive : live (ζ p) u := by
        rw [live, ← hτlt]
        exact ENNReal.coe_lt_coe.mpr hnn
      simp [f, hlive]
    · simp [sub_zero]
  have hright : (∫ u in (τ : ℝ)..(r : ℝ), f u) = 0 := by
    refine intervalIntegral.integral_zero_ae ?_
    filter_upwards [Measure.ae_ne (volume : Measure ℝ) (τ : ℝ)] with u hune hu
    rw [Set.uIoc_of_le (by exact_mod_cast hτle)] at hu
    have hlt : (τ : ℝ) < u := hu.1
    have hnn : τ < u.toNNReal := by
      rw [← NNReal.coe_lt_coe, Real.coe_toNNReal u (le_trans (NNReal.coe_nonneg _) hlt.le)]
      exact hlt
    have hnot : ¬ live (ζ p) u := by
      rw [live, ← hτlt]
      exact not_lt.mpr (ENNReal.coe_le_coe.mpr hnn.le)
    simp [f, hnot]
  rw [trkX2_stopClock_def, hsplit, hleft, hright, add_zero, hτcoe]

/-- A stopping time truncated at `t` is `filt t`-measurable. -/
private lemma trkX2_min_stop_measurable {ζ : Samp U N → ℝ≥0∞} (hζ : IsStopTime ζ) (t : ℝ≥0) :
    Measurable[filt (U := U) (N := N) t] (fun p => min (t : ℝ≥0∞) (ζ p)) := by
  refine measurable_of_Iic fun x => ?_
  by_cases hx : (t : ℝ≥0∞) ≤ x
  · have hu : (fun p => min (t : ℝ≥0∞) (ζ p)) ⁻¹' Iic x = univ := by
      ext p
      simp only [mem_preimage, mem_Iic, mem_univ, iff_true]
      exact (min_le_left _ _).trans hx
    rw [hu]
    exact MeasurableSet.univ
  · push Not at hx
    have hxt : x ≠ ⊤ := ne_top_of_lt (lt_of_lt_of_le hx le_top)
    obtain ⟨x', rfl⟩ : ∃ x' : ℝ≥0, x = (x' : ℝ≥0∞) :=
      ⟨x.toNNReal, (ENNReal.coe_toNNReal hxt).symm⟩
    have hx't : x' ≤ t := (ENNReal.coe_lt_coe.1 hx).le
    have hset : (fun p => min (t : ℝ≥0∞) (ζ p)) ⁻¹' Iic (x' : ℝ≥0∞) =
        {p | ζ p ≤ (x' : ℝ≥0∞)} := by
      ext p
      simp only [mem_preimage, mem_Iic, mem_setOf_eq]
      constructor
      · intro h
        rcases min_le_iff.1 h with h1 | h1
        · exact absurd h1 (not_le.2 hx)
        · exact h1
      · intro h
        exact (min_le_right _ _).trans h
    rw [hset]
    exact (filt_mono hx't) _ (hζ x')

/-- The stopped clock equals the truncated real stopping time and is `filt t`-measurable. -/
lemma trkX2_stopClock_eq_min {k : ℕ} (hk : k ≤ N) {σ : ℝ} {ν : Measure U}
    {W : Measure C(ℝ≥0, Pos)} {ζ : Samp U N → ℝ≥0∞}
    {Z : ℝ≥0 → Samp U N → Fin k → Phase} {b : ℝ≥0 → Samp U N → Fin k → Pos}
    {C M : ℝ} (hS : StoppedSys hk σ ν W ζ Z b C M) (r : ℝ≥0) (p : Samp U N) :
    trkX2_stopClock hk hS r p = (min (r : ℝ≥0∞) (ζ p)).toReal := by
  by_cases hr : (r : ℝ≥0∞) < ζ p
  · rw [trkX2_stopClock_eq_of_live hk hS hr, min_eq_left hr.le, ENNReal.coe_toReal]
  · rw [trkX2_stopClock_eq_of_stopped hk hS hr, min_eq_right (not_lt.mp hr)]

/-- The stopped clock at time `r` is `filt r`-measurable. -/
lemma trkX2_stopClock_adapted {k : ℕ} (hk : k ≤ N) {σ : ℝ} {ν : Measure U}
    {W : Measure C(ℝ≥0, Pos)} {ζ : Samp U N → ℝ≥0∞}
    {Z : ℝ≥0 → Samp U N → Fin k → Phase} {b : ℝ≥0 → Samp U N → Fin k → Pos}
    {C M : ℝ} (hS : StoppedSys hk σ ν W ζ Z b C M) (r : ℝ≥0) :
    Measurable[filt (U := U) (N := N) r] (trkX2_stopClock hk hS r) := by
  have hfun : trkX2_stopClock hk hS r =
      fun p => (min (r : ℝ≥0∞) (ζ p)).toReal := by
    funext p
    exact trkX2_stopClock_eq_min hk hS r p
  rw [hfun]
  exact ENNReal.measurable_toReal.comp (trkX2_min_stop_measurable hS.stop r)

/-- The cumulative rate is constant after the stopping time. -/
lemma trkX2_rate_const_of_stopped {k : ℕ} (hk : k ≤ N) {σ : ℝ} {ν : Measure U}
    {W : Measure C(ℝ≥0, Pos)} {ζ : Samp U N → ℝ≥0∞}
    {Z : ℝ≥0 → Samp U N → Fin k → Phase} {b : ℝ≥0 → Samp U N → Fin k → Pos}
    {C M : ℝ} (hS : StoppedSys hk σ ν W ζ Z b C M)
    {c : ℝ≥0 → Samp U N → ℝ} {A : ℝ≥0 → Samp U N → ℝ}
    (hcm : Measurable fun q : ℝ≥0 × Samp U N => c q.1 q.2) {Cc : ℝ}
    (hcb : ∀ u p, |c u p| ≤ Cc)
    (hAdef : ∀ p (t : ℝ≥0), A t p = ∫ u in (0 : ℝ)..(t : ℝ),
      (if live (ζ p) u then c u.toNNReal p else 0))
    {r : ℝ≥0} {p : Samp U N} (hr : ¬ (r : ℝ≥0∞) < ζ p) :
    A r p = A (ζ p).toNNReal p := by
  have hne : ζ p ≠ ⊤ := ne_top_of_le_ne_top ENNReal.coe_ne_top (not_lt.mp hr)
  let τ : ℝ≥0 := (ζ p).toNNReal
  have hτeq : (τ : ℝ≥0∞) = ζ p := ENNReal.coe_toNNReal hne
  have hτle : τ ≤ r := by
    rw [← ENNReal.coe_le_coe, hτeq]
    exact not_lt.mp hr
  let f : ℝ → ℝ := fun u => (if live (ζ p) u then c u.toNNReal p else 0)
  have hfmeas : Measurable f := by
    classical
    refine Measurable.ite ?_ ?_ measurable_const
    · exact measurableSet_lt (Measurable.coe_nnreal_ennreal measurable_real_toNNReal) measurable_const
    · exact hcm.comp ((measurable_real_toNNReal.comp measurable_id).prodMk measurable_const)
  have hbdd : ∀ u, |f u| ≤ Cc := fun u => by
    dsimp [f]; split_ifs
    · exact hcb (u.toNNReal) p
    · have h0 : 0 ≤ Cc := le_trans (abs_nonneg (c 0 p)) (hcb 0 p)
      simpa using h0
  have hfint : IntervalIntegrable f volume 0 (r : ℝ) :=
    trkX2_intervalIntegrable_of_bound hfmeas hbdd 0 (r : ℝ)
  have hsplit : (∫ u in (0 : ℝ)..(r : ℝ), f u) =
      (∫ u in (0 : ℝ)..(τ : ℝ), f u) + (∫ u in (τ : ℝ)..(r : ℝ), f u) := by
    have h1 : IntervalIntegrable f volume 0 (τ : ℝ) :=
      trkX2_intervalIntegrable_of_bound hfmeas hbdd 0 (τ : ℝ)
    have h2 : IntervalIntegrable f volume (τ : ℝ) (r : ℝ) :=
      trkX2_intervalIntegrable_of_bound hfmeas hbdd (τ : ℝ) (r : ℝ)
    exact (intervalIntegral.integral_add_adjacent_intervals h1 h2).symm
  have hzero : (∫ u in (τ : ℝ)..(r : ℝ), f u) = 0 := by
    refine intervalIntegral.integral_zero_ae ?_
    filter_upwards [Measure.ae_ne (volume : Measure ℝ) (τ : ℝ)] with u hune hu
    rw [Set.uIoc_of_le (by exact_mod_cast hτle)] at hu
    have hlt : (τ : ℝ) < u := hu.1
    have hnn : τ < u.toNNReal := by
      rw [← NNReal.coe_lt_coe, Real.coe_toNNReal u (le_trans (NNReal.coe_nonneg _) hlt.le)]
      exact hlt
    have hnot : ¬ live (ζ p) u := by
      rw [live, ← hτeq]
      exact not_lt.mpr (ENNReal.coe_le_coe.mpr hnn.le)
    simp [f, hnot]
  rw [hAdef p r, hAdef p τ, hsplit, hzero, add_zero]

end VPFPChaos.Tracking.X2
