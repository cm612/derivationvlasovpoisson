module

public import VPFPChaos.Tracking.Interface.A3
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.MeasureTheory.Covering.Vitali
public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Analysis.Real.Pi.Bounds

/-!
# A3 support: the centred Hardy–Littlewood maximal function on `ℝ³`

We define the centred maximal function using rational radii (open balls) so that it is
immediately measurable, prove that it dominates averages over balls of arbitrary radius,
and prove the weak `(1,1)` estimate via Mathlib's Vitali covering theorem and the strong
`L^p` estimate (`p > 1`) by a good-lambda argument.
-/

@[expose] public section

noncomputable section

namespace VPFPChaos.Tracking.A3

open CoulombCutoff MeasureTheory Set Metric
open scoped NNReal ENNReal Pointwise Topology

/-- Average of `f` over the open ball `ball x r`, in `[0,∞]`. -/
noncomputable def trkA3_avg (f : Pos → ℝ≥0∞) (x : Pos) (r : ℝ) : ℝ≥0∞ :=
  (volume (ball x r))⁻¹ * ∫⁻ y in ball x r, f y

/-- The centred Hardy–Littlewood maximal function, defined as the supremum of averages
over open balls with rational radius. -/
noncomputable def trkA3_M (f : Pos → ℝ≥0∞) (x : Pos) : ℝ≥0∞ :=
  ⨆ (q : ℚ) (_ : 0 < (q : ℝ)), trkA3_avg f x (q : ℝ)

/-- Measurability of the parametrised ball average. -/
lemma trkA3_avg_measurable {f : Pos → ℝ≥0∞} (hf : Measurable f) {r : ℝ} (hr : 0 < r) :
    Measurable (fun x : Pos => trkA3_avg f x r) := by
  have huncurry : Measurable (Function.uncurry fun (x y : Pos) =>
      if dist y x < r then f y else (0 : ℝ≥0∞)) := by
    have hset : MeasurableSet {p : Pos × Pos | dist p.2 p.1 < r} := by
      have hcont : Continuous (fun p : Pos × Pos => dist p.2 p.1) := by fun_prop
      exact isOpen_lt hcont continuous_const |>.measurableSet
    exact Measurable.ite hset (hf.comp measurable_snd) measurable_const
  have hmeas : Measurable (fun x : Pos => ∫⁻ y : Pos,
      (if dist y x < r then f y else (0 : ℝ≥0∞)) ∂(volume : Measure Pos)) :=
    huncurry.lintegral_prod_right (ν := (volume : Measure Pos))
  have heq : (fun x : Pos => ∫⁻ y in ball x r, f y ∂(volume : Measure Pos)) =
      fun x : Pos => ∫⁻ y : Pos,
        (if dist y x < r then f y else (0 : ℝ≥0∞)) ∂(volume : Measure Pos) := by
    funext x
    rw [← lintegral_indicator measurableSet_ball (μ := (volume : Measure Pos)) f]
    refine lintegral_congr fun y => ?_
    have hmem : y ∈ ball x r ↔ dist y x < r := by rw [mem_ball, dist_comm]
    by_cases hy : dist y x < r
    · have hb : y ∈ ball x r := hmem.mpr hy
      simp [Set.indicator, hb, hy]
    · have hb : y ∉ ball x r := fun h => hy (hmem.mp h)
      simp [Set.indicator, hb, hy]
  have hfun : (fun x : Pos => trkA3_avg f x r) =
      fun x : Pos => (volume (ball (0 : Pos) r))⁻¹ *
        ∫⁻ y : Pos, (if dist y x < r then f y else (0 : ℝ≥0∞)) ∂(volume : Measure Pos) := by
    funext x
    simp only [trkA3_avg]
    rw [EuclideanSpace.volume_ball_fin_three x r,
      EuclideanSpace.volume_ball_fin_three (0 : Pos) r]
    rw [congrFun heq x]
  rw [hfun]
  exact measurable_const.mul hmeas

/-- The maximal function is measurable. -/
lemma trkA3_M_measurable {f : Pos → ℝ≥0∞} (hf : Measurable f) :
    Measurable (trkA3_M f) := by
  unfold trkA3_M
  refine Measurable.iSup fun q : ℚ => ?_
  by_cases hq : 0 < (q : ℝ)
  · have hfun : (fun x : Pos => ⨆ (_ : 0 < (q : ℝ)), trkA3_avg f x (q : ℝ)) =
        fun x : Pos => trkA3_avg f x (q : ℝ) := by
      funext x
      simp [hq]
    rw [hfun]
    exact trkA3_avg_measurable hf hq
  · have hfun : (fun x : Pos => ⨆ (_ : 0 < (q : ℝ)), trkA3_avg f x (q : ℝ)) =
        fun _ : Pos => (0 : ℝ≥0∞) := by
      funext x
      simp [hq]
    rw [hfun]
    exact measurable_const

/-- Volume of a ball in `ℝ³` is monotone in the radius. -/
lemma trkA3_volume_ball_mono {x : Pos} {r s : ℝ} (h : r ≤ s) :
    volume (ball x r) ≤ volume (ball x s) := by
  rw [EuclideanSpace.volume_ball_fin_three x r, EuclideanSpace.volume_ball_fin_three x s]
  gcongr

/-- The maximal function dominates averages over balls of arbitrary positive radius. -/
lemma trkA3_avg_le_M {f : Pos → ℝ≥0∞} (hf : Measurable f) (x : Pos) {r : ℝ} (hr : 0 < r) :
    trkA3_avg f x r ≤ trkA3_M f x := by
  set S : ℝ≥0∞ := trkA3_M f x with hSdef
  let I : Type := {q : ℚ // 0 < (q : ℝ) ∧ (q : ℝ) < r}
  -- integrals over the increasing rational balls have supremum equal to the integral over
  -- the ball of radius `r`
  have hNsup : (∫⁻ y in ball x r, f y ∂(volume : Measure Pos)) =
      ⨆ q : I, ∫⁻ y in ball x (q.1 : ℝ), f y ∂(volume : Measure Pos) := by
    have hind : ∀ q : I,
        Measurable ((ball x (q.1 : ℝ)).indicator f : Pos → ℝ≥0∞) := fun q =>
      hf.indicator measurableSet_ball
    have hdir : Directed (· ≤ ·) (fun q : I =>
        ((ball x (q.1 : ℝ)).indicator f : Pos → ℝ≥0∞)) := by
      intro q1 q2
      have hcast : ((max q1.1 q2.1 : ℚ) : ℝ) = max (q1.1 : ℝ) (q2.1 : ℝ) := by
        push_cast
        rfl
      refine ⟨⟨max q1.1 q2.1, ?_, ?_⟩, ?_, ?_⟩
      · rw [hcast]
        exact lt_of_lt_of_le q1.2.1 (le_max_left _ _)
      · rw [hcast]
        exact max_lt q1.2.2 q2.2.2
      · intro y
        have hle : ball x (q1.1 : ℝ) ⊆ ball x ((max q1.1 q2.1 : ℚ) : ℝ) := by
          apply ball_subset_ball
          rw [hcast]
          exact le_max_left _ _
        by_cases h1 : y ∈ ball x (q1.1 : ℝ)
        · have h2 : y ∈ ball x ((max q1.1 q2.1 : ℚ) : ℝ) := hle h1
          have h1d : dist y x < (q1.1 : ℝ) := by simpa [mem_ball, dist_comm] using h1
          have h2d : dist y x < ((max q1.1 q2.1 : ℚ) : ℝ) := by
            simpa [mem_ball, dist_comm] using h2
          simp [Set.indicator, h1d, h2d]
        · by_cases h2 : y ∈ ball x ((max q1.1 q2.1 : ℚ) : ℝ)
          · have h2d : dist y x < ((max q1.1 q2.1 : ℚ) : ℝ) := by
              simpa [mem_ball, dist_comm] using h2
            simp [Set.indicator, h1, h2, h2d]
          · simp [Set.indicator, h1, h2]
      · intro y
        have hle : ball x (q2.1 : ℝ) ⊆ ball x ((max q1.1 q2.1 : ℚ) : ℝ) := by
          apply ball_subset_ball
          rw [hcast]
          exact le_max_right _ _
        by_cases h2 : y ∈ ball x (q2.1 : ℝ)
        · have hm : y ∈ ball x ((max q1.1 q2.1 : ℚ) : ℝ) := hle h2
          have h2d : dist y x < (q2.1 : ℝ) := by simpa [mem_ball, dist_comm] using h2
          have hmd : dist y x < ((max q1.1 q2.1 : ℚ) : ℝ) := by
            simpa [mem_ball, dist_comm] using hm
          simp [Set.indicator, h2d, hmd]
        · by_cases hm : y ∈ ball x ((max q1.1 q2.1 : ℚ) : ℝ)
          · have hmd : dist y x < ((max q1.1 q2.1 : ℚ) : ℝ) := by
              simpa [mem_ball, dist_comm] using hm
            simp [Set.indicator, h2, hm, hmd]
          · simp [Set.indicator, h2, hm]
    have hsup := lintegral_iSup_directed (μ := (volume : Measure Pos))
      (fun q : I => (hind q).aemeasurable) hdir
    calc (∫⁻ y in ball x r, f y ∂(volume : Measure Pos))
        = ∫⁻ y : Pos, (ball x r).indicator f y ∂(volume : Measure Pos) :=
          (lintegral_indicator measurableSet_ball (μ := (volume : Measure Pos)) f).symm
      _ = ∫⁻ y : Pos, ⨆ q : I, (ball x (q.1 : ℝ)).indicator f y
            ∂(volume : Measure Pos) := by
          refine lintegral_congr fun y => ?_
          by_cases hy : y ∈ ball x r
          · have hmem : dist y x < r := by simpa [mem_ball, dist_comm] using hy
            obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hmem
            have hqpos : 0 < (q : ℝ) := lt_of_le_of_lt dist_nonneg hq1
            have hieb : y ∈ ball x (q : ℝ) := by
              rw [mem_ball]
              exact hq1
            have hsup_le : (⨆ q : I, ((ball x (q.1 : ℝ)).indicator f) y) = f y := by
              refine le_antisymm ?_ ?_
              · refine iSup_le fun q' => ?_
                by_cases hqmem : y ∈ ball x (q'.1 : ℝ)
                · rw [Set.indicator_of_mem hqmem]
                · rw [Set.indicator_of_notMem hqmem]
                  exact bot_le
              · refine le_iSup_of_le (⟨q, hqpos, hq2⟩ : I) ?_
                rw [Set.indicator_of_mem hieb]
            change (ball x r).indicator f y = ⨆ q : I, (ball x (q.1 : ℝ)).indicator f y
            rw [Set.indicator_of_mem hy, hsup_le]
          · have hsup_le : (⨆ q : I, ((ball x (q.1 : ℝ)).indicator f) y) = 0 := by
              refine le_antisymm ?_ bot_le
              refine iSup_le fun q => ?_
              have hnot : y ∉ ball x (q.1 : ℝ) := by
                intro hm
                exact hy (ball_subset_ball (le_of_lt q.2.2) hm)
              rw [Set.indicator_of_notMem hnot]
            change (ball x r).indicator f y = ⨆ q : I, (ball x (q.1 : ℝ)).indicator f y
            rw [Set.indicator_of_notMem hy, hsup_le]
      _ = ⨆ q : I, ∫⁻ y : Pos, (ball x (q.1 : ℝ)).indicator f y
            ∂(volume : Measure Pos) := hsup
      _ = ⨆ q : I, ∫⁻ y in ball x (q.1 : ℝ), f y ∂(volume : Measure Pos) := by
          simp_rw [lintegral_indicator measurableSet_ball]
  -- the averages over rational radii are bounded by `S`
  have hrat : ∀ q : I, ∫⁻ y in ball x (q.1 : ℝ), f y ∂(volume : Measure Pos) ≤
      S * volume (ball x (q.1 : ℝ)) := by
    intro q
    have hpos : 0 < (q.1 : ℝ) := q.2.1
    have hVne0 : volume (ball x (q.1 : ℝ)) ≠ 0 := by
      rw [EuclideanSpace.volume_ball_fin_three x (q.1 : ℝ)]
      have h1 : 0 < ENNReal.ofReal (q.1 : ℝ) := ENNReal.ofReal_pos.mpr hpos
      have h2 : 0 < ENNReal.ofReal (Real.pi * 4 / 3) := ENNReal.ofReal_pos.mpr (by positivity)
      positivity
    have hVtop : volume (ball x (q.1 : ℝ)) ≠ ⊤ := by
      rw [EuclideanSpace.volume_ball_fin_three x (q.1 : ℝ)]
      finiteness
    have hle : trkA3_avg f x (q.1 : ℝ) ≤ S := by
      have h := le_iSup₂ (f := fun (q : ℚ) (_ : 0 < (q : ℝ)) => trkA3_avg f x (q : ℝ))
        q.1 q.2.1
      exact h
    have hVle : volume (ball x (q.1 : ℝ)) * trkA3_avg f x (q.1 : ℝ) ≤
        volume (ball x (q.1 : ℝ)) * S := by
      gcongr
    -- `V * (V⁻¹ * N) = N`
    have hcalc : volume (ball x (q.1 : ℝ)) * trkA3_avg f x (q.1 : ℝ) =
        ∫⁻ y in ball x (q.1 : ℝ), f y ∂(volume : Measure Pos) := by
      simp only [trkA3_avg]
      rw [← mul_assoc, ENNReal.mul_inv_cancel hVne0 hVtop, one_mul]
    rw [hcalc] at hVle
    simpa [mul_comm] using hVle
  have hNr_le : (∫⁻ y in ball x r, f y ∂(volume : Measure Pos)) ≤
      ⨆ q : I, S * volume (ball x (q.1 : ℝ)) := by
    rw [hNsup]
    exact iSup_le fun q => (hrat q).trans (le_iSup (fun q : I => S * volume (ball x (q.1 : ℝ))) q)
  have hVs : (⨆ q : I, S * volume (ball x (q.1 : ℝ))) ≤
      S * volume (ball x r) := by
    rw [← ENNReal.mul_iSup]
    gcongr
    exact iSup_le fun q => trkA3_volume_ball_mono (le_of_lt q.2.2)
  have hVr_ne0 : volume (ball x r) ≠ 0 := by
    rw [EuclideanSpace.volume_ball_fin_three x r]
    have h1 : 0 < ENNReal.ofReal r := ENNReal.ofReal_pos.mpr hr
    have h2 : 0 < ENNReal.ofReal (Real.pi * 4 / 3) := ENNReal.ofReal_pos.mpr (by positivity)
    positivity
  have hVrtop : volume (ball x r) ≠ ⊤ := by
    rw [EuclideanSpace.volume_ball_fin_three x r]
    finiteness
  have hNle : (∫⁻ y in ball x r, f y ∂(volume : Measure Pos)) ≤ S * volume (ball x r) :=
    hNr_le.trans hVs
  calc trkA3_avg f x r = (volume (ball x r))⁻¹ * ∫⁻ y in ball x r, f y := rfl
    _ ≤ (volume (ball x r))⁻¹ * (S * volume (ball x r)) := by gcongr
    _ = S * ((volume (ball x r))⁻¹ * volume (ball x r)) := by ring
    _ = S := by
      rw [ENNReal.inv_mul_cancel hVr_ne0 hVrtop, mul_one]


/-- Scaling of the volume of a ball in `ℝ³` by a positive factor. -/
lemma trkA3_volume_ball_mul {x : Pos} {c r : ℝ} (hc : 0 < c) :
    volume (ball x (c * r)) = ENNReal.ofReal (c ^ 3) * volume (ball x r) := by
  rw [EuclideanSpace.volume_ball_fin_three x (c * r),
    EuclideanSpace.volume_ball_fin_three x r]
  have hc0 : 0 ≤ c := hc.le
  have hsplit : ENNReal.ofReal (c * r) = ENNReal.ofReal c * ENNReal.ofReal r :=
    ENNReal.ofReal_mul hc0
  rw [hsplit, mul_pow]
  rw [show ENNReal.ofReal (c ^ 3) = ENNReal.ofReal c ^ 3 from
    ENNReal.ofReal_pow hc0 3]
  ring

/-- Volume of a ball is nonzero and finite for positive radius. -/
lemma trkA3_volume_ball_ne_zero {x : Pos} {r : ℝ} (hr : 0 < r) :
    volume (ball x r) ≠ 0 := by
  rw [EuclideanSpace.volume_ball_fin_three x r]
  have h1 : 0 < ENNReal.ofReal r := ENNReal.ofReal_pos.mpr hr
  have h2 : 0 < ENNReal.ofReal (Real.pi * 4 / 3) := ENNReal.ofReal_pos.mpr (by positivity)
  positivity

/-- A ball of any radius has finite Lebesgue volume in `ℝ³`. -/
lemma trkA3_volume_ball_ne_top {x : Pos} {r : ℝ} :
    volume (ball x r) ≠ ⊤ := by
  rw [EuclideanSpace.volume_ball_fin_three x r]
  finiteness


/-- The average times the volume of the ball is the integral over the ball. -/
lemma trkA3_avg_mul_volume {f : Pos → ℝ≥0∞} (x : Pos) {r : ℝ} (hr : 0 < r) :
    trkA3_avg f x r * volume (ball x r) = ∫⁻ y in ball x r, f y := by
  have hVne0 : volume (ball x r) ≠ 0 := trkA3_volume_ball_ne_zero hr
  have hVtop : volume (ball x r) ≠ ⊤ := trkA3_volume_ball_ne_top
  simp only [trkA3_avg]
  calc (volume (ball x r))⁻¹ * (∫⁻ y in ball x r, f y) * volume (ball x r)
      = (volume (ball x r))⁻¹ * ((∫⁻ y in ball x r, f y) * volume (ball x r)) := by
        rw [mul_assoc]
    _ = (volume (ball x r))⁻¹ * (volume (ball x r) * ∫⁻ y in ball x r, f y) := by
        rw [mul_comm (∫⁻ y in ball x r, f y) (volume (ball x r))]
    _ = ((volume (ball x r))⁻¹ * volume (ball x r)) * ∫⁻ y in ball x r, f y := by
        rw [mul_assoc]
    _ = ∫⁻ y in ball x r, f y := by
        rw [ENNReal.inv_mul_cancel hVne0 hVtop, one_mul]

/-- Weak `(1,1)` estimate for the centred Hardy–Littlewood maximal function of block A3. -/
theorem trkA3_M_weak {f : Pos → ℝ≥0∞} (hf : Measurable f)
    {lam : ℝ≥0∞} (hlam0 : 0 < lam) (hlamtop : lam ≠ ⊤) :
    lam * volume {x : Pos | lam < trkA3_M f x} ≤ 125 * ∫⁻ x : Pos, f x := by
  set E : Set Pos := {x : Pos | lam < trkA3_M f x} with hEdef
  by_cases hI : (∫⁻ x : Pos, f x) = ⊤
  · rw [hI]
    simp
  have hIfin : (∫⁻ x : Pos, f x) ≠ ⊤ := hI
  have hlam_ne0 : lam ≠ 0 := ne_of_gt hlam0
  have hlampos : 0 < lam.toReal := ENNReal.toReal_pos hlam_ne0 hlamtop
  -- each point of `E` has a positive rational radius with average greater than `lam`
  have hchoice : ∀ ξ : E, ∃ q : ℚ, 0 < (q : ℝ) ∧ lam < trkA3_avg f (ξ : Pos) (q : ℝ) := by
    intro ξ
    have hlt : lam < trkA3_M f (ξ : Pos) := ξ.2
    unfold trkA3_M at hlt
    obtain ⟨q, hqlt⟩ := lt_iSup_iff.mp hlt
    by_cases hqpos : 0 < (q : ℝ)
    · have hqlt2 : lam < trkA3_avg f (ξ : Pos) (q : ℝ) := by
        simpa [hqpos] using hqlt
      exact ⟨q, hqpos, hqlt2⟩
    · exfalso
      have hzero : (⨆ (_ : 0 < (q : ℝ)), trkA3_avg f (ξ : Pos) (q : ℝ)) = 0 := by
        simp [hqpos]
      rw [hzero] at hqlt
      exact not_lt_of_ge (bot_le) hqlt
  choose qfun hqpos hqavg using hchoice
  let rfun : E → ℝ := fun ξ => (qfun ξ : ℝ)
  have hrmem : ∀ ξ : E, 0 < rfun ξ := fun ξ => hqpos ξ
  have hravg : ∀ ξ : E, lam < trkA3_avg f (ξ : Pos) (rfun ξ) := fun ξ => hqavg ξ
  -- uniform radius bound from finiteness of `∫ f`
  let R0 : ℝ := max 1 ((∫⁻ x : Pos, f x).toReal / lam.toReal + 1)
  have hR0pos : 0 < R0 := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hr_bound : ∀ ξ : E, rfun ξ ≤ R0 := by
    intro ξ
    have hVleI : lam * volume (ball (ξ : Pos) (rfun ξ)) ≤ ∫⁻ x : Pos, f x := by
      have hmul : trkA3_avg f (ξ : Pos) (rfun ξ) * volume (ball (ξ : Pos) (rfun ξ)) =
          ∫⁻ y in ball (ξ : Pos) (rfun ξ), f y := trkA3_avg_mul_volume (ξ : Pos) (hrmem ξ)
      calc lam * volume (ball (ξ : Pos) (rfun ξ))
          ≤ trkA3_avg f (ξ : Pos) (rfun ξ) * volume (ball (ξ : Pos) (rfun ξ)) := by
            exact mul_le_mul_of_nonneg_right (le_of_lt (hravg ξ)) bot_le
        _ = ∫⁻ y in ball (ξ : Pos) (rfun ξ), f y := hmul
        _ ≤ ∫⁻ y : Pos, f y := by
            simpa using (lintegral_mono_set (μ := (volume : Measure Pos)) (f := f)
              (subset_univ (ball (ξ : Pos) (rfun ξ))))
    have hto : (lam * volume (ball (ξ : Pos) (rfun ξ))).toReal ≤
        (∫⁻ x : Pos, f x).toReal := ENNReal.toReal_mono hIfin hVleI
    have hVto : (volume (ball (ξ : Pos) (rfun ξ))).toReal =
        (rfun ξ) ^ 3 * (Real.pi * 4 / 3) := by
      rw [EuclideanSpace.volume_ball_fin_three (ξ : Pos) (rfun ξ)]
      have h1 : 0 ≤ rfun ξ := le_of_lt (hrmem ξ)
      have h2 : 0 ≤ Real.pi * 4 / 3 := by nlinarith [Real.pi_gt_three]
      rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal h1,
        ENNReal.toReal_ofReal h2]
    rw [ENNReal.toReal_mul, hVto] at hto
    have hcpi : (1 : ℝ) ≤ Real.pi * 4 / 3 := by
      nlinarith [Real.pi_gt_three]
    have hr3nonneg : 0 ≤ (rfun ξ) ^ 3 := pow_nonneg (le_of_lt (hrmem ξ)) 3
    have hlamle : lam.toReal * (rfun ξ) ^ 3 ≤
        (∫⁻ x : Pos, f x).toReal := by
      have : lam.toReal * ((rfun ξ) ^ 3) ≤
          lam.toReal * ((rfun ξ) ^ 3 * (Real.pi * 4 / 3)) := by
        have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcpi hr3nonneg)
          hlampos.le
        nlinarith
      linarith
    have hr3_bound : (rfun ξ) ^ 3 ≤ (∫⁻ x : Pos, f x).toReal / lam.toReal := by
      rw [le_div_iff₀ hlampos]
      simpa [mul_comm] using hlamle
    by_cases hr1 : rfun ξ ≤ 1
    · exact hr1.trans (le_max_left _ _)
    · have hrge : 1 ≤ rfun ξ := (not_le.mp hr1).le
      have hr_le_r3 : rfun ξ ≤ (rfun ξ) ^ 3 := by
        calc rfun ξ = (rfun ξ) ^ (1 : ℕ) := by simp
          _ ≤ (rfun ξ) ^ 3 := by
              exact pow_le_pow_right₀ (by linarith) (by norm_num)
      have := hr_le_r3.trans hr3_bound
      have h2 : (∫⁻ x : Pos, f x).toReal / lam.toReal + 1 ≤ R0 := le_max_right _ _
      linarith
  -- Vitali covering with enlargement factor 5
  obtain ⟨u, hu_sub, hu_disj, hu_cov⟩ :=
    Vitali.exists_disjoint_subfamily_covering_enlargement_ball
      (t := (Set.univ : Set E)) (x := fun ξ : E => (ξ : Pos)) (r := rfun) (R := R0)
      (fun ξ _ => hr_bound ξ) 5 (by norm_num)
  have hucount : u.Countable :=
    hu_disj.countable_of_isOpen (s := fun ξ : E => ball (ξ : Pos) (rfun ξ))
      (fun ξ _ => isOpen_ball) (fun ξ _ => nonempty_ball.mpr (hrmem ξ))
  have hcover : E ⊆ ⋃ ξ ∈ u, ball (ξ : Pos) (5 * rfun ξ) := by
    intro x hx
    let ξ : E := ⟨x, hx⟩
    obtain ⟨b, hbu, hsub⟩ := hu_cov ξ (mem_univ ξ)
    refine mem_iUnion₂.mpr ⟨b, hbu, ?_⟩
    have hxmem : x ∈ ball (ξ : Pos) (rfun ξ) := mem_ball_self (hrmem ξ)
    exact hsub hxmem
  have hvolcover : volume E ≤ ∑' ξ : u, volume (ball (ξ : Pos) (5 * rfun ξ)) := by
    calc volume E ≤ volume (⋃ ξ ∈ u, ball (ξ : Pos) (5 * rfun ξ)) := measure_mono hcover
      _ ≤ ∑' ξ : u, volume (ball (ξ : Pos) (5 * rfun ξ)) :=
          measure_biUnion_le volume hucount (fun ξ : E => ball (ξ : Pos) (5 * rfun ξ))
  -- scaling of the enlarged balls
  have hscale : ∀ ξ : u, volume (ball (ξ : Pos) (5 * rfun ξ)) =
      125 * volume (ball (ξ : Pos) (rfun ξ)) := by
    intro ξ
    have h := trkA3_volume_ball_mul (x := (ξ : Pos)) (c := 5) (r := rfun ξ) (by norm_num)
    have h5 : ENNReal.ofReal ((5 : ℝ) ^ 3) = (125 : ℝ≥0∞) := by
      norm_num
    rw [h, h5]
  have hsum_scale : ∑' ξ : u, volume (ball (ξ : Pos) (5 * rfun ξ)) =
      125 * ∑' ξ : u, volume (ball (ξ : Pos) (rfun ξ)) := by
    simp_rw [hscale]
    exact ENNReal.tsum_mul_left
  -- each ball is charged by `lam`
  have hcharge : ∀ ξ : u, lam * volume (ball (ξ : Pos) (rfun ξ)) ≤
      ∫⁻ y in ball (ξ : Pos) (rfun ξ), f y := by
    intro ξ
    have hmul : trkA3_avg f (ξ : Pos) (rfun ξ) * volume (ball (ξ : Pos) (rfun ξ)) =
        ∫⁻ y in ball (ξ : Pos) (rfun ξ), f y := trkA3_avg_mul_volume (ξ : Pos) (hrmem ξ)
    calc lam * volume (ball (ξ : Pos) (rfun ξ))
        ≤ trkA3_avg f (ξ : Pos) (rfun ξ) * volume (ball (ξ : Pos) (rfun ξ)) := by
          exact mul_le_mul_of_nonneg_right (le_of_lt (hravg ξ)) bot_le
      _ = ∫⁻ y in ball (ξ : Pos) (rfun ξ), f y := hmul
  have hsum_charge : ∑' ξ : u, lam * volume (ball (ξ : Pos) (rfun ξ)) ≤
      ∑' ξ : u, ∫⁻ y in ball (ξ : Pos) (rfun ξ), f y :=
    ENNReal.tsum_le_tsum hcharge
  have hdisj_sub : u.PairwiseDisjoint (fun ξ : E => ball (ξ : Pos) (rfun ξ)) := hu_disj
  have hsum_int : ∑' ξ : u, ∫⁻ y in ball (ξ : Pos) (rfun ξ), f y ≤
      ∫⁻ y : Pos, f y := by
    rw [← lintegral_biUnion hucount (fun ξ _ => measurableSet_ball) hdisj_sub f]
    simpa using (lintegral_mono_set (μ := (volume : Measure Pos)) (f := f)
      (subset_univ (⋃ ξ ∈ u, ball (ξ : Pos) (rfun ξ))))
  -- assemble
  calc lam * volume E
      ≤ lam * ∑' ξ : u, volume (ball (ξ : Pos) (5 * rfun ξ)) := by gcongr
    _ = lam * (125 * ∑' ξ : u, volume (ball (ξ : Pos) (rfun ξ))) := by rw [hsum_scale]
    _ = 125 * ∑' ξ : u, lam * volume (ball (ξ : Pos) (rfun ξ)) := by
        rw [← mul_assoc, mul_comm lam 125, mul_assoc]
        congr 1
        exact (ENNReal.tsum_mul_left).symm
    _ ≤ 125 * ∑' ξ : u, ∫⁻ y in ball (ξ : Pos) (rfun ξ), f y := by gcongr
    _ ≤ 125 * ∫⁻ y : Pos, f y := by gcongr

end VPFPChaos.Tracking.A3
