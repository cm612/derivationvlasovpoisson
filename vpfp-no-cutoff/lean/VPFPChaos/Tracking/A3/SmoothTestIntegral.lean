module

public import VPFPChaos.Tracking.A3.SmoothTest

/-!
# A3 smooth-test reduction: real integral bookkeeping

Elementary facts relating the real set integrals on the exhaustion sets
`trkA3_exh F n` to the `ENNReal` lintegrals and to the pairing with the truncated
extremal field `trkA3_extremal p F n`.
-/

@[expose] public section

noncomputable section

namespace VPFPChaos.Tracking.A3

open CoulombCutoff MeasureTheory Set Metric
open scoped NNReal ENNReal Pointwise Topology Classical ContDiff

open VPFPChaos.Tracking.Interface

/-- The real set integral of `‖F‖^p` over the exhaustion set agrees with its
`ENNReal` lintegral. -/
lemma trkA3_ofReal_integral_exh {p : ℝ} (hp : 0 < p) {F : Pos → Pos} (hF : Measurable F)
    {B : ℝ} (hB : 0 ≤ B) (hFb : ∀ x, ‖F x‖ ≤ B) (n : ℕ) :
    ENNReal.ofReal (∫ x in trkA3_exh F n, ‖F x‖ ^ p) =
      ∫⁻ x in trkA3_exh F n, ENNReal.ofReal (‖F x‖ ^ p) := by
  classical
  have hsmeas : MeasurableSet (trkA3_exh F n) := trkA3_measurableSet_exh hF n
  have hfmeas : AEStronglyMeasurable (fun x : Pos => ‖F x‖ ^ p) (volume : Measure Pos) :=
    ((trkA3_measurable_real_rpow p).comp hF.norm).aestronglyMeasurable
  have hf_nonneg : ∀ x : Pos, 0 ≤ ‖F x‖ ^ p := fun x => Real.rpow_nonneg (norm_nonneg _) _
  have hsupp_ind : HasCompactSupport
      ((trkA3_exh F n).indicator (fun x : Pos => ‖F x‖ ^ p)) := by
    refine HasCompactSupport.intro (isCompact_closedBall (0 : Pos) ((n : ℝ) + 1)) ?_
    intro x hx
    have hx' : x ∉ trkA3_exh F n := fun hmem => hx hmem.1
    simp [Set.indicator_of_notMem hx']
  have hbdd : ∀ᵐ x ∂(volume : Measure Pos),
      ‖((trkA3_exh F n).indicator (fun x : Pos => ‖F x‖ ^ p)) x‖ ≤ B ^ p := by
    refine Filter.Eventually.of_forall fun x => ?_
    by_cases hx : x ∈ trkA3_exh F n
    · rw [Set.indicator_of_mem hx, Real.norm_eq_abs, abs_of_nonneg (hf_nonneg x)]
      exact Real.rpow_le_rpow (norm_nonneg _) (hFb x) hp.le
    · rw [Set.indicator_of_notMem hx, norm_zero]
      exact Real.rpow_nonneg hB p
  have hmeas_ind : AEStronglyMeasurable
      ((trkA3_exh F n).indicator (fun x : Pos => ‖F x‖ ^ p)) (volume : Measure Pos) :=
    hfmeas.indicator hsmeas
  have hint_ind : Integrable
      ((trkA3_exh F n).indicator (fun x : Pos => ‖F x‖ ^ p)) (volume : Measure Pos) := by
    have := hsupp_ind.memLp_of_bound (p := (1 : ℝ≥0∞)) hmeas_ind (B ^ p) hbdd
    exact memLp_one_iff_integrable.mp this
  have h1 := ofReal_integral_eq_lintegral_ofReal hint_ind
    (Filter.Eventually.of_forall fun x => by
      by_cases hx : x ∈ trkA3_exh F n
      · rw [Set.indicator_of_mem hx]; exact hf_nonneg x
      · rw [Set.indicator_of_notMem hx]; exact le_refl 0)
  rw [integral_indicator hsmeas] at h1
  rw [h1, ← lintegral_indicator hsmeas]
  refine lintegral_congr fun x => ?_
  by_cases hx : x ∈ trkA3_exh F n
  · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx]
  · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx]; simp

/-- The pairing of `F` with its truncated extremal field is the real integral of
`‖F‖^p` over the exhaustion set. -/
lemma trkA3_integral_inner_extremal (p : ℝ) {F : Pos → Pos} (hF : Measurable F) (n : ℕ) :
    ∫ x, inner ℝ (F x) (trkA3_extremal p F n x) =
      ∫ x in trkA3_exh F n, ‖F x‖ ^ p := by
  have hpt : ∀ x : Pos, inner ℝ (F x) (trkA3_extremal p F n x) =
      (trkA3_exh F n).indicator (fun x => ‖F x‖ ^ p) x := by
    intro x
    rw [trkA3_extremal_inner]
    by_cases hx : x ∈ trkA3_exh F n <;> simp [hx]
  calc ∫ x, inner ℝ (F x) (trkA3_extremal p F n x)
      = ∫ x, (trkA3_exh F n).indicator (fun x => ‖F x‖ ^ p) x :=
        integral_congr_ae (Filter.Eventually.of_forall hpt)
    _ = ∫ x in trkA3_exh F n, ‖F x‖ ^ p :=
        integral_indicator (trkA3_measurableSet_exh hF n)

/-- Nonnegativity of the real set integral over the exhaustion set. -/
lemma trkA3_integral_exh_nonneg (p : ℝ) {F : Pos → Pos} (hF : Measurable F) (n : ℕ) :
    0 ≤ ∫ x in trkA3_exh F n, ‖F x‖ ^ p := by
  rw [← integral_indicator (trkA3_measurableSet_exh hF n)]
  refine integral_nonneg fun x => ?_
  by_cases hx : x ∈ trkA3_exh F n
  · rw [Set.indicator_of_mem hx]
    exact Real.rpow_nonneg (norm_nonneg _) _
  · rw [Set.indicator_of_notMem hx]
    simp

/-- The real value of the `L^q` norm of the extremal field. -/
lemma trkA3_lp_extremal_toReal {p : ℝ} (hp : 1 < p) {F : Pos → Pos} (hF : Measurable F)
    {B : ℝ} (hB : 0 ≤ B) (hFb : ∀ x, ‖F x‖ ≤ B) (n : ℕ) :
    (trkA3_lp (p / (p - 1)) (trkA3_extremal p F n)).toReal =
      (∫ x in trkA3_exh F n, ‖F x‖ ^ p) ^ (1 / (p / (p - 1))) := by
  have hp0 : 0 < p := by linarith
  have hp1 : 0 < p - 1 := by linarith
  have hq0 : 0 < p / (p - 1) := div_pos hp0 hp1
  rw [trkA3_extremal_lp_eq hp hF n]
  rw [← ENNReal.toReal_rpow]
  have hnonneg : 0 ≤ ∫ x in trkA3_exh F n, ‖F x‖ ^ p := trkA3_integral_exh_nonneg p hF n
  rw [← trkA3_ofReal_integral_exh hp0 hF hB hFb n, ENNReal.toReal_ofReal hnonneg]


end VPFPChaos.Tracking.A3
