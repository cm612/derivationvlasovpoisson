module

public import VPFPChaos.Tracking.Interface.A3
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral

/-!
# A3 pairing identity for the Coulomb field

For a probability measure `η` with density bounded by `M` and a smooth compactly
supported vector field `g`, the dual pairing of the Coulomb field `trkA3_field η`
with `g` is rewritten as the integral against `η` of the scalar potential
`ζ_g y = ∫ x, ⟨kC (x - y), g x⟩ dx`.  This is the Fubini step used to feed the
oscillation/coupling chain of block A3.
-/

@[expose] public section

noncomputable section

namespace VPFPChaos.Tracking.A3

open CoulombCutoff MeasureTheory Set Metric
open scoped NNReal ENNReal Pointwise Topology Classical ContDiff

open VPFPChaos.Tracking.Interface

/-- Pointwise norm of the Coulomb kernel: `‖kC z‖ = ‖z‖⁻²`. -/
lemma trkA3_pair_norm_kC (z : Pos) : ‖kC z‖ = ‖z‖ ^ (-(2 : ℝ)) := by
  unfold kC
  have h : ‖(‖z‖ ^ 3)⁻¹ • z‖ = |(‖z‖ ^ 3)⁻¹| * ‖z‖ := by
    rw [norm_smul, Real.norm_eq_abs]
  rw [h]
  by_cases hz : z = 0
  · subst hz
    simp [Real.zero_rpow (by norm_num : (-(2 : ℝ)) ≠ 0)]
  · have hpos : 0 < ‖z‖ := norm_pos_iff.mpr hz
    rw [abs_of_pos (inv_pos.mpr (pow_pos hpos 3))]
    rw [Real.rpow_neg hpos.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    field_simp [hpos.ne']

/-- The Coulomb kernel is measurable. -/
lemma trkA3_pair_measurable_kC : Measurable (kC : Pos → Pos) := by
  unfold kC
  fun_prop

/-- `kC` is bounded by `1` outside the unit ball. -/
lemma trkA3_pair_norm_kC_le_one {z : Pos} (hz : 1 ≤ ‖z‖) : ‖kC z‖ ≤ 1 := by
  rw [trkA3_pair_norm_kC]
  have h := Real.rpow_le_rpow_of_nonpos (x := (1 : ℝ)) (y := ‖z‖) (z := (-(2 : ℝ)))
    zero_lt_one hz (by norm_num)
  simpa using h

/-- The Coulomb kernel is integrable on the ball of radius `2`. -/
lemma trkA3_pair_integrableOn_kC_ball :
    IntegrableOn (kC : Pos → Pos) (ball (0 : Pos) 2) (volume : Measure Pos) := by
  refine MeasureTheory.integrableOn_ball_of_norm_le_rpow
    (μ := (volume : Measure Pos)) (f := kC) (C := 1) (α := 2) (r := 2) ?_ ?_ ?_ ?_
  · simp
  · have hfr : Module.finrank ℝ Pos = 3 := by simp
    rw [hfr]
    norm_num
  · refine Filter.Eventually.of_forall fun x => ?_
    rw [trkA3_pair_norm_kC]
    norm_num
  · exact (trkA3_pair_measurable_kC.aestronglyMeasurable)

/-- Finiteness of the unit-ball integral of `‖kC‖`. -/
lemma trkA3_pair_lintegral_kC_unitBall_lt_top :
    (∫⁻ z in closedBall (0 : Pos) 1, ENNReal.ofReal ‖kC z‖) < ⊤ := by
  have hball : closedBall (0 : Pos) 1 ⊆ ball (0 : Pos) 2 := by
    intro z hz
    simp only [mem_closedBall, dist_zero_right] at hz
    simp only [mem_ball, dist_zero_right]
    linarith
  have hint : IntegrableOn (kC : Pos → Pos) (closedBall (0 : Pos) 1) (volume : Measure Pos) :=
    trkA3_pair_integrableOn_kC_ball.mono_set hball
  have hfin := hint.hasFiniteIntegral
  have heq : (∫⁻ z in closedBall (0 : Pos) 1, ‖kC z‖ₑ) =
      ∫⁻ z in closedBall (0 : Pos) 1, ENNReal.ofReal ‖kC z‖ := by
    refine setLIntegral_congr_fun measurableSet_closedBall fun z _ => ?_
    rw [eNorm_eq_nnNorm]
    simpa using (ENNReal.ofReal_coe_nnreal (p := ‖kC z‖₊)).symm
  rw [← heq]
  exact hfin

/-- Uniform bound: for a probability measure `η ≤ M • volume`, the `L¹(η)` norm of the
shifted Coulomb kernel is bounded uniformly in the shift `x`. -/
lemma trkA3_pair_kC_shift_bound {η : Measure Pos} [IsProbabilityMeasure η] {M : ℝ}
    (hM : 0 < M) (hη : η ≤ ENNReal.ofReal M • (volume : Measure Pos)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : Pos,
      (∫⁻ y, ENNReal.ofReal ‖kC (x - y)‖ ∂η) ≤ ENNReal.ofReal C := by
  let I : ℝ≥0∞ := ∫⁻ z in closedBall (0 : Pos) 1, ENNReal.ofReal ‖kC z‖
  have hI : I < ⊤ := trkA3_pair_lintegral_kC_unitBall_lt_top
  let c : ℝ := I.toReal
  have hc0 : 0 ≤ c := ENNReal.toReal_nonneg
  have hIeq : ENNReal.ofReal c = I := ENNReal.ofReal_toReal hI.ne
  refine ⟨M * c + 1, by positivity, fun x => ?_⟩
  have hM0 : ENNReal.ofReal M ≠ ⊤ := ENNReal.ofReal_ne_top
  have hkmeas : Measurable (fun y : Pos => kC (x - y)) :=
    trkA3_pair_measurable_kC.comp (measurable_const.sub measurable_id)
  set s : Set Pos := closedBall x 1 with hsdef
  have hsmeas : MeasurableSet s := measurableSet_closedBall
  have hball_le : (∫⁻ y in s, ENNReal.ofReal ‖kC (x - y)‖ ∂η) ≤ ENNReal.ofReal M * I := by
    have hrest : η.restrict s ≤ ENNReal.ofReal M • (volume : Measure Pos).restrict s := by
      have h := Measure.restrict_mono (le_refl s) hη
      rwa [Measure.restrict_smul] at h
    calc (∫⁻ y in s, ENNReal.ofReal ‖kC (x - y)‖ ∂η)
        = ∫⁻ y, ENNReal.ofReal ‖kC (x - y)‖ ∂(η.restrict s) := rfl
      _ ≤ ∫⁻ y, ENNReal.ofReal ‖kC (x - y)‖
            ∂(ENNReal.ofReal M • (volume : Measure Pos).restrict s) :=
          lintegral_mono' hrest le_rfl
      _ = ENNReal.ofReal M * ∫⁻ y, ENNReal.ofReal ‖kC (x - y)‖
            ∂((volume : Measure Pos).restrict s) := by
          rw [lintegral_smul_measure]
          rfl
      _ = ENNReal.ofReal M * I := by
          congr 1
          have hmp : MeasurePreserving (fun y : Pos => x - y) (volume : Measure Pos)
              (volume : Measure Pos) :=
            (volume : Measure Pos).measurePreserving_sub_left x
          have hpre : (fun y : Pos => x - y) ⁻¹' closedBall (0 : Pos) 1 = s := by
            ext y
            simp [s, mem_closedBall, dist_eq_norm, norm_sub_rev]
          have hKmeasE : Measurable (fun z : Pos => ENNReal.ofReal ‖kC z‖) :=
            ENNReal.measurable_ofReal.comp trkA3_pair_measurable_kC.norm
          have hcomp := hmp.setLIntegral_comp_preimage
            (s := closedBall (0 : Pos) 1) measurableSet_closedBall hKmeasE
          rw [hpre] at hcomp
          exact hcomp
  have hcompl_le : (∫⁻ y in sᶜ, ENNReal.ofReal ‖kC (x - y)‖ ∂η) ≤ 1 := by
    have hbound : ∀ y ∈ sᶜ, ENNReal.ofReal ‖kC (x - y)‖ ≤ 1 := by
      intro y hy
      have hdist : 1 < ‖x - y‖ := by
        by_contra hle
        have hnorm : ‖x - y‖ ≤ 1 := le_of_not_gt hle
        have hmem : y ∈ s := by
          simp [s, mem_closedBall, dist_eq_norm, norm_sub_rev]
          linarith
        have hy' : y ∉ s := by simpa using hy
        exact hy' hmem
      have hk : ‖kC (x - y)‖ ≤ 1 := trkA3_pair_norm_kC_le_one (le_of_lt hdist)
      simpa using ENNReal.ofReal_le_ofReal hk
    calc (∫⁻ y in sᶜ, ENNReal.ofReal ‖kC (x - y)‖ ∂η)
        ≤ ∫⁻ _ in sᶜ, (1 : ℝ≥0∞) ∂η :=
          setLIntegral_mono measurable_const hbound
      _ = η sᶜ := by simp
      _ ≤ η univ := measure_mono (subset_univ _)
      _ = 1 := by simp
  have hsplit := lintegral_add_compl (μ := η)
    (fun y : Pos => ENNReal.ofReal ‖kC (x - y)‖) hsmeas
  rw [← hsplit]
  have hball2 : (∫⁻ y in s, ENNReal.ofReal ‖kC (x - y)‖ ∂η) ≤ ENNReal.ofReal (M * c) := by
    have h := hball_le
    rwa [← hIeq, ← ENNReal.ofReal_mul hM.le] at h
  calc (∫⁻ y in s, ENNReal.ofReal ‖kC (x - y)‖ ∂η) +
        ∫⁻ y in sᶜ, ENNReal.ofReal ‖kC (x - y)‖ ∂η
      ≤ ENNReal.ofReal (M * c) + 1 := add_le_add hball2 hcompl_le
    _ = ENNReal.ofReal (M * c + 1) := by
        rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add (by positivity) (by norm_num)]

/-- Integrability of the shifted Coulomb kernel against a bounded-density probability
measure. -/
lemma trkA3_pair_integrable_kC_shift {η : Measure Pos} [IsProbabilityMeasure η] {M : ℝ}
    (hM : 0 < M) (hη : η ≤ ENNReal.ofReal M • (volume : Measure Pos)) (x : Pos) :
    Integrable (fun y : Pos => kC (x - y)) η := by
  obtain ⟨C, hC0, hC⟩ := trkA3_pair_kC_shift_bound hM hη
  refine ⟨?_, ?_⟩
  · exact (trkA3_pair_measurable_kC.comp (measurable_const.sub measurable_id)).aestronglyMeasurable
  · rw [hasFiniteIntegral_iff_norm]
    exact lt_of_le_of_lt (hC x) (by simp)

/-- The scalar potential `ζ_g(y) = ∫ x, ⟨kC (x - y), g x⟩ dx` of a compactly supported
test field `g`. -/
noncomputable def trkA3_potential (g : Pos → Pos) (y : Pos) : ℝ :=
  ∫ x : Pos, inner ℝ (kC (x - y)) (g x)

/-- Joint integrability of `(x,y) ↦ ⟨kC (x - y), g x⟩` on `volume × η`. -/
lemma trkA3_pair_joint_integrable {η : Measure Pos} [IsProbabilityMeasure η] {M : ℝ}
    (hM : 0 < M) (hη : η ≤ ENNReal.ofReal M • (volume : Measure Pos))
    {g : Pos → Pos} (hg : ContDiff ℝ ∞ g) (hgsupp : HasCompactSupport g) :
    Integrable (fun p : Pos × Pos => inner ℝ (kC (p.1 - p.2)) (g p.1))
      ((volume : Measure Pos).prod η) := by
  classical
  obtain ⟨C, hC0, hC⟩ := trkA3_pair_kC_shift_bound hM hη
  have hg_cont : Continuous g := hg.continuous
  have hg_int : Integrable (fun x : Pos => ‖g x‖) (volume : Measure Pos) :=
    (hg_cont.integrable_of_hasCompactSupport hgsupp).norm
  have hmeas : Measurable (fun p : Pos × Pos => inner ℝ (kC (p.1 - p.2)) (g p.1)) := by
    have hk : Measurable (fun p : Pos × Pos => kC (p.1 - p.2)) :=
      trkA3_pair_measurable_kC.comp (measurable_fst.sub measurable_snd)
    have hgm : Measurable (fun p : Pos × Pos => g p.1) :=
      hg_cont.measurable.comp measurable_fst
    exact continuous_inner.measurable.comp (hk.prodMk hgm)
  have hfin_lin : (∫⁻ p : Pos × Pos,
      ENNReal.ofReal ‖inner ℝ (kC (p.1 - p.2)) (g p.1)‖ ∂((volume : Measure Pos).prod η)) < ⊤ := by
    have hFmeas : Measurable (fun p : Pos × Pos =>
        ENNReal.ofReal ‖inner ℝ (kC (p.1 - p.2)) (g p.1)‖) :=
      ENNReal.measurable_ofReal.comp hmeas.norm
    rw [lintegral_prod (μ := (volume : Measure Pos)) (ν := η)
      (f := fun p : Pos × Pos => ENNReal.ofReal ‖inner ℝ (kC (p.1 - p.2)) (g p.1)‖)
      hFmeas.aemeasurable]
    have hbound : ∀ x : Pos,
        (∫⁻ y : Pos, ENNReal.ofReal ‖inner ℝ (kC (x - y)) (g x)‖ ∂η) ≤
          ENNReal.ofReal C * ENNReal.ofReal ‖g x‖ := by
      intro x
      have hmeasK : Measurable (fun y : Pos => ENNReal.ofReal ‖kC (x - y)‖) :=
        ENNReal.measurable_ofReal.comp
          ((trkA3_pair_measurable_kC.comp (measurable_const.sub measurable_id)).norm)
      calc (∫⁻ y : Pos, ENNReal.ofReal ‖inner ℝ (kC (x - y)) (g x)‖ ∂η)
          ≤ ∫⁻ y : Pos, ENNReal.ofReal (‖kC (x - y)‖ * ‖g x‖) ∂η := by
            refine lintegral_mono fun y => ?_
            exact ENNReal.ofReal_le_ofReal (norm_inner_le_norm _ _)
        _ = ∫⁻ y : Pos, ENNReal.ofReal ‖kC (x - y)‖ * ENNReal.ofReal ‖g x‖ ∂η := by
            refine lintegral_congr fun y => ?_
            exact ENNReal.ofReal_mul (norm_nonneg _)
        _ = (∫⁻ y : Pos, ENNReal.ofReal ‖kC (x - y)‖ ∂η) * ENNReal.ofReal ‖g x‖ := by
            rw [lintegral_mul_const _ hmeasK]
        _ ≤ ENNReal.ofReal C * ENNReal.ofReal ‖g x‖ := by
            gcongr
            exact hC x
    calc (∫⁻ x : Pos, ∫⁻ y : Pos,
          ENNReal.ofReal ‖inner ℝ (kC (x - y)) (g x)‖ ∂η ∂(volume : Measure Pos))
        ≤ ∫⁻ x : Pos, ENNReal.ofReal C * ENNReal.ofReal ‖g x‖ ∂(volume : Measure Pos) :=
          lintegral_mono hbound
      _ = ENNReal.ofReal C *
            ∫⁻ x : Pos, ENNReal.ofReal ‖g x‖ ∂(volume : Measure Pos) := by
          rw [lintegral_const_mul (μ := (volume : Measure Pos)) (ENNReal.ofReal C)
            (f := fun x : Pos => ENNReal.ofReal ‖g x‖)
            (ENNReal.measurable_ofReal.comp hg_cont.measurable.norm)]
      _ = ENNReal.ofReal C * ENNReal.ofReal (∫ x : Pos, ‖g x‖ ∂(volume : Measure Pos)) := by
          rw [ofReal_integral_eq_lintegral_ofReal hg_int
            (Filter.Eventually.of_forall fun x => norm_nonneg _)]
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  exact ⟨hmeas.aestronglyMeasurable, (hasFiniteIntegral_iff_norm _).mpr hfin_lin⟩

/-- **Coulomb pairing identity**: the dual pairing of the Coulomb field of `η` with a
smooth compactly supported field `g` equals the integral against `η` of the scalar
potential `ζ_g(y) = ∫ x, ⟨kC (x - y), g x⟩ dx`. -/
theorem trkA3_pairing_identity {η : Measure Pos} [IsProbabilityMeasure η] {M : ℝ}
    (hM : 0 < M) (hη : η ≤ ENNReal.ofReal M • (volume : Measure Pos))
    {g : Pos → Pos} (hg : ContDiff ℝ ∞ g) (hgsupp : HasCompactSupport g) :
    ∫ x, inner ℝ (trkA3_field η x) (g x) =
      ∫ y, trkA3_potential g y ∂η := by
  classical
  have hpt : ∀ x : Pos, inner ℝ (trkA3_field η x) (g x) =
      ∫ y : Pos, inner ℝ (kC (x - y)) (g x) ∂η := by
    intro x
    have hint := trkA3_pair_integrable_kC_shift hM hη x
    have hfield : trkA3_field η x = ∫ y : Pos, kC (x - y) ∂η := rfl
    rw [hfield, ← real_inner_comm (∫ y : Pos, kC (x - y) ∂η) (g x)]
    rw [← integral_inner hint (g x)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    exact real_inner_comm _ _
  have hjoint := trkA3_pair_joint_integrable hM hη hg hgsupp
  calc ∫ x, inner ℝ (trkA3_field η x) (g x)
      = ∫ x, (∫ y : Pos, inner ℝ (kC (x - y)) (g x) ∂η) :=
        integral_congr_ae (Filter.Eventually.of_forall hpt)
    _ = ∫ y, (∫ x : Pos, inner ℝ (kC (x - y)) (g x) ∂(volume : Measure Pos)) ∂η :=
        integral_integral_swap hjoint
    _ = ∫ y, trkA3_potential g y ∂η := rfl

end VPFPChaos.Tracking.A3
