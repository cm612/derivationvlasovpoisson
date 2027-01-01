module

public import VPFPChaos.Tracking.Interface.A3
public import VPFPChaos.Tracking.A3.Pairing
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# A3 support: elementary kernel and field bounds

Basic properties of the Coulomb kernel `kC` and of the field `trkA3_field η` when `η`
is a probability measure with a bounded density.  These are the deterministic kernel
estimates needed before the maximal-function and coupling argument for block A3.
-/

@[expose] public section

noncomputable section

namespace VPFPChaos.Tracking.A3

open CoulombCutoff MeasureTheory Set Metric
open scoped NNReal ENNReal Pointwise

open VPFPChaos.Tracking.Interface

/-- The field of a probability measure with density at most `M` is bounded uniformly in the
point and in the measure, by an absolute multiple of `1 + M`. -/
theorem trkA3_field_bounded :
    ∃ C : ℝ, 0 < C ∧
      ∀ (M : ℝ), 0 < M → ∀ (η : Measure Pos),
        IsProbabilityMeasure η →
        η ≤ ENNReal.ofReal M • (volume : Measure Pos) →
        ∀ x : Pos, ‖trkA3_field η x‖ ≤ C * (1 + M) := by
  let I : ℝ≥0∞ := ∫⁻ z in closedBall (0 : Pos) 1, ENNReal.ofReal ‖kC z‖
  have hI : I < ⊤ := trkA3_pair_lintegral_kC_unitBall_lt_top
  let c : ℝ := I.toReal
  have hc0 : 0 ≤ c := ENNReal.toReal_nonneg
  have hIeq : ENNReal.ofReal c = I := ENNReal.ofReal_toReal hI.ne
  refine ⟨max 1 (c + 1), by positivity, ?_⟩
  intro M hM η hprob hη x
  have hM0 : ENNReal.ofReal M ≠ ⊤ := ENNReal.ofReal_ne_top
  let g : Pos → ℝ := fun y => ‖kC (x - y)‖
  have hkmeas : Measurable (fun y : Pos => kC (x - y)) :=
    trkA3_pair_measurable_kC.comp (measurable_const.sub measurable_id)
  have hgmeas : Measurable g := hkmeas.norm
  have hgmeasE : Measurable (fun y : Pos => ENNReal.ofReal ‖kC (x - y)‖) :=
    ENNReal.measurable_ofReal.comp hgmeas
  set s : Set Pos := closedBall x 1 with hsdef
  have hsmeas : MeasurableSet s := measurableSet_closedBall
  -- integral over the unit ball around `x`
  have hball_le :
      (∫⁻ y in s, ENNReal.ofReal ‖kC (x - y)‖ ∂η) ≤ ENNReal.ofReal M * I := by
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
  -- integral over the complement
  have hcompl_le :
      (∫⁻ y in sᶜ, ENNReal.ofReal ‖kC (x - y)‖ ∂η) ≤ 1 := by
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
  -- assemble
  have htotE : (∫⁻ y, ENNReal.ofReal ‖kC (x - y)‖ ∂η) ≤
      ENNReal.ofReal (M * c + 1) := by
    have hsplit := lintegral_add_compl (μ := η)
      (fun y : Pos => ENNReal.ofReal ‖kC (x - y)‖) hsmeas
    rw [← hsplit]
    have hball2 : (∫⁻ y in s, ENNReal.ofReal ‖kC (x - y)‖ ∂η) ≤
        ENNReal.ofReal (M * c) := by
      have h := hball_le
      rwa [← hIeq, ← ENNReal.ofReal_mul hM.le] at h
    calc (∫⁻ y in s, ENNReal.ofReal ‖kC (x - y)‖ ∂η) +
          ∫⁻ y in sᶜ, ENNReal.ofReal ‖kC (x - y)‖ ∂η
        ≤ ENNReal.ofReal (M * c) + 1 := add_le_add hball2 hcompl_le
      _ = ENNReal.ofReal (M * c + 1) := by
          rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add (by positivity) (by norm_num)]
  -- Bochner integrability
  have hfin : (∫⁻ y, ‖kC (x - y)‖ₑ ∂η) < ⊤ := by
    have heq : (∫⁻ y, ‖kC (x - y)‖ₑ ∂η) =
        ∫⁻ y, ENNReal.ofReal ‖kC (x - y)‖ ∂η := by
      refine lintegral_congr fun y => ?_
      rw [← ofReal_norm]
    rw [heq]
    exact lt_of_le_of_lt htotE (by simp)
  have hint : Integrable (fun y : Pos => kC (x - y)) η :=
    ⟨hkmeas.aestronglyMeasurable, hfin⟩
  have hnormint : Integrable (fun y : Pos => ‖kC (x - y)‖) η := hint.norm
  calc ‖trkA3_field η x‖ = ‖∫ y, kC (x - y) ∂η‖ := rfl
    _ ≤ ∫ y, ‖kC (x - y)‖ ∂η := norm_integral_le_integral_norm _
    _ ≤ M * c + 1 := by
      have hEn : ENNReal.ofReal (∫ y, ‖kC (x - y)‖ ∂η) =
          ∫⁻ y, ENNReal.ofReal ‖kC (x - y)‖ ∂η :=
        ofReal_integral_eq_lintegral_ofReal hnormint
          (Filter.Eventually.of_forall fun y => norm_nonneg _)
      have hle := htotE
      rw [← hEn] at hle
      exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hle
    _ ≤ max 1 (c + 1) * (1 + M) := by
      have h1 : 1 ≤ max 1 (c + 1) := le_max_left _ _
      have hcD : c ≤ max 1 (c + 1) := by
        have h := le_max_right (1 : ℝ) (c + 1)
        linarith
      have hmul : M * c ≤ M * max 1 (c + 1) :=
        mul_le_mul_of_nonneg_left hcD hM.le
      nlinarith

end VPFPChaos.Tracking.A3
