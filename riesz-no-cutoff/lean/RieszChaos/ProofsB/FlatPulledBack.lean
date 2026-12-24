module

public import RieszChaos.ProofsB.FlatOperatorBounds

/-!
# Weighted Schur bounds and operator existence for the flat pulled-back kernel
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology ENNReal NNReal InnerProduct InnerProductSpace
open RieszChaos RieszChaos.Proofs RieszChaos.ProofsB
open RieszChaos.FlatM4

namespace RieszChaos.FlatM4

/-- Joint measurability of the physical linearised kernel on a flat profile. -/
theorem flat_linearisedKernel_measurable {α T : ℝ} {f : ℝ → Phase → ℝ}
    (h : FlatProfile α T f) (hα : IsRieszExponent α) {t : ℝ}
    (ht : t ∈ profileTimeInterval T) :
    Measurable (Function.uncurry (linearisedKernel α f t)) := by
  have hψ : Measurable (fun z : Phase => velocityScore f t z) :=
    flat_score_measurable h ht
  have hFcont : Continuous (fun x : Pos => rieszField α f t x) :=
    continuous_iff_continuousAt.2 fun x =>
      (rieszField_hasFDerivAt hα h ht x).continuousAt
  have hp1 : Measurable (fun p : Phase × Phase => p.1.1) :=
    measurable_fst.comp measurable_fst
  have hp2 : Measurable (fun p : Phase × Phase => p.2.1) :=
    measurable_fst.comp measurable_snd
  have hF : Measurable (fun p : Phase × Phase => linearisedForceKernel α f t p.1 p.2) := by
    unfold linearisedForceKernel
    exact ((pr_rieszKernel_measurable α).comp (hp1.sub hp2)).sub
      (hFcont.measurable.comp hp1)
  unfold linearisedKernel
  exact Measurable.inner (hψ.comp measurable_fst) hF

set_option maxHeartbeats 800000 in
/-- Joint measurability of the pulled-back linearised kernel along a flat frame. -/
theorem flat_pulledBackKernel_measurable {α T : ℝ} {f : ℝ → Phase → ℝ}
    (h : FlatProfile α T f) (hα : IsRieszExponent α)
    (D : FlatVlasovFrameData α T f) {t : ℝ} (ht : t ∈ profileTimeInterval T) :
    Measurable (Function.uncurry (pulledBackKernel α f D.Φ t)) := by
  have hL := flat_linearisedKernel_measurable h hα ht
  have hΦ : Measurable (D.Φ t 0) := (D.frame.pushes_measure t ht).measurable
  have hmap : Measurable (fun p : Phase × Phase => (D.Φ t 0 p.1, D.Φ t 0 p.2)) :=
    (hΦ.comp measurable_fst).prodMk (hΦ.comp measurable_snd)
  have hEq : Function.uncurry (pulledBackKernel α f D.Φ t) =
      (Function.uncurry (linearisedKernel α f t)) ∘
        (fun p : Phase × Phase => (D.Φ t 0 p.1, D.Φ t 0 p.2)) := by
    funext p
    rfl
  rw [hEq]
  exact hL.comp hmap

/-- Uniform weighted Schur bounds for the flat pulled-back kernel. -/
theorem flat_pulled_weighted_schur_uniform {α T : ℝ} {f : ℝ → Phase → ℝ}
    (h : FlatProfile α T f) (hα : IsRieszExponent α)
    (D : FlatVlasovFrameData α T f) :
    ∃ Cr Cc : NNReal, ∀ t ∈ profileTimeInterval T,
      (∀ z : Phase,
        ∫⁻ z' : Phase, ‖pulledBackKernel α f D.Φ t z z'‖ₑ *
          ENNReal.ofReal (flatWeight f 0 z') ∂(vlasovMeasure f 0) ≤
          (Cr : ENNReal) * ENNReal.ofReal (flatWeight f 0 z)) ∧
      (∀ z' : Phase,
        ∫⁻ z : Phase, ‖pulledBackKernel α f D.Φ t z z'‖ₑ *
          ENNReal.ofReal (flatWeight f 0 z) ∂(vlasovMeasure f 0) ≤
          (Cc : ENNReal) * ENNReal.ofReal (flatWeight f 0 z')) := by
  obtain ⟨Cψ, hCψ0, hCψb⟩ := flat_score_bound h hα D
  obtain ⟨CF, hCF0, hCFb⟩ := flat_force_weighted_bound h hα
  obtain ⟨Cder, hCder0, hCderb⟩ := flat_fderiv_time_bound h hα D
    (ell := 1 / 4) (by constructor <;> norm_num)
  obtain ⟨CFcol, hCFcol0, hCFcolb⟩ := flat_force_col_half_bound h hα
  obtain ⟨c0, hc0pos, hc0b⟩ := flatWeight_lower_bound h
  let CrReal : ℝ := Cψ * CF
  let CcReal : ℝ := (Cder * CFcol) / c0
  have hCr0 : 0 ≤ CrReal := mul_nonneg hCψ0 hCF0
  have hCc0 : 0 ≤ CcReal := by
    refine div_nonneg (mul_nonneg hCder0 hCFcol0) (le_of_lt hc0pos)
  let Cr : NNReal := ⟨CrReal, hCr0⟩
  let Cc : NNReal := ⟨CcReal, hCc0⟩
  have hCr_eq : (Cr : ENNReal) = ENNReal.ofReal (Cψ * CF) := by
    rw [ENNReal.coe_nnreal_eq]
    rfl
  have hCc_eq : (Cc : ENNReal) = ENNReal.ofReal CcReal := by
    rw [ENNReal.coe_nnreal_eq]
    rfl
  refine ⟨Cr, Cc, fun t ht => ?_⟩
  have hh : (0 : ℝ) ∈ profileTimeInterval T :=
    ⟨le_rfl, by linarith [h.hT]⟩
  have hcomp : ∀ w : Phase, D.Φ t 0 (D.Φ 0 t w) = w := fun w => by
    rw [D.frame.characteristics.composition t ht 0 hh t ht w,
      D.frame.characteristics.identity t ht w]
  have hwt : ∀ w : Phase, flatWeight f 0 (D.Φ 0 t w) = flatWeight f t w := by
    intro w
    unfold flatWeight
    rw [D.density_backward t ht w]
  constructor
  · intro z
    let y : Phase := D.Φ t 0 z
    have hmeas_g : Measurable (fun z' : Phase =>
        ‖pulledBackKernel α f D.Φ t z z'‖ₑ *
          ENNReal.ofReal (flatWeight f 0 z')) := by
      have hL := flat_linearisedKernel_measurable h hα ht
      have hΦ : Measurable (D.Φ t 0) := (D.frame.pushes_measure t ht).measurable
      have hmap : Measurable (fun z' : Phase =>
          (D.Φ t 0 z, D.Φ t 0 z')) :=
        measurable_const.prodMk (hΦ.comp measurable_id)
      have hk : Measurable (fun z' : Phase =>
          ‖pulledBackKernel α f D.Φ t z z'‖ₑ) :=
        (hL.comp hmap).eNorm
      have hw : Measurable (fun z' : Phase => flatWeight f 0 z') :=
        flatWeight_measurable 0 (h.schwartz.contDiff 0 hh).continuous
      exact hk.mul (ENNReal.measurable_ofReal.comp hw)
    have hrew : ∫⁻ z' : Phase, ‖pulledBackKernel α f D.Φ t z z'‖ₑ *
        ENNReal.ofReal (flatWeight f 0 z') ∂(vlasovMeasure f 0) =
        ∫⁻ w : Phase, ‖linearisedKernel α f t y w‖ₑ *
          ENNReal.ofReal (flatWeight f t w) ∂(vlasovMeasure f t) := by
      have hmpb := D.frame.pushes_measure_backward t ht
      have heq := hmpb.lintegral_comp hmeas_g
      rw [← heq]
      refine lintegral_congr fun w => ?_
      have h1 : pulledBackKernel α f D.Φ t z (D.Φ 0 t w) =
          linearisedKernel α f t y w := by
        simp [pulledBackKernel, y, hcomp w]
      rw [h1, hwt w]
    rw [hrew]
    -- bound the score times the weighted force integral
    have hFint : ∀ w : Phase,
        ‖linearisedKernel α f t y w‖ ≤
          ‖velocityScore f t y‖ * ‖linearisedForceKernel α f t y w‖ := by
      intro w
      exact norm_inner_le_norm _ _
    have hstep : ∫⁻ w : Phase, ‖linearisedKernel α f t y w‖ₑ *
        ENNReal.ofReal (flatWeight f t w) ∂(vlasovMeasure f t) ≤
        ENNReal.ofReal ‖velocityScore f t y‖ *
          ENNReal.ofReal CF := by
      have hsplit : ∫⁻ w : Phase, ‖linearisedKernel α f t y w‖ₑ *
          ENNReal.ofReal (flatWeight f t w) ∂(vlasovMeasure f t) ≤
          ∫⁻ w : Phase, ENNReal.ofReal ‖velocityScore f t y‖ *
            (ENNReal.ofReal ‖linearisedForceKernel α f t y w‖ *
              ENNReal.ofReal (flatWeight f t w)) ∂(vlasovMeasure f t) := by
        refine lintegral_mono fun w => ?_
        have h1 : ‖linearisedKernel α f t y w‖ₑ ≤
            ENNReal.ofReal (‖velocityScore f t y‖ *
              ‖linearisedForceKernel α f t y w‖) := by
          rw [Real.eNorm_eq_ofReal_abs]
          refine ENNReal.ofReal_le_ofReal ?_
          simpa [Real.norm_eq_abs] using hFint w
        calc ‖linearisedKernel α f t y w‖ₑ * ENNReal.ofReal (flatWeight f t w)
            ≤ ENNReal.ofReal (‖velocityScore f t y‖ *
                ‖linearisedForceKernel α f t y w‖) *
                ENNReal.ofReal (flatWeight f t w) :=
              mul_le_mul_of_nonneg_right h1 bot_le
          _ = ENNReal.ofReal ‖velocityScore f t y‖ *
                (ENNReal.ofReal ‖linearisedForceKernel α f t y w‖ *
                  ENNReal.ofReal (flatWeight f t w)) := by
              rw [ENNReal.ofReal_mul (norm_nonneg _)]
              ring
      refine hsplit.trans ?_
      rw [lintegral_const_mul' (ENNReal.ofReal ‖velocityScore f t y‖)
        (fun w : Phase => ENNReal.ofReal ‖linearisedForceKernel α f t y w‖ *
          ENNReal.ofReal (flatWeight f t w)) ENNReal.ofReal_ne_top]
      gcongr
      simpa [linearisedForceKernel, position] using hCFb t ht y.1
    refine hstep.trans ?_
    -- score bound and weight comparison
    have hscore_le : ‖velocityScore f t y‖ ≤ Cψ * flatWeight f t y := by
      by_cases hzy : f t y = 0
      · have hψ0 : velocityScore f t y = 0 := velocityScore_of_zero f t y hzy
        have hw1 : flatWeight f t y = 1 := by simp [flatWeight, hzy]
        rw [hψ0, norm_zero, hw1, mul_one]
        exact hCψ0
      · have hpos : 0 < f t y := lt_of_le_of_ne (h.nonnegative t ht y) (Ne.symm hzy)
        have hsb := hCψb t ht y
        have hw : flatWeight f t y = (f t y) ^ (-(1 / 4 : ℝ)) := by
          simp [flatWeight, hzy]
        rw [hw]
        exact hsb
    have hyw : flatWeight f t y = flatWeight f 0 z := by
      unfold flatWeight
      rw [D.density_forward t ht z]
    calc ENNReal.ofReal ‖velocityScore f t y‖ * ENNReal.ofReal CF
        ≤ ENNReal.ofReal (Cψ * flatWeight f t y) * ENNReal.ofReal CF := by
          gcongr
      _ = ENNReal.ofReal (Cψ * CF) * ENNReal.ofReal (flatWeight f t y) := by
          rw [ENNReal.ofReal_mul hCψ0, ENNReal.ofReal_mul hCψ0]
          ring
      _ = ENNReal.ofReal (Cψ * CF) * ENNReal.ofReal (flatWeight f 0 z) := by rw [hyw]
      _ = (Cr : ENNReal) * ENNReal.ofReal (flatWeight f 0 z) := by
          rw [hCr_eq]
  · intro z'
    let y' : Phase := D.Φ t 0 z'
    have hmeas_g : Measurable (fun z : Phase =>
        ‖pulledBackKernel α f D.Φ t z z'‖ₑ *
          ENNReal.ofReal (flatWeight f 0 z)) := by
      have hL := flat_linearisedKernel_measurable h hα ht
      have hΦ : Measurable (D.Φ t 0) := (D.frame.pushes_measure t ht).measurable
      have hmap : Measurable (fun z : Phase =>
          (D.Φ t 0 z, D.Φ t 0 z')) :=
        (hΦ.comp measurable_id).prodMk measurable_const
      have hk : Measurable (fun z : Phase =>
          ‖pulledBackKernel α f D.Φ t z z'‖ₑ) :=
        (hL.comp hmap).eNorm
      have hw : Measurable (fun z : Phase => flatWeight f 0 z) :=
        flatWeight_measurable 0 (h.schwartz.contDiff 0 hh).continuous
      exact hk.mul (ENNReal.measurable_ofReal.comp hw)
    have hrew : ∫⁻ z : Phase, ‖pulledBackKernel α f D.Φ t z z'‖ₑ *
        ENNReal.ofReal (flatWeight f 0 z) ∂(vlasovMeasure f 0) =
        ∫⁻ w : Phase, ‖linearisedKernel α f t w y'‖ₑ *
          ENNReal.ofReal (flatWeight f t w) ∂(vlasovMeasure f t) := by
      have hmpb := D.frame.pushes_measure_backward t ht
      have heq := hmpb.lintegral_comp hmeas_g
      rw [← heq]
      refine lintegral_congr fun w => ?_
      have h1 : pulledBackKernel α f D.Φ t (D.Φ 0 t w) z' =
          linearisedKernel α f t w y' := by
        simp [pulledBackKernel, y', hcomp w]
      rw [h1, hwt w]
    rw [hrew]
    have hconv : ∫⁻ w : Phase, ‖linearisedKernel α f t w y'‖ₑ *
        ENNReal.ofReal (flatWeight f t w) ∂(vlasovMeasure f t) =
        ∫⁻ w : Phase, ENNReal.ofReal (f t w) *
          (‖linearisedKernel α f t w y'‖ₑ * ENNReal.ofReal (flatWeight f t w))
          ∂(volume : Measure Phase) := by
      unfold vlasovMeasure
      have hmeasG : Measurable (fun w : Phase =>
          ‖linearisedKernel α f t w y'‖ₑ * ENNReal.ofReal (flatWeight f t w)) := by
        have hL := flat_linearisedKernel_measurable h hα ht
        have hmap : Measurable (fun w : Phase => (w, y')) :=
          measurable_id.prodMk measurable_const
        exact (hL.comp hmap).eNorm.mul
          (ENNReal.measurable_ofReal.comp
            (flatWeight_measurable t (h.schwartz.contDiff t ht).continuous))
      exact lintegral_withDensity_eq_lintegral_mul _ (flat_density_measurable h ht) hmeasG
    rw [hconv]
    have hpoint : ∀ w : Phase,
        ENNReal.ofReal (f t w) *
          (‖linearisedKernel α f t w y'‖ₑ * ENNReal.ofReal (flatWeight f t w)) ≤
        ENNReal.ofReal Cder *
          (ENNReal.ofReal ((f t w) ^ (1 / 2 : ℝ)) *
            ENNReal.ofReal ‖linearisedForceKernel α f t w y'‖) := by
      intro w
      have hnnf := h.nonnegative t ht w
      have hlin : ‖linearisedKernel α f t w y'‖ₑ ≤
          ENNReal.ofReal (‖velocityScore f t w‖ *
            ‖linearisedForceKernel α f t w y'‖) := by
        rw [Real.eNorm_eq_ofReal_abs]
        refine ENNReal.ofReal_le_ofReal ?_
        have h1 : |linearisedKernel α f t w y'| ≤
            ‖velocityScore f t w‖ * ‖linearisedForceKernel α f t w y'‖ := by
          have hinner : linearisedKernel α f t w y' =
              (inner ℝ (velocityScore f t w) (linearisedForceKernel α f t w y') : ℝ) := rfl
          rw [hinner]
          exact abs_real_inner_le_norm (velocityScore f t w)
            (linearisedForceKernel α f t w y')
        exact h1
      have hprod_le : f t w * ‖velocityScore f t w‖ * flatWeight f t w ≤
          Cder * (f t w) ^ (1 / 2 : ℝ) := by
        by_cases hzw : f t w = 0
        · have hwzero : flatWeight f t w = 1 := by simp [flatWeight, hzw]
          rw [hzw, hwzero, Real.zero_rpow (by norm_num : (1 / 2 : ℝ) ≠ 0)]
          simp
        · have hpos : 0 < f t w := lt_of_le_of_ne hnnf (Ne.symm hzw)
          have hw : flatWeight f t w = (f t w) ^ (-(1 / 4 : ℝ)) := by
            simp [flatWeight, hzw]
          have hscore := flat_fderiv_score_le h ht w
          have hder := hCderb t ht w
          have h1 : f t w * ‖velocityScore f t w‖ * flatWeight f t w ≤
              ‖fderiv ℝ (f t) w‖ * flatWeight f t w := by
            exact mul_le_mul_of_nonneg_right hscore (le_of_lt (flatWeight_pos f t w hnnf))
          have hder' := hder
          rw [show (1 : ℝ) - 1 / 4 = 3 / 4 by norm_num] at hder' 
          have h2 : ‖fderiv ℝ (f t) w‖ * flatWeight f t w ≤
              Cder * (f t w) ^ (3 / 4 : ℝ) * (f t w) ^ (-(1 / 4 : ℝ)) := by
            rw [hw]
            exact mul_le_mul_of_nonneg_right hder' (Real.rpow_nonneg hpos.le _)
          have h3 : Cder * (f t w) ^ (3 / 4 : ℝ) * (f t w) ^ (-(1 / 4 : ℝ)) =
              Cder * (f t w) ^ (1 / 2 : ℝ) := by
            rw [mul_assoc, ← Real.rpow_add hpos]
            congr 2
            norm_num
          exact h1.trans (h2.trans_eq h3)
      calc ENNReal.ofReal (f t w) *
            (‖linearisedKernel α f t w y'‖ₑ * ENNReal.ofReal (flatWeight f t w))
          ≤ ENNReal.ofReal (f t w) *
              (ENNReal.ofReal (‖velocityScore f t w‖ *
                  ‖linearisedForceKernel α f t w y'‖) *
                ENNReal.ofReal (flatWeight f t w)) := by
            gcongr
        _ = ENNReal.ofReal (f t w * ‖velocityScore f t w‖ * flatWeight f t w) *
              ENNReal.ofReal ‖linearisedForceKernel α f t w y'‖ := by
            rw [ENNReal.ofReal_mul (norm_nonneg (velocityScore f t w))]
            have h1 : ENNReal.ofReal (f t w * ‖velocityScore f t w‖ * flatWeight f t w) =
                ENNReal.ofReal (f t w) * ENNReal.ofReal ‖velocityScore f t w‖ *
                  ENNReal.ofReal (flatWeight f t w) := by
              rw [ENNReal.ofReal_mul (mul_nonneg hnnf (norm_nonneg _)),
                ENNReal.ofReal_mul hnnf]
            rw [h1]
            ring
        _ ≤ ENNReal.ofReal (Cder * (f t w) ^ (1 / 2 : ℝ)) *
              ENNReal.ofReal ‖linearisedForceKernel α f t w y'‖ := by
            exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hprod_le) bot_le
        _ = ENNReal.ofReal Cder *
              (ENNReal.ofReal ((f t w) ^ (1 / 2 : ℝ)) *
                ENNReal.ofReal ‖linearisedForceKernel α f t w y'‖) := by
            rw [ENNReal.ofReal_mul hCder0]
            ring
    have hforce : ∫⁻ w : Phase, ENNReal.ofReal ((f t w) ^ (1 / 2 : ℝ)) *
        ENNReal.ofReal ‖linearisedForceKernel α f t w y'‖ ∂(volume : Measure Phase) ≤
        ENNReal.ofReal CFcol := by
      calc ∫⁻ w : Phase, ENNReal.ofReal ((f t w) ^ (1 / 2 : ℝ)) *
            ENNReal.ofReal ‖linearisedForceKernel α f t w y'‖ ∂(volume : Measure Phase)
          = ∫⁻ w : Phase, ENNReal.ofReal ‖rieszKernel α (w.1 - y'.1) -
                rieszField α f t w.1‖ *
              ENNReal.ofReal ((f t w) ^ (1 / 2 : ℝ)) ∂(volume : Measure Phase) := by
            refine lintegral_congr fun w => ?_
            simp [linearisedForceKernel, position]
            ring
        _ ≤ ENNReal.ofReal CFcol := hCFcolb t ht y'.1
    calc ∫⁻ w : Phase, ENNReal.ofReal (f t w) *
          (‖linearisedKernel α f t w y'‖ₑ * ENNReal.ofReal (flatWeight f t w))
          ∂(volume : Measure Phase)
        ≤ ∫⁻ w : Phase, ENNReal.ofReal Cder *
            (ENNReal.ofReal ((f t w) ^ (1 / 2 : ℝ)) *
              ENNReal.ofReal ‖linearisedForceKernel α f t w y'‖)
            ∂(volume : Measure Phase) := lintegral_mono hpoint
      _ = ENNReal.ofReal Cder *
            ∫⁻ w : Phase, ENNReal.ofReal ((f t w) ^ (1 / 2 : ℝ)) *
              ENNReal.ofReal ‖linearisedForceKernel α f t w y'‖
              ∂(volume : Measure Phase) := by
          rw [lintegral_const_mul' (ENNReal.ofReal Cder) _ ENNReal.ofReal_ne_top]
      _ ≤ ENNReal.ofReal Cder * ENNReal.ofReal CFcol :=
          mul_le_mul_of_nonneg_left hforce bot_le
      _ = ENNReal.ofReal (Cder * CFcol) := by rw [← ENNReal.ofReal_mul hCder0]
      _ ≤ (Cc : ENNReal) * ENNReal.ofReal (flatWeight f 0 z') := by
          have hCfh0 : 0 ≤ Cder * CFcol := mul_nonneg hCder0 hCFcol0
          have hwle : c0 ≤ flatWeight f t y' := hc0b t ht y'
          have hconst_le : Cder * CFcol ≤ CcReal * flatWeight f t y' := by
            have hCc_mul : CcReal * c0 = Cder * CFcol := by
              dsimp [CcReal]
              field_simp [ne_of_gt hc0pos]
            calc Cder * CFcol = CcReal * c0 := hCc_mul.symm
              _ ≤ CcReal * flatWeight f t y' :=
                  mul_le_mul_of_nonneg_left hwle hCc0
          have hle_enn : ENNReal.ofReal (Cder * CFcol) ≤
              ENNReal.ofReal CcReal * ENNReal.ofReal (flatWeight f t y') := by
            rw [← ENNReal.ofReal_mul hCc0]
            exact ENNReal.ofReal_le_ofReal hconst_le
          have hyw : flatWeight f t y' = flatWeight f 0 z' := by
            unfold flatWeight
            rw [D.density_forward t ht z']
          rw [hCc_eq]
          simpa [hyw] using hle_enn

end RieszChaos.FlatM4
