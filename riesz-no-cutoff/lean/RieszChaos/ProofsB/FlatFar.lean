module

public import RieszChaos.ProofsB.FlatPulledBack

/-!
# Regularised far kernel for the flat profile

Weighted Schur bounds, operator existence and Hilbert–Schmidt continuity for
the regularised far part `pr_farK` used in the three-epsilon continuity proof.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology ENNReal NNReal InnerProduct InnerProductSpace
open RieszChaos RieszChaos.Proofs RieszChaos.ProofsB
open RieszChaos.FlatM4

namespace RieszChaos.FlatM4

/-- `∫ flatWeight_t dμ_t = ∫ f_t^{3/4} dz`. -/
lemma flat_weight_lintegral_mu {α T : ℝ} {f : ℝ → Phase → ℝ} (h : FlatProfile α T f)
    {t : ℝ} (ht : t ∈ profileTimeInterval T) :
    ∫⁻ w : Phase, ENNReal.ofReal (flatWeight f t w) ∂(vlasovMeasure f t) =
      ∫⁻ w : Phase, ENNReal.ofReal ((f t w) ^ (3 / 4 : ℝ)) ∂(volume : Measure Phase) := by
  unfold vlasovMeasure
  have hmeasG : Measurable (fun w : Phase => ENNReal.ofReal (flatWeight f t w)) :=
    ENNReal.measurable_ofReal.comp
      (flatWeight_measurable t (h.schwartz.contDiff t ht).continuous)
  rw [lintegral_withDensity_eq_lintegral_mul _ (flat_density_measurable h ht) hmeasG]
  refine lintegral_congr fun w => ?_
  have hnn := h.nonnegative t ht w
  have hmul := flatWeight_mul (f := f) (t := t) w hnn
  calc ENNReal.ofReal (f t w) * ENNReal.ofReal (flatWeight f t w)
      = ENNReal.ofReal (flatWeight f t w * f t w) := by
          rw [ENNReal.ofReal_mul (le_of_lt (flatWeight_pos f t w hnn))]
          ring
    _ = ENNReal.ofReal ((f t w) ^ (3 / 4 : ℝ)) := by rw [hmul]

/-- The weighted `flatWeight` mass is uniformly bounded. -/
theorem flat_weight_lintegral_mu_bound {α T : ℝ} {f : ℝ → Phase → ℝ} (h : FlatProfile α T f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ profileTimeInterval T,
      ∫⁻ w : Phase, ENNReal.ofReal (flatWeight f t w) ∂(vlasovMeasure f t) ≤
        ENNReal.ofReal C := by
  obtain ⟨C, hC, hCb⟩ := flat_value_rpow_integrable h (p := 3 / 4) (by norm_num)
  refine ⟨C, hC, fun t ht => ?_⟩
  rw [flat_weight_lintegral_mu h ht]
  have hint := hCb t ht
  exact (ofReal_integral_eq_lintegral_ofReal hint.1
    (Filter.Eventually.of_forall fun w => Real.rpow_nonneg (h.nonnegative t ht w) _)).symm.trans_le
    (ENNReal.ofReal_le_ofReal hint.2)

/-- Pointwise weighted score bound in terms of `‖D f_t‖`. -/
lemma flat_score_weight_pointwise {α T : ℝ} {f : ℝ → Phase → ℝ}
    (h : FlatProfile α T f) {t : ℝ} (ht : t ∈ profileTimeInterval T) (w : Phase)
    {Cder : ℝ} (hCder : ‖fderiv ℝ (f t) w‖ ≤ Cder * (f t w) ^ (3 / 4 : ℝ)) :
    f t w * ‖velocityScore f t w‖ * flatWeight f t w ≤
      Cder * (f t w) ^ (1 / 2 : ℝ) := by
  have hnnf := h.nonnegative t ht w
  by_cases hzw : f t w = 0
  · have hwzero : flatWeight f t w = 1 := by simp [flatWeight, hzw]
    rw [hzw, hwzero, Real.zero_rpow (by norm_num : (1 / 2 : ℝ) ≠ 0)]
    simp
  · have hpos : 0 < f t w := lt_of_le_of_ne hnnf (Ne.symm hzw)
    have hw : flatWeight f t w = (f t w) ^ (-(1 / 4 : ℝ)) := by
      simp [flatWeight, hzw]
    have hscore := flat_fderiv_score_le h ht w
    have h1 : f t w * ‖velocityScore f t w‖ * flatWeight f t w ≤
        ‖fderiv ℝ (f t) w‖ * flatWeight f t w :=
      mul_le_mul_of_nonneg_right hscore (le_of_lt (flatWeight_pos f t w hnnf))
    have h2 : ‖fderiv ℝ (f t) w‖ * flatWeight f t w ≤
        Cder * (f t w) ^ (3 / 4 : ℝ) * (f t w) ^ (-(1 / 4 : ℝ)) := by
      rw [hw]
      exact mul_le_mul_of_nonneg_right hCder (Real.rpow_nonneg hpos.le _)
    have h3 : Cder * (f t w) ^ (3 / 4 : ℝ) * (f t w) ^ (-(1 / 4 : ℝ)) =
        Cder * (f t w) ^ (1 / 2 : ℝ) := by
      rw [mul_assoc, ← Real.rpow_add hpos]
      congr 2
      norm_num
    exact h1.trans (h2.trans_eq h3)

/-- Uniform bound on `∫ |ψ_t| flatWeight_t dμ_t`. -/
theorem flat_score_weight_lintegral_bound {α T : ℝ} {f : ℝ → Phase → ℝ}
    (h : FlatProfile α T f) (hα : IsRieszExponent α)
    (D : FlatVlasovFrameData α T f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ profileTimeInterval T,
      ∫⁻ w : Phase, ENNReal.ofReal ‖velocityScore f t w‖ *
        ENNReal.ofReal (flatWeight f t w) ∂(vlasovMeasure f t) ≤ ENNReal.ofReal C := by
  obtain ⟨Cder, hCder0, hCderb⟩ := flat_fderiv_time_bound h hα D
    (ell := 1 / 4) (by constructor <;> norm_num)
  have hCderb' : ∀ t ∈ profileTimeInterval T, ∀ w : Phase,
      ‖fderiv ℝ (f t) w‖ ≤ Cder * (f t w) ^ (3 / 4 : ℝ) := by
    intro t ht w
    have h1 := hCderb t ht w
    rw [show (1 : ℝ) - 1 / 4 = 3 / 4 by norm_num] at h1
    exact h1
  obtain ⟨Cint, hCint, hCintb⟩ := flat_value_rpow_integrable h (p := 1 / 2) (by norm_num)
  refine ⟨Cder * Cint, mul_nonneg hCder0 hCint, fun t ht => ?_⟩
  have hmeasG : Measurable (fun w : Phase =>
      ENNReal.ofReal ‖velocityScore f t w‖ * ENNReal.ofReal (flatWeight f t w)) := by
    exact (ENNReal.measurable_ofReal.comp (flat_score_measurable h ht).norm).mul
      (ENNReal.measurable_ofReal.comp
        (flatWeight_measurable t (h.schwartz.contDiff t ht).continuous))
  have hconv : ∫⁻ w : Phase, ENNReal.ofReal ‖velocityScore f t w‖ *
      ENNReal.ofReal (flatWeight f t w) ∂(vlasovMeasure f t) =
      ∫⁻ w : Phase, ENNReal.ofReal (f t w) *
        (ENNReal.ofReal ‖velocityScore f t w‖ * ENNReal.ofReal (flatWeight f t w))
        ∂(volume : Measure Phase) := by
    unfold vlasovMeasure
    exact lintegral_withDensity_eq_lintegral_mul _ (flat_density_measurable h ht) hmeasG
  rw [hconv]
  have hpoint : ∀ w : Phase,
      ENNReal.ofReal (f t w) *
        (ENNReal.ofReal ‖velocityScore f t w‖ * ENNReal.ofReal (flatWeight f t w)) ≤
      ENNReal.ofReal Cder * ENNReal.ofReal ((f t w) ^ (1 / 2 : ℝ)) := by
    intro w
    have hnnf := h.nonnegative t ht w
    calc ENNReal.ofReal (f t w) *
          (ENNReal.ofReal ‖velocityScore f t w‖ * ENNReal.ofReal (flatWeight f t w))
        = ENNReal.ofReal (f t w * ‖velocityScore f t w‖ * flatWeight f t w) := by
          have h1 : ENNReal.ofReal (f t w) * ENNReal.ofReal ‖velocityScore f t w‖ =
              ENNReal.ofReal (f t w * ‖velocityScore f t w‖) :=
            (ENNReal.ofReal_mul hnnf).symm
          have h2 : ENNReal.ofReal (f t w * ‖velocityScore f t w‖) *
                ENNReal.ofReal (flatWeight f t w) =
              ENNReal.ofReal (f t w * ‖velocityScore f t w‖ * flatWeight f t w) :=
            (ENNReal.ofReal_mul (mul_nonneg hnnf (norm_nonneg _))).symm
          calc ENNReal.ofReal (f t w) *
                (ENNReal.ofReal ‖velocityScore f t w‖ * ENNReal.ofReal (flatWeight f t w))
              = (ENNReal.ofReal (f t w) * ENNReal.ofReal ‖velocityScore f t w‖) *
                  ENNReal.ofReal (flatWeight f t w) := by ring
            _ = ENNReal.ofReal (f t w * ‖velocityScore f t w‖) *
                  ENNReal.ofReal (flatWeight f t w) := by rw [h1]
            _ = ENNReal.ofReal (f t w * ‖velocityScore f t w‖ * flatWeight f t w) := by
                rw [h2]
      _ ≤ ENNReal.ofReal (Cder * (f t w) ^ (1 / 2 : ℝ)) :=
          ENNReal.ofReal_le_ofReal
            (flat_score_weight_pointwise h ht w (hCderb' t ht w))
      _ = ENNReal.ofReal Cder * ENNReal.ofReal ((f t w) ^ (1 / 2 : ℝ)) := by
          rw [ENNReal.ofReal_mul hCder0]
  calc ∫⁻ w : Phase, ENNReal.ofReal (f t w) *
        (ENNReal.ofReal ‖velocityScore f t w‖ * ENNReal.ofReal (flatWeight f t w))
        ∂(volume : Measure Phase)
      ≤ ∫⁻ w : Phase, ENNReal.ofReal Cder *
          ENNReal.ofReal ((f t w) ^ (1 / 2 : ℝ)) ∂(volume : Measure Phase) :=
        lintegral_mono hpoint
    _ = ENNReal.ofReal Cder *
          ∫⁻ w : Phase, ENNReal.ofReal ((f t w) ^ (1 / 2 : ℝ))
            ∂(volume : Measure Phase) := by
        rw [lintegral_const_mul' (ENNReal.ofReal Cder) _ ENNReal.ofReal_ne_top]
    _ ≤ ENNReal.ofReal Cder * ENNReal.ofReal Cint :=
        mul_le_mul_of_nonneg_left (by
          have hint := hCintb t ht
          exact (ofReal_integral_eq_lintegral_ofReal hint.1
            (Filter.Eventually.of_forall fun w => Real.rpow_nonneg (h.nonnegative t ht w) _)).symm.trans_le
            (ENNReal.ofReal_le_ofReal hint.2)) bot_le
    _ = ENNReal.ofReal (Cder * Cint) := by rw [← ENNReal.ofReal_mul hCder0]

/-- Joint measurability of the regularised far kernel on a flat profile. -/
theorem flat_pr_farK_measurable {α T : ℝ} {f : ℝ → Phase → ℝ}
    (h : FlatProfile α T f) (hα : IsRieszExponent α)
    (D : FlatVlasovFrameData α T f) {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    {R : ℝ} (hR : 0 < R) {t : ℝ} (ht : t ∈ profileTimeInterval T) :
    Measurable (Function.uncurry (pr_farK α f D.Φ χ R t)) := by
  have hψ : Measurable (fun z : Phase => velocityScore f t z) :=
    flat_score_measurable h ht
  have hFcont : Continuous (fun x : Pos => rieszField α f t x) :=
    continuous_iff_continuousAt.2 fun x =>
      (rieszField_hasFDerivAt hα h ht x).continuousAt
  have hKcont : Continuous (fun q : Phase × Phase =>
      regularisedKernel α χ R (q.1.1 - q.2.1)) :=
    (pr_regKernel_continuous hα hχ hR).comp
      (continuous_fst.fst.sub continuous_snd.fst)
  have hEcont : Continuous (fun q : Phase × Phase => rieszField α f t q.1.1) :=
    hFcont.comp continuous_fst.fst
  have hinner : Measurable (fun q : Phase × Phase =>
      ⟪velocityScore f t q.1,
        regularisedKernel α χ R (q.1.1 - q.2.1) - rieszField α f t q.1.1⟫_ℝ) :=
    Measurable.inner (hψ.comp measurable_fst) (hKcont.sub hEcont).measurable
  have hΦ : Measurable (D.Φ t 0) := (D.frame.pushes_measure t ht).measurable
  have hmap : Measurable (fun p : Phase × Phase =>
      (D.Φ t 0 p.1, D.Φ t 0 p.2)) :=
    (hΦ.comp measurable_fst).prodMk (hΦ.comp measurable_snd)
  have hEq : Function.uncurry (pr_farK α f D.Φ χ R t) =
      (fun q : Phase × Phase =>
        ⟪velocityScore f t q.1,
          regularisedKernel α χ R (q.1.1 - q.2.1) - rieszField α f t q.1.1⟫_ℝ) ∘
        (fun p : Phase × Phase => (D.Φ t 0 p.1, D.Φ t 0 p.2)) := by
    funext p
    rfl
  rw [hEq]
  exact hinner.comp hmap

/-- Uniform weighted Schur bounds for the regularised far kernel. -/
theorem flat_far_weighted_schur_uniform {α T : ℝ} {f : ℝ → Phase → ℝ}
    (h : FlatProfile α T f) (hα : IsRieszExponent α)
    (D : FlatVlasovFrameData α T f) {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    {R : ℝ} (hR : 0 < R) :
    ∃ Cr Cc : NNReal, ∀ t ∈ profileTimeInterval T,
      (∀ z : Phase,
        ∫⁻ z' : Phase, ‖pr_farK α f D.Φ χ R t z z'‖ₑ *
          ENNReal.ofReal (flatWeight f 0 z') ∂(vlasovMeasure f 0) ≤
          (Cr : ENNReal) * ENNReal.ofReal (flatWeight f 0 z)) ∧
      (∀ z' : Phase,
        ∫⁻ z : Phase, ‖pr_farK α f D.Φ χ R t z z'‖ₑ *
          ENNReal.ofReal (flatWeight f 0 z) ∂(vlasovMeasure f 0) ≤
          (Cc : ENNReal) * ENNReal.ofReal (flatWeight f 0 z')) := by
  obtain ⟨Cψ, hCψ0, hCψb⟩ := flat_score_bound h hα D
  obtain ⟨CE, hCE0, hCEb⟩ := flat_field_bounded h hα
  obtain ⟨Cw, hCw0, hCwb⟩ := flat_weight_lintegral_mu_bound h
  obtain ⟨Csw, hCsw0, hCswb⟩ := flat_score_weight_lintegral_bound h hα D
  obtain ⟨c0, hc0pos, hc0b⟩ := flatWeight_lower_bound h
  let MR : ℝ := R ^ (-α) + CE
  have hMR0 : 0 ≤ MR := add_nonneg (Real.rpow_nonneg hR.le _) hCE0
  let CrReal : ℝ := Cψ * MR * Cw
  let CcReal : ℝ := (MR * Csw) / c0
  have hCr0 : 0 ≤ CrReal := mul_nonneg (mul_nonneg hCψ0 hMR0) hCw0
  have hCc0 : 0 ≤ CcReal := div_nonneg (mul_nonneg hMR0 hCsw0) (le_of_lt hc0pos)
  let Cr : NNReal := ⟨CrReal, hCr0⟩
  let Cc : NNReal := ⟨CcReal, hCc0⟩
  have hCr_eq : (Cr : ENNReal) = ENNReal.ofReal CrReal := by
    rw [ENNReal.coe_nnreal_eq]; rfl
  have hCc_eq : (Cc : ENNReal) = ENNReal.ofReal CcReal := by
    rw [ENNReal.coe_nnreal_eq]; rfl
  refine ⟨Cr, Cc, fun t ht => ?_⟩
  have hh : (0 : ℝ) ∈ profileTimeInterval T :=
    ⟨le_rfl, by linarith [h.hT]⟩
  have hwt : ∀ w : Phase, flatWeight f 0 (D.Φ 0 t w) = flatWeight f t w := by
    intro w
    unfold flatWeight
    rw [D.density_backward t ht w]
  have hcomp : ∀ w : Phase, D.Φ t 0 (D.Φ 0 t w) = w := fun w => by
    rw [D.frame.characteristics.composition t ht 0 hh t ht w,
      D.frame.characteristics.identity t ht w]
  constructor
  · intro z
    let y : Phase := D.Φ t 0 z
    have hforce : ∀ z' : Phase, ‖pr_farK α f D.Φ χ R t z z'‖ ≤ ‖velocityScore f t y‖ * MR := by
      intro z'
      unfold pr_farK
      refine (abs_real_inner_le_norm _ _).trans ?_
      have h1 : ‖regularisedKernel α χ R (y.1 - (D.Φ t 0 z').1) -
          rieszField α f t y.1‖ ≤ MR :=
        (norm_sub_le _ _).trans
          (add_le_add (pr_regKernel_bound hα hχ hR _) (hCEb t ht y.1))
      exact (mul_le_mul_of_nonneg_left h1 (norm_nonneg _))
    have hstep : ∀ z' : Phase, ‖pr_farK α f D.Φ χ R t z z'‖ₑ *
        ENNReal.ofReal (flatWeight f 0 z') ≤
        ENNReal.ofReal (‖velocityScore f t y‖ * MR) *
          ENNReal.ofReal (flatWeight f 0 z') := by
      intro z'
      refine mul_le_mul_of_nonneg_right ?_ bot_le
      rw [Real.eNorm_eq_ofReal_abs]
      exact ENNReal.ofReal_le_ofReal (by
        simpa [Real.norm_eq_abs] using hforce z')
    have hw0 : ∫⁻ z' : Phase, ENNReal.ofReal (flatWeight f 0 z') ∂(vlasovMeasure f 0)
        ≤ ENNReal.ofReal Cw := hCwb 0 hh
    let Q0 : ENNReal := ∫⁻ z' : Phase, ‖pr_farK α f D.Φ χ R t z z'‖ₑ *
      ENNReal.ofReal (flatWeight f 0 z') ∂(vlasovMeasure f 0)
    let Q1 : ENNReal := ∫⁻ z' : Phase, ENNReal.ofReal (‖velocityScore f t y‖ * MR) *
      ENNReal.ofReal (flatWeight f 0 z') ∂(vlasovMeasure f 0)
    let Q2 : ENNReal := ENNReal.ofReal (‖velocityScore f t y‖ * MR) *
      ∫⁻ z' : Phase, ENNReal.ofReal (flatWeight f 0 z') ∂(vlasovMeasure f 0)
    let Q3 : ENNReal := ENNReal.ofReal (‖velocityScore f t y‖ * MR) * ENNReal.ofReal Cw
    let Q4 : ENNReal := ENNReal.ofReal (‖velocityScore f t y‖ * MR * Cw)
    let Q5 : ENNReal := ENNReal.ofReal (Cψ * flatWeight f 0 z * MR * Cw)
    let Q6 : ENNReal := (Cr : ENNReal) * ENNReal.ofReal (flatWeight f 0 z)
    have hA : Q0 ≤ Q1 := by
      dsimp [Q0, Q1]
      exact lintegral_mono hstep
    have hB : Q1 = Q2 := by
      dsimp [Q1, Q2]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have hC : Q2 ≤ Q3 := by
      dsimp [Q2, Q3]
      exact mul_le_mul_of_nonneg_left hw0 bot_le
    have hD : Q3 = Q4 := by
      dsimp [Q3, Q4]
      rw [← ENNReal.ofReal_mul (mul_nonneg (norm_nonneg _) hMR0)]
    have hE : Q4 ≤ Q5 := by
      dsimp [Q4, Q5]
      refine ENNReal.ofReal_le_ofReal ?_
      have hscore_le : ‖velocityScore f t y‖ ≤ Cψ * flatWeight f 0 z := by
        have hb := hCψb t ht y
        have hdens : f t y = f 0 z := D.density_forward t ht z
        rw [hdens] at hb
        by_cases hz : f 0 z = 0
        · have h0 : ‖velocityScore f t y‖ = 0 := by
            apply le_antisymm _ (norm_nonneg _)
            have hb0 : ‖velocityScore f t y‖ ≤ Cψ * (0 : ℝ) ^ (-(1 / 4 : ℝ)) := by
              simpa [hz] using hb
            simpa [Real.zero_rpow (by norm_num : (-(1 / 4 : ℝ)) ≠ 0)] using hb0
          rw [h0]
          exact mul_nonneg hCψ0 (le_of_lt (flatWeight_pos f 0 z (h.nonnegative 0 hh z)))
        · have hw : flatWeight f 0 z = (f 0 z) ^ (-(1 / 4 : ℝ)) := by
            simp [flatWeight, hz]
          rw [hw]
          exact hb
      have hle1 : ‖velocityScore f t y‖ * MR ≤ Cψ * flatWeight f 0 z * MR :=
        mul_le_mul_of_nonneg_right hscore_le hMR0
      have hle2 : ‖velocityScore f t y‖ * MR * Cw ≤ Cψ * flatWeight f 0 z * MR * Cw :=
        mul_le_mul_of_nonneg_right hle1 hCw0
      exact hle2
    have hF : Q5 = Q6 := by
      dsimp [Q5, Q6]
      rw [hCr_eq, ← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg hCψ0 hMR0) hCw0)]
      congr 1
      ring
    change Q0 ≤ Q6
    refine hA.trans ?_
    rw [hB]
    refine hC.trans ?_
    rw [hD]
    refine hE.trans ?_
    rw [hF]
  · intro z'
    let y' : Phase := D.Φ t 0 z'
    have hmeas_g : Measurable (fun z : Phase =>
        ‖pr_farK α f D.Φ χ R t z z'‖ₑ *
          ENNReal.ofReal (flatWeight f 0 z)) := by
      have hL := flat_pr_farK_measurable h hα D hχ hR ht
      have hmap : Measurable (fun z : Phase => (z, z')) :=
        measurable_id.prodMk measurable_const
      have hk : Measurable (fun z : Phase => ‖pr_farK α f D.Φ χ R t z z'‖ₑ) :=
        (hL.comp hmap).eNorm
      have hw : Measurable (fun z : Phase => flatWeight f 0 z) :=
        flatWeight_measurable 0 (h.schwartz.contDiff 0 hh).continuous
      exact hk.mul (ENNReal.measurable_ofReal.comp hw)
    have hrew : ∫⁻ z : Phase, ‖pr_farK α f D.Φ χ R t z z'‖ₑ *
        ENNReal.ofReal (flatWeight f 0 z) ∂(vlasovMeasure f 0) =
        ∫⁻ w : Phase, ‖pr_farK α f D.Φ χ R t (D.Φ 0 t w) z'‖ₑ *
          ENNReal.ofReal (flatWeight f t w) ∂(vlasovMeasure f t) := by
      have hmpb := D.frame.pushes_measure_backward t ht
      rw [← hmpb.lintegral_comp hmeas_g]
      refine lintegral_congr fun w => ?_
      rw [hwt w]
    rw [hrew]
    have hpt : ∀ w : Phase,
        ‖pr_farK α f D.Φ χ R t (D.Φ 0 t w) z'‖ₑ *
          ENNReal.ofReal (flatWeight f t w) ≤
        ENNReal.ofReal MR * (ENNReal.ofReal ‖velocityScore f t w‖ *
          ENNReal.ofReal (flatWeight f t w)) := by
      intro w
      have hinner : pr_farK α f D.Φ χ R t (D.Φ 0 t w) z' =
          ⟪velocityScore f t w,
            regularisedKernel α χ R (w.1 - y'.1) - rieszField α f t w.1⟫_ℝ := by
        simp [pr_farK, y', hcomp w]
      have hforce : ‖pr_farK α f D.Φ χ R t (D.Φ 0 t w) z'‖ ≤
          ‖velocityScore f t w‖ * MR := by
        rw [hinner]
        refine (abs_real_inner_le_norm _ _).trans ?_
        have h1 : ‖regularisedKernel α χ R (w.1 - y'.1) -
            rieszField α f t w.1‖ ≤ MR := by
          calc ‖regularisedKernel α χ R (w.1 - y'.1) - rieszField α f t w.1‖
              ≤ ‖regularisedKernel α χ R (w.1 - y'.1)‖ +
                  ‖rieszField α f t w.1‖ := norm_sub_le _ _
            _ ≤ R ^ (-α) + CE :=
                add_le_add (pr_regKernel_bound hα hχ hR _) (hCEb t ht w.1)
        exact mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
      calc ‖pr_farK α f D.Φ χ R t (D.Φ 0 t w) z'‖ₑ *
            ENNReal.ofReal (flatWeight f t w)
          ≤ ENNReal.ofReal (‖velocityScore f t w‖ * MR) *
              ENNReal.ofReal (flatWeight f t w) := by
            refine mul_le_mul_of_nonneg_right ?_ bot_le
            rw [Real.eNorm_eq_ofReal_abs]
            exact ENNReal.ofReal_le_ofReal (by
              simpa [Real.norm_eq_abs] using hforce)
        _ = ENNReal.ofReal MR * (ENNReal.ofReal ‖velocityScore f t w‖ *
              ENNReal.ofReal (flatWeight f t w)) := by
            rw [ENNReal.ofReal_mul (norm_nonneg _)]
            ring
    have hsw := hCswb t ht
    have hc0w : c0 ≤ flatWeight f t y' := hc0b t ht y'
    have hwy : flatWeight f t y' = flatWeight f 0 z' := by
      unfold flatWeight
      rw [D.density_forward t ht z']
    calc ∫⁻ w : Phase, ‖pr_farK α f D.Φ χ R t (D.Φ 0 t w) z'‖ₑ *
          ENNReal.ofReal (flatWeight f t w) ∂(vlasovMeasure f t)
        ≤ ∫⁻ w : Phase, ENNReal.ofReal MR *
            (ENNReal.ofReal ‖velocityScore f t w‖ *
              ENNReal.ofReal (flatWeight f t w)) ∂(vlasovMeasure f t) :=
          lintegral_mono hpt
      _ = ENNReal.ofReal MR *
            ∫⁻ w : Phase, ENNReal.ofReal ‖velocityScore f t w‖ *
              ENNReal.ofReal (flatWeight f t w) ∂(vlasovMeasure f t) := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      _ ≤ ENNReal.ofReal MR * ENNReal.ofReal Csw :=
          mul_le_mul_of_nonneg_left hsw bot_le
      _ = ENNReal.ofReal (MR * Csw) := by rw [← ENNReal.ofReal_mul hMR0]
      _ ≤ (Cc : ENNReal) * ENNReal.ofReal (flatWeight f 0 z') := by
          have hle : MR * Csw ≤ CcReal * flatWeight f t y' := by
            have hmul : CcReal * c0 = MR * Csw := by
              dsimp [CcReal]
              field_simp [ne_of_gt hc0pos]
            calc MR * Csw = CcReal * c0 := hmul.symm
              _ ≤ CcReal * flatWeight f t y' :=
                  mul_le_mul_of_nonneg_left hc0w hCc0
          have hleE : ENNReal.ofReal (MR * Csw) ≤
              ENNReal.ofReal CcReal * ENNReal.ofReal (flatWeight f t y') := by
            rw [← ENNReal.ofReal_mul hCc0]
            exact ENNReal.ofReal_le_ofReal hle
          rw [hCc_eq]
          simpa [hwy] using hleE

end RieszChaos.FlatM4
