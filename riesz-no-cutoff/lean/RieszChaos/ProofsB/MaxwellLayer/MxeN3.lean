module

public import RieszChaos.ProofsB.MaxwellLayer.MxwDefs
public import RieszChaos.ProofsB.MaxwellLayer.MxeB
public import RieszChaos.ProofsB.MaxwellLayer.MxeC
public import RieszChaos.ProofsB.MaxwellLayer.MxeH
public import RieszChaos.ProofsB.MaxwellLayer.MxeI
public import RieszChaos.ProofsB.MaxwellLayer.MxeM1
public import RieszChaos.ProofsB.MaxwellLayer.MxeM2
public import RieszChaos.ProofsB.MaxwellLayer.MxeN1
public import RieszChaos.ProofsB.MaxwellLayer.MxeN2
public import RieszChaos.ProofsB.MaxwellLayer.MxkA

/-! # Step 6, second part: the velocity moment bound and the statement `mxe_moments`

The double integral of the squared velocity kernel is bounded by `C / r`, uniformly in the
other parameters; `mxk_second` then bounds the second moment of the pair average. -/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology InnerProductSpace ENNReal

namespace RieszChaos.ProofsB.Mxw

lemma mxe_n3_K_meas (r : ℝ) (x : Pos) :
    Measurable (fun z : Phase => ENNReal.ofReal (mxeKr r (x - z.1))) :=
  ENNReal.measurable_ofReal.comp ((mxeKr_measurable r).comp (measurable_const.sub measurable_fst))

lemma mxe_n3_w2_meas : Measurable (fun v : Pos => ENNReal.ofReal (‖v‖ ^ 2)) :=
  ENNReal.measurable_ofReal.comp (measurable_norm.pow_const 2)

/-- The constant `∫ W4` of the density majorant. -/
noncomputable def mxeC1 : ENNReal := ∫⁻ v : Pos, ENNReal.ofReal (mxeW4 v)

/-- The constant `∫ W4 |v|²` of the density majorant. -/
noncomputable def mxeC2 : ENNReal := ∫⁻ v : Pos, ENNReal.ofReal (mxeW4 v) * ENNReal.ofReal (‖v‖ ^ 2)

lemma mxeC1_lt_top : mxeC1 < ⊤ := mxeW4_lintegral_lt_top

lemma mxeC2_lt_top : mxeC2 < ⊤ := mxe_n2_Y2_lt_top

/-- Pointwise inner bound of the squared velocity kernel, uniform in `τ` and `r`. -/
lemma mxe_n3_inner {T : ℝ} {f : ℝ → Phase → ℝ} (h : PolyProfile T f) {χ : ℝ → ℝ}
    (hχ : SmoothCutoff χ) :
    ∃ C0 : ENNReal, C0 < ⊤ ∧ ∀ s ∈ profileTimeInterval T, ∀ τ r : ℝ, 0 < τ → 0 < r → r ≤ τ →
      ∀ z : Phase, ∫⁻ z', ENNReal.ofReal (ker velocity (gradient (Y χ τ r)) z z' ^ 2)
          ∂(vlasovMeasure f s) ≤
        C0 * ENNReal.ofReal r⁻¹ * (mxeC1 * ENNReal.ofReal (‖z.2‖ ^ 2) + mxeC2) := by
  obtain ⟨A, hA, hb1, hb2⟩ := mxe_n2_bounds h
  obtain ⟨Cg, hCg, hgrad⟩ := mxe_n1_grad_sq_le hχ
  have hI : 0 ≤ mxeI := mxeI_nonneg
  refine ⟨ENNReal.ofReal (2 * Cg) * ENNReal.ofReal A * ENNReal.ofReal mxeI, ?_, ?_⟩
  · exact ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)
      ENNReal.ofReal_lt_top
  intro s hs τ r hτ hr hrτ z
  have hK := hgrad τ r hτ hr hrτ
  have ha : 0 ≤ ‖z.2‖ ^ 2 := by positivity
  have h2 : 0 ≤ 2 * Cg := by positivity
  have hpt : ∀ z' : Phase, ENNReal.ofReal (ker velocity (gradient (Y χ τ r)) z z' ^ 2) ≤
      ENNReal.ofReal (2 * Cg) *
        (ENNReal.ofReal (‖z.2‖ ^ 2) * ENNReal.ofReal (mxeKr r (position z - z'.1)) +
          ENNReal.ofReal (mxeKr r (position z - z'.1)) * ENNReal.ofReal (‖z'.2‖ ^ 2)) := by
    intro z'
    have hk := mxe_n2_kernel_sq_le (χ := χ) (τ := τ) (r := r) (z := z) (z' := z') hCg hK
    rw [show position z' = z'.1 from rfl] at hk
    have hK0 : 0 ≤ mxeKr r (position z - z'.1) := mxeKr_nonneg _ _
    calc ENNReal.ofReal (ker velocity (gradient (Y χ τ r)) z z' ^ 2)
        ≤ ENNReal.ofReal (2 * Cg * (‖z.2‖ ^ 2 * mxeKr r (position z - z'.1) +
            ‖z'.2‖ ^ 2 * mxeKr r (position z - z'.1))) := by
          apply ENNReal.ofReal_le_ofReal
          refine hk.trans (le_of_eq ?_)
          ring
      _ = ENNReal.ofReal (2 * Cg) *
            (ENNReal.ofReal (‖z.2‖ ^ 2) * ENNReal.ofReal (mxeKr r (position z - z'.1)) +
              ENNReal.ofReal (mxeKr r (position z - z'.1)) * ENNReal.ofReal (‖z'.2‖ ^ 2)) := by
          rw [ENNReal.ofReal_mul h2, ENNReal.ofReal_add (mul_nonneg ha hK0)
            (mul_nonneg (sq_nonneg _) hK0), ENNReal.ofReal_mul ha,
            ENNReal.ofReal_mul (sq_nonneg ‖z'.2‖), mul_comm (ENNReal.ofReal (mxeKr _ _))]
  have hI' : ENNReal.ofReal (mxeI / r) = ENNReal.ofReal mxeI * ENNReal.ofReal r⁻¹ := by
    rw [div_eq_mul_inv, ENNReal.ofReal_mul hI]
  have hb1' := hb1 s hs r hr (position z) (fun _ => (1 : ENNReal)) measurable_const
  have hb1w := hb1 s hs r hr (position z) (fun v => ENNReal.ofReal (‖v‖ ^ 2)) mxe_n3_w2_meas
  simp only [mul_one, hI'] at hb1' hb1w
  have hb2' : ∫⁻ z' : Phase, ENNReal.ofReal (mxeKr r (position z - z'.1)) ∂(vlasovMeasure f s) ≤
      ENNReal.ofReal A * mxeC1 * (ENNReal.ofReal mxeI * ENNReal.ofReal r⁻¹) := hb1'
  have hb2w : ∫⁻ z' : Phase, ENNReal.ofReal (mxeKr r (position z - z'.1)) *
      ENNReal.ofReal (‖z'.2‖ ^ 2) ∂(vlasovMeasure f s) ≤
      ENNReal.ofReal A * mxeC2 * (ENNReal.ofReal mxeI * ENNReal.ofReal r⁻¹) := hb1w
  have hmeasK : Measurable (fun z' : Phase => ENNReal.ofReal (mxeKr r (position z - z'.1))) :=
    mxe_n3_K_meas r (position z)
  calc ∫⁻ z', ENNReal.ofReal (ker velocity (gradient (Y χ τ r)) z z' ^ 2) ∂(vlasovMeasure f s)
      ≤ ∫⁻ z', ENNReal.ofReal (2 * Cg) *
          (ENNReal.ofReal (‖z.2‖ ^ 2) * ENNReal.ofReal (mxeKr r (position z - z'.1)) +
            ENNReal.ofReal (mxeKr r (position z - z'.1)) * ENNReal.ofReal (‖z'.2‖ ^ 2))
          ∂(vlasovMeasure f s) := lintegral_mono hpt
    _ = ENNReal.ofReal (2 * Cg) *
          (ENNReal.ofReal (‖z.2‖ ^ 2) * ∫⁻ z', ENNReal.ofReal (mxeKr r (position z - z'.1))
            ∂(vlasovMeasure f s) +
          ∫⁻ z', ENNReal.ofReal (mxeKr r (position z - z'.1)) * ENNReal.ofReal (‖z'.2‖ ^ 2)
            ∂(vlasovMeasure f s)) := by
          have hm1 : Measurable (fun z' : Phase =>
              ENNReal.ofReal (‖z.2‖ ^ 2) * ENNReal.ofReal (mxeKr r (position z - z'.1))) :=
            measurable_const.mul hmeasK
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left hm1,
            lintegral_const_mul _ hmeasK]
    _ ≤ ENNReal.ofReal (2 * Cg) *
          (ENNReal.ofReal (‖z.2‖ ^ 2) * (ENNReal.ofReal A * mxeC1 * (ENNReal.ofReal mxeI * ENNReal.ofReal r⁻¹)) +
            ENNReal.ofReal A * mxeC2 * (ENNReal.ofReal mxeI * ENNReal.ofReal r⁻¹)) := by
          gcongr
    _ = ENNReal.ofReal (2 * Cg) * ENNReal.ofReal A * ENNReal.ofReal mxeI * ENNReal.ofReal r⁻¹ *
          (mxeC1 * ENNReal.ofReal (‖z.2‖ ^ 2) + mxeC2) := by ring

/-- The double integral of the squared velocity kernel is at most `C / r`, uniformly in `τ`. -/
lemma mxe_n3_pair {T : ℝ} {f : ℝ → Phase → ℝ} (h : PolyProfile T f) {χ : ℝ → ℝ}
    (hχ : SmoothCutoff χ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ profileTimeInterval T, ∀ τ r : ℝ, 0 < τ → 0 < r → r ≤ τ →
      ∫⁻ p : Phase × Phase, ENNReal.ofReal (ker velocity (gradient (Y χ τ r)) p.1 p.2 ^ 2)
          ∂((vlasovMeasure f s).prod (vlasovMeasure f s)) ≤ ENNReal.ofReal (C * r⁻¹) := by
  obtain ⟨C0, hC0, hin⟩ := mxe_n3_inner h hχ
  obtain ⟨A, hA, -, hb2⟩ := mxe_n2_bounds h
  have hQ : C0 * (mxeC1 * (ENNReal.ofReal A * mxeC2 * mxeC1) + mxeC2) < ⊤ :=
    ENNReal.mul_lt_top hC0
      (ENNReal.add_lt_top.2 ⟨ENNReal.mul_lt_top mxeC1_lt_top
        (ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top mxeC2_lt_top) mxeC1_lt_top),
        mxeC2_lt_top⟩)
  refine ⟨(C0 * (mxeC1 * (ENNReal.ofReal A * mxeC2 * mxeC1) + mxeC2)).toReal,
    ENNReal.toReal_nonneg, ?_⟩
  intro s hs τ r hτ hr hrτ
  haveI : IsProbabilityMeasure (vlasovMeasure f s) := by
    obtain ⟨Φ, hΦ⟩ := mxe_frame h
    exact mxe_prob h hΦ ⟨hs.1, by linarith [hs.2]⟩
  have hcont := mxe_ker_continuous hχ hτ hr hrτ
  have hmeas : Measurable (fun p : Phase × Phase => ENNReal.ofReal (ker velocity (gradient (Y χ τ r)) p.1 p.2 ^ 2)) :=
    ENNReal.measurable_ofReal.comp (hcont.measurable.pow_const 2)
  have hw2 : Measurable (fun v : Pos => ENNReal.ofReal (‖v‖ ^ 2)) := mxe_n3_w2_meas
  have hmz : Measurable (fun z : Phase => ENNReal.ofReal (‖z.2‖ ^ 2)) := hw2.comp measurable_snd
  have hE : ∫⁻ z : Phase, ENNReal.ofReal (‖z.2‖ ^ 2) ∂(vlasovMeasure f s) ≤
      ENNReal.ofReal A * mxeC2 * mxeC1 := by
    have := hb2 s hs (fun v => ENNReal.ofReal (‖v‖ ^ 2)) mxe_n3_w2_meas
    exact this
  calc ∫⁻ p : Phase × Phase, ENNReal.ofReal (ker velocity (gradient (Y χ τ r)) p.1 p.2 ^ 2)
          ∂((vlasovMeasure f s).prod (vlasovMeasure f s))
      = ∫⁻ z : Phase, ∫⁻ z', ENNReal.ofReal (ker velocity (gradient (Y χ τ r)) z z' ^ 2)
          ∂(vlasovMeasure f s) ∂(vlasovMeasure f s) := lintegral_prod _ hmeas.aemeasurable
    _ ≤ ∫⁻ z : Phase, C0 * ENNReal.ofReal r⁻¹ *
          (mxeC1 * ENNReal.ofReal (‖z.2‖ ^ 2) + mxeC2) ∂(vlasovMeasure f s) :=
        lintegral_mono fun z => hin s hs τ r hτ hr hrτ z
    _ = C0 * ENNReal.ofReal r⁻¹ *
          (mxeC1 * (∫⁻ z : Phase, ENNReal.ofReal (‖z.2‖ ^ 2) ∂(vlasovMeasure f s)) + mxeC2) := by
        rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top hC0.ne_top ENNReal.ofReal_ne_top),
          lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one,
          lintegral_const_mul _ hmz]
    _ ≤ C0 * ENNReal.ofReal r⁻¹ *
          (mxeC1 * (ENNReal.ofReal A * mxeC2 * mxeC1) + mxeC2) := by
        gcongr
    _ = ENNReal.ofReal r⁻¹ * (C0 * (mxeC1 * (ENNReal.ofReal A * mxeC2 * mxeC1) + mxeC2)) := by ring
    _ = ENNReal.ofReal (r⁻¹ * (C0 * (mxeC1 * (ENNReal.ofReal A * mxeC2 * mxeC1) + mxeC2)).toReal) := by
        rw [ENNReal.ofReal_mul (inv_nonneg.2 hr.le), ENNReal.ofReal_toReal hQ.ne, mul_comm]
    _ = ENNReal.ofReal ((C0 * (mxeC1 * (ENNReal.ofReal A * mxeC2 * mxeC1) + mxeC2)).toReal * r⁻¹) := by
        rw [mul_comm]

/-- Second part of `StepMoments`: the second moment of the velocity correction is at most `C / r`. -/
lemma mxe_part2 {T : ℝ} {f : ℝ → Phase → ℝ} (h : PolyProfile T f) {χ : ℝ → ℝ}
    (hχ : SmoothCutoff χ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 1 ≤ N → ∀ s ∈ Icc (0 : ℝ) T, ∀ τ r : ℝ, 0 < r → r ≤ τ →
      τ ≤ T + 1 →
      Integrable (fun Z => B (N := N) f s velocity (gradient (Y χ τ r)) Z ^ 2) (productLaw f s N) ∧
      ∫ Z, B (N := N) f s velocity (gradient (Y χ τ r)) Z ^ 2 ∂productLaw f s N ≤ C * r⁻¹ := by
  obtain ⟨C, hC, hpair⟩ := mxe_n3_pair h hχ
  obtain ⟨C0, hC0, hin⟩ := mxe_n3_inner h hχ
  refine ⟨C, hC, ?_⟩
  intro N hN s hs τ r hr hrτ _hτT
  have hτ : 0 < τ := lt_of_lt_of_le hr hrτ
  have hsT : s ∈ profileTimeInterval T := ⟨hs.1, by linarith [hs.2, h.hT]⟩
  haveI : IsProbabilityMeasure (vlasovMeasure f s) := by
    obtain ⟨Φ, hΦ⟩ := mxe_frame h
    exact mxe_prob h hΦ hsT
  have hpl : productLaw f s N = Measure.pi fun _ : Fin N => vlasovMeasure f s := rfl
  rw [hpl]
  have hcont := mxe_ker_continuous hχ hτ hr hrτ
  have hPm : Measurable (Function.uncurry (ker velocity (gradient (Y χ τ r)))) := hcont.measurable
  have hPs : IsPointwiseSymmetricKernel (ker velocity (gradient (Y χ τ r))) :=
    fun x y => mxe_ker_symm hχ hτ hr hrτ x y
  have hfin := hpair s hsT τ r hτ hr hrτ
  have hP2fin : ∫⁻ p : Phase × Phase, ENNReal.ofReal (ker velocity (gradient (Y χ τ r)) p.1 p.2 ^ 2)
      ∂((vlasovMeasure f s).prod (vlasovMeasure f s)) < ⊤ :=
    lt_of_le_of_lt hfin ENNReal.ofReal_lt_top
  have hP2 : Integrable (fun p : Phase × Phase => ker velocity (gradient (Y χ τ r)) p.1 p.2 ^ 2)
      ((vlasovMeasure f s).prod (vlasovMeasure f s)) :=
    ⟨(hcont.measurable.pow_const 2).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun p => sq_nonneg _)).2 hP2fin⟩
  have hsec2 : ∀ z : Phase, Integrable (fun w => ker velocity (gradient (Y χ τ r)) z w ^ 2)
      (vlasovMeasure f s) := by
    intro z
    have hm : Measurable (fun w : Phase => ker velocity (gradient (Y χ τ r)) z w ^ 2) :=
      (hcont.measurable.comp (measurable_const.prodMk measurable_id)).pow_const 2
    have hfz : ∫⁻ w : Phase, ENNReal.ofReal (ker velocity (gradient (Y χ τ r)) z w ^ 2)
        ∂(vlasovMeasure f s) < ⊤ :=
      lt_of_le_of_lt (hin s hsT τ r hτ hr hrτ z)
        (ENNReal.mul_lt_top (ENNReal.mul_lt_top hC0 ENNReal.ofReal_lt_top)
          (ENNReal.add_lt_top.2 ⟨ENNReal.mul_lt_top mxeC1_lt_top ENNReal.ofReal_lt_top,
            mxeC2_lt_top⟩))
    exact ⟨hm.aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun w => sq_nonneg _)).2 hfz⟩
  have hB := mxk_second_integrable (μ := vlasovMeasure f s) hN hPm hsec2 hPs hP2
  refine ⟨hB, ?_⟩
  calc ∫ Z, B (N := N) f s velocity (gradient (Y χ τ r)) Z ^ 2
        ∂(Measure.pi fun _ : Fin N => vlasovMeasure f s)
      ≤ ∫ p : Phase × Phase, ker velocity (gradient (Y χ τ r)) p.1 p.2 ^ 2
          ∂((vlasovMeasure f s).prod (vlasovMeasure f s)) :=
        mxk_second (μ := vlasovMeasure f s) hN hPm hPs hsec2 hP2
    _ = (∫⁻ p : Phase × Phase, ENNReal.ofReal (ker velocity (gradient (Y χ τ r)) p.1 p.2 ^ 2)
          ∂((vlasovMeasure f s).prod (vlasovMeasure f s))).toReal :=
        integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun p => sq_nonneg _)
          hP2.aestronglyMeasurable
    _ ≤ C * r⁻¹ := ENNReal.toReal_le_of_le_ofReal (mul_nonneg hC (inv_nonneg.2 hr.le)) hfin

/-- The moment bounds of the Maxwellian step: the `2p`-th moments of the pair average of `W` are
of order `τ^p`, and the second moment of the velocity correction is of order `1/r`. -/
theorem mxe_moments : StepMoments := by
  unfold StepMoments
  intro T f h χ hχ
  exact ⟨fun p hp => mxe_m2_moment h hχ p hp, mxe_part2 h hχ⟩

end RieszChaos.ProofsB.Mxw
