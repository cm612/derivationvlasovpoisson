module

public import RieszChaos.ProofsB.E4DiscSup.E4DiscSupPhysical
public import RieszChaos.ProofsB.E4Inc.E4IncPhysFinalCore

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
set_option linter.unnecessarySimpa false
set_option linter.style.haveILetI false

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology ENNReal NNReal InnerProduct InnerProductSpace

namespace RieszChaos.ProofsB

open RieszChaos RieszChaos.Proofs RieszChaos.ProofsB
open RieszChaos.ProofsB.E3 RieszChaos.ProofsB.E4Inc

set_option maxHeartbeats 790000 in
/-- Linearity of the pair average under kernel difference. -/
lemma pairKernelAverage_sub_kernel {N : ℕ} (P Q : Phase → Phase → ℝ) (Z : Config N) :
    pairKernelAverage P Z - pairKernelAverage Q Z =
      pairKernelAverage (fun z z' => P z z' - Q z z') Z := by
  unfold pairKernelAverage
  rw [← mul_sub]
  congr 1
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  split_ifs <;> ring

set_option maxHeartbeats 790000 in
/-- Elementary min inequality used to absorb a square-root logarithm. -/
lemma min_mul_le_mul_min {a b k : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hk : 1 ≤ k) :
    min (k * a) b ≤ k * min a b := by
  rcases le_total a b with hab | hba
  · rw [min_eq_left hab]
    exact (min_le_left (k * a) b).trans_eq (by ring)
  · rw [min_eq_right hba]
    calc min (k * a) b ≤ b := min_le_right _ _
      _ ≤ k * b := le_mul_of_one_le_left hb hk

set_option maxHeartbeats 790000 in
lemma min_sqrt_mul_le {Δ L d : ℝ} (hΔ : 0 ≤ Δ) (hL : 0 ≤ L) (hd : 0 < d)
    (hL1 : 1 ≤ Real.sqrt L) :
    min (Real.sqrt (Δ * L)) (Δ / Real.sqrt d) ≤
      Real.sqrt L * min (Real.sqrt Δ) (Δ / Real.sqrt d) := by
  have hsqrt : Real.sqrt (Δ * L) = Real.sqrt L * Real.sqrt Δ := by
    rw [Real.sqrt_mul hΔ, mul_comm]
  rw [hsqrt]
  exact min_mul_le_mul_min (Real.sqrt_nonneg Δ)
    (div_nonneg hΔ (Real.sqrt_nonneg d)) hL1

set_option maxHeartbeats 790000 in
/-- The physical discarded-quadratic increment is the pullback of the
fixed-frame increment. -/
lemma discardedQuadraticKernel_diff_eq_frame_pullback
    {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (D : ExactCoulombSetup σ T0 χ f) {T : ℝ} (hT : T ≤ T0)
    {N : ℕ} (hN : 1 ≤ N) {s t t' : ℝ}
    (hs : s ∈ Set.Icc (0 : ℝ) T) (ht : t ∈ Set.Icc (0 : ℝ) T)
    (ht' : t' ∈ Set.Icc (0 : ℝ) T) (z z' : Phase) :
    exactCoulombBackwardDiscardedQuadraticKernel D N s t' z z' -
        exactCoulombBackwardDiscardedQuadraticKernel D N s t z z' =
      discardedQuadraticKernelFrame D N s t' (D.Φ 0 s z) (D.Φ 0 s z') -
        discardedQuadraticKernelFrame D N s t (D.Φ 0 s z) (D.Φ 0 s z') := by
  rw [exactCoulombBackwardDiscardedQuadraticKernel_eq_pullback D hT hN hs ht' z z',
    exactCoulombBackwardDiscardedQuadraticKernel_eq_pullback D hT hN hs ht z z']

set_option maxHeartbeats 790000 in
/-- Uniform increment bound for the discarded quadratic pair average. -/
theorem discardedQuadratic_increment_bound
    {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (D : ExactCoulombSetup σ T0 χ f) {T : ℝ} (hTpos : 0 < T) (hT : T ≤ T0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,
      ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ t ∈ Set.Icc s T, ∀ t' ∈ Set.Icc t T,
        (∫⁻ Z : Config N,
            ENNReal.ofReal
              ((exactCoulombDiscQuadraticTerm D N s t' Z -
                exactCoulombDiscQuadraticTerm D N s t Z) ^ 2)
            ∂(productLaw f s N)) ≤
          ENNReal.ofReal
            ((C * exactTruncationScale N *
                Real.sqrt (1 + Real.log (1 / softCutoffScale σ N)) *
                min (Real.sqrt (t' - t))
                  ((t' - t) / Real.sqrt (softCutoffScale σ N))) ^ 2) := by
  have hσ0 : 0 < σ := D.base.hσ0
  have hT00 : 0 < T0 := D.base.hT0
  have hf : SoftProfileCoulomb T0 f := D.base.limiting
  have hχ : SmoothCutoff χ := D.base.cutoff
  obtain ⟨Cr, hCr0, hrowN⟩ := eq_softgrad_row_Pkernel D hTpos hT
  obtain ⟨Bψ, hBψ0, hψb⟩ := hf.score_boundedLipschitz.bounded
  obtain ⟨Cρ, hCρ0, hρb⟩ := soft_exists_spatialDensity_bound hf
  let Ctail : ℝ := ∫ u in Metric.ball (0 : Pos) 2, ‖rieszKernel 2 u‖
  have hCtail0 : 0 ≤ Ctail :=
    setIntegral_nonneg Metric.isOpen_ball.measurableSet (fun _ _ => norm_nonneg _)
  let CdiscCoeff : ℝ := 2 * (Bψ * (Cρ * Ctail))
  have hCdiscCoeff0 : 0 ≤ CdiscCoeff := by
    dsimp [CdiscCoeff]
    exact mul_nonneg (by norm_num) (mul_nonneg hBψ0 (mul_nonneg hCρ0 hCtail0))
  let C : ℝ := 2 * Cr * CdiscCoeff
  have hC0 : 0 ≤ C := by
    dsimp [C]
    exact mul_nonneg (mul_nonneg (by norm_num) hCr0) hCdiscCoeff0
  refine ⟨C, hC0, ?_⟩
  filter_upwards [hrowN, Filter.eventually_ge_atTop 2] with N hrowN' hN2
  intro s hs t ht t' ht'
  have hN1 : 1 ≤ N := by omega
  have hNpos : 0 < N := by omega
  have hsT0 : s ∈ softTimeInterval T0 := ⟨hs.1, hs.2.trans hT⟩
  have htT0 : t ∈ softTimeInterval T0 := ⟨le_trans hs.1 ht.1, ht.2.trans hT⟩
  have ht'T0 : t' ∈ softTimeInterval T0 :=
    ⟨le_trans (le_trans hs.1 ht.1) ht'.1, ht'.2.trans hT⟩
  have hdpos : 0 < softCutoffScale σ N := softCutoffScale_pos hNpos
  have hlog0 : 0 ≤ Real.log (1 / softCutoffScale σ N) :=
    log_one_div_softCutoffScale_nonneg hσ0 hN1
  have hLnonneg : 0 ≤ 1 + Real.log (1 / softCutoffScale σ N) := by linarith
  have hL1 : 1 ≤ 1 + Real.log (1 / softCutoffScale σ N) := by linarith
  have hΔ0 : 0 ≤ t' - t := sub_nonneg.mpr ht'.1
  have hρs : ∀ x : Pos, |spatialDensity f s x| ≤ Cρ := fun x => hρb s hsT0 x
  have hψs : ∀ z : Phase, ‖velocityScore f s z‖ ≤ Bψ := fun z => hψb s hsT0 z
  have hρint : ∫ x : Pos, spatialDensity f s x ∂(volume : Measure Pos) = 1 :=
    soft_spatialDensity_integral_eq_one hf hT00 D.frame hsT0
  let Llog : ℝ := 1 + Real.log (1 / softCutoffScale σ N)
  let Mrow : ℝ := Cr * min (Real.sqrt ((t' - t) * Llog))
    ((t' - t) / Real.sqrt (softCutoffScale σ N))
  have hMrow0 : 0 ≤ Mrow := by
    dsimp [Mrow]
    refine mul_nonneg hCr0 (le_min ?_ ?_)
    · exact Real.sqrt_nonneg _
    · exact div_nonneg hΔ0 (Real.sqrt_nonneg _)
  have hrow : rowSupL2 (vlasovMeasure f 0) (qKernelD D N s t t') ≤ Mrow := by
    have h := hrowN' s hs t ht t' ht'
    simpa [Mrow, Llog] using h
  let Ca : ℝ := CdiscCoeff * exactTruncationScale N
  have hCa0 : 0 ≤ Ca := by
    dsimp [Ca]
    exact mul_nonneg hCdiscCoeff0 (exactTruncationScale_nonneg N)
  have hCa_eq : 2 * (Bψ * (Cρ * tailBallR (exactTruncationScale N))) = Ca := by
    dsimp [Ca, CdiscCoeff]
    rw [tailBallR_eq _ (exactTruncationScale_pos hNpos)]
    ring
  have hQcol : ∀ z' : Phase,
      (∫⁻ w : Phase, ENNReal.ofReal |discardedDifferenceKernel D N s w z'|
        ∂(vlasovMeasure f 0)) ≤ ENNReal.ofReal Ca := by
    intro z'
    have h := discardedDifferenceKernel_col_le D hN1 hsT0 hCρ0 hρs hBψ0 hψs hρint z'
    rwa [hCa_eq] at h
  have hQrow : ∀ z : Phase,
      (∫⁻ w : Phase, ENNReal.ofReal |discardedDifferenceKernel D N s z w|
        ∂(vlasovMeasure f 0)) ≤ ENNReal.ofReal Ca := by
    intro z
    have h := discardedDifferenceKernel_row_le D hN1 hsT0 hCρ0 hρs hBψ0 hψs hρint z
    rwa [hCa_eq] at h
  have hframe_le := kernelHSSq_discardedQuadraticFrame_diff_le D hN1 hsT0 htT0 ht'T0
    hMrow0 hCa0 hrow hQcol hQrow
  -- physical kernel difference
  let Kt : Phase → Phase → ℝ := exactCoulombBackwardDiscardedQuadraticKernel D N s t
  let Kt' : Phase → Phase → ℝ := exactCoulombBackwardDiscardedQuadraticKernel D N s t'
  let ΔK : Phase → Phase → ℝ := fun z z' => Kt' z z' - Kt z z'
  haveI hprob_s : IsProbabilityMeasure (vlasovMeasure f s) :=
    soft_isProbabilityMeasure hf hT00 D.frame hsT0
  have hKt_mU : Measurable (Function.uncurry Kt) :=
    measurable_exactCoulombBackwardDiscardedQuadraticKernel D hN1 hsT0 htT0
  have hKtp_mU : Measurable (Function.uncurry Kt') :=
    measurable_exactCoulombBackwardDiscardedQuadraticKernel D hN1 hsT0 ht'T0
  have hKt_m : Measurable (fun p : Phase × Phase => Kt p.1 p.2) := by
    change Measurable (Function.uncurry Kt); exact hKt_mU
  have hKtp_m : Measurable (fun p : Phase × Phase => Kt' p.1 p.2) := by
    change Measurable (Function.uncurry Kt'); exact hKtp_mU
  have hΔK_m : Measurable (fun p : Phase × Phase => ΔK p.1 p.2) := by
    exact hKtp_m.sub hKt_m
  have hΔK_mU : Measurable (Function.uncurry ΔK) := by
    change Measurable (fun p : Phase × Phase => ΔK p.1 p.2); exact hΔK_m
  obtain ⟨C1, hC1, hC1b⟩ := discardedQuadraticKernelFrame_abs_le D hN1 hsT0 ht'T0
  obtain ⟨C2, hC2, hC2b⟩ := discardedQuadraticKernelFrame_abs_le D hN1 hsT0 htT0
  have htIcc : t ∈ Set.Icc (0 : ℝ) T := ⟨le_trans hs.1 ht.1, ht.2⟩
  have ht'Icc : t' ∈ Set.Icc (0 : ℝ) T :=
    ⟨le_trans (le_trans hs.1 ht.1) ht'.1, ht'.2⟩
  have hKtp_bdd : ∀ z z', |Kt' z z'| ≤ C1 := by
    intro z z'
    dsimp only [Kt']
    rw [exactCoulombBackwardDiscardedQuadraticKernel_eq_pullback D hT hN1 hs ht'Icc z z']
    exact hC1b _ _
  have hKt_bdd : ∀ z z', |Kt z z'| ≤ C2 := by
    intro z z'
    dsimp only [Kt]
    rw [exactCoulombBackwardDiscardedQuadraticKernel_eq_pullback D hT hN1 hs htIcc z z']
    exact hC2b _ _
  have hΔK_bdd : ∀ z z', |ΔK z z'| ≤ C1 + C2 := by
    intro z z'
    have h := abs_sub (Kt' z z') (Kt z z')
    linarith [h, hKtp_bdd z z', hKt_bdd z z']
  have hΔK_bdd' : ∃ C0 : ℝ, 0 ≤ C0 ∧ ∀ z z', |ΔK z z'| ≤ C0 :=
    ⟨C1 + C2, by linarith [hC1, hC2], hΔK_bdd⟩
  have hΔK_sym : IsPointwiseSymmetricKernel ΔK := by
    intro z z'
    have h1 := discardedQuadraticKernel_symmetric (N := N) D hsT0 ht'T0 z z'
    have h2 := discardedQuadraticKernel_symmetric (N := N) D hsT0 htT0 z z'
    dsimp only [ΔK, Kt, Kt']
    rw [h1, h2]
  have hKt_int1 : ∀ z : Phase, Integrable (fun z' => Kt z z') (vlasovMeasure f s) := by
    intro z
    have hmeasz : AEStronglyMeasurable (fun z' : Phase => Kt z z') (vlasovMeasure f s) :=
      (hKt_m.comp ((measurable_const : Measurable fun _ : Phase => z).prodMk
        measurable_id)).aestronglyMeasurable
    refine Integrable.of_bound hmeasz C2 (Filter.Eventually.of_forall fun z' => ?_)
    rw [Real.norm_eq_abs]; exact hKt_bdd z z'
  have hKtp_int1 : ∀ z : Phase, Integrable (fun z' => Kt' z z') (vlasovMeasure f s) := by
    intro z
    have hmeasz : AEStronglyMeasurable (fun z' : Phase => Kt' z z') (vlasovMeasure f s) :=
      (hKtp_m.comp ((measurable_const : Measurable fun _ : Phase => z).prodMk
        measurable_id)).aestronglyMeasurable
    refine Integrable.of_bound hmeasz C1 (Filter.Eventually.of_forall fun z' => ?_)
    rw [Real.norm_eq_abs]; exact hKtp_bdd z z'
  have hKt_int2 : ∀ z' : Phase, Integrable (fun z => Kt z z') (vlasovMeasure f s) := by
    intro z'
    have hmeasz : AEStronglyMeasurable (fun z : Phase => Kt z z') (vlasovMeasure f s) :=
      (hKt_m.comp (measurable_id.prodMk
        (measurable_const : Measurable fun _ : Phase => z'))).aestronglyMeasurable
    refine Integrable.of_bound hmeasz C2 (Filter.Eventually.of_forall fun z => ?_)
    rw [Real.norm_eq_abs]; exact hKt_bdd z z'
  have hKtp_int2 : ∀ z' : Phase, Integrable (fun z => Kt' z z') (vlasovMeasure f s) := by
    intro z'
    have hmeasz : AEStronglyMeasurable (fun z : Phase => Kt' z z') (vlasovMeasure f s) :=
      (hKtp_m.comp (measurable_id.prodMk
        (measurable_const : Measurable fun _ : Phase => z'))).aestronglyMeasurable
    refine Integrable.of_bound hmeasz C1 (Filter.Eventually.of_forall fun z => ?_)
    rw [Real.norm_eq_abs]; exact hKtp_bdd z z'
  have hΔK_cent : IsSeparatelyCentredKernel (vlasovMeasure f s) ΔK := by
    have hc1 := discardedQuadraticKernel_separatelyCentred (N := N) D hN1 hsT0 ht'T0
    have hc2 := discardedQuadraticKernel_separatelyCentred (N := N) D hN1 hsT0 htT0
    constructor
    · intro z
      dsimp only [ΔK, Kt, Kt']
      rw [integral_sub (hKtp_int1 z) (hKt_int1 z), hc1.1 z, hc2.1 z, sub_zero]
    · intro z'
      dsimp only [ΔK, Kt, Kt']
      rw [integral_sub (hKtp_int2 z') (hKt_int2 z'), hc1.2 z', hc2.2 z', sub_zero]
  have hpair_moment := pairKernelAverage_sq_integral_le_kernelHSSq (N := N) hN1
    (μ := vlasovMeasure f s) hΔK_mU hΔK_bdd' hΔK_sym hΔK_cent
  have hpair_le : (∫ Z : Config N, (pairKernelAverage ΔK Z) ^ 2
        ∂(productLaw f s N)) ≤ kernelHSSq (vlasovMeasure f s) ΔK := by
    rw [show productLaw f s N = Measure.pi (fun _ : Fin N => vlasovMeasure f s) from rfl]
    exact hpair_moment
  -- transfer the kernel-HS bound to the physical measure
  have hHm_point : Measurable (fun p : Phase × Phase =>
      discardedQuadraticKernelFrame D N s t' p.1 p.2 -
        discardedQuadraticKernelFrame D N s t p.1 p.2) := by
    have h1 : Measurable (fun p : Phase × Phase =>
        discardedQuadraticKernelFrame D N s t' p.1 p.2) := by
      change Measurable (Function.uncurry (discardedQuadraticKernelFrame D N s t'))
      exact measurable_discardedQuadraticKernelFrame D hN1 hsT0 ht'T0
    have h2 : Measurable (fun p : Phase × Phase =>
        discardedQuadraticKernelFrame D N s t p.1 p.2) := by
      change Measurable (Function.uncurry (discardedQuadraticKernelFrame D N s t))
      exact measurable_discardedQuadraticKernelFrame D hN1 hsT0 htT0
    exact h1.sub h2
  have hHm : Measurable (Function.uncurry (fun z z' =>
      discardedQuadraticKernelFrame D N s t' z z' -
        discardedQuadraticKernelFrame D N s t z z')) := by
    change Measurable (fun p : Phase × Phase =>
      discardedQuadraticKernelFrame D N s t' p.1 p.2 -
        discardedQuadraticKernelFrame D N s t p.1 p.2)
    exact hHm_point
  have hHb : ∀ z z',
      |discardedQuadraticKernelFrame D N s t' z z' -
        discardedQuadraticKernelFrame D N s t z z'| ≤ C1 + C2 := by
    intro z z'
    have h := abs_sub
      (discardedQuadraticKernelFrame D N s t' z z')
      (discardedQuadraticKernelFrame D N s t z z')
    linarith [h, hC1b z z', hC2b z z']
  have hHS_eq := kernelHSSq_pullback_backward_eq D hsT0 hHm hHb
  have hpull : (fun z z' => Kt' z z' - Kt z z') =
      fun z z' => (fun a b => discardedQuadraticKernelFrame D N s t' a b -
        discardedQuadraticKernelFrame D N s t a b) (D.Φ 0 s z) (D.Φ 0 s z') := by
    funext z z'
    exact discardedQuadraticKernel_diff_eq_frame_pullback D hT hN1 hs htIcc ht'Icc z z'
  have hHS_phys_eq : kernelHSSq (vlasovMeasure f s) ΔK =
      kernelHSSq (vlasovMeasure f 0)
        (fun z z' => discardedQuadraticKernelFrame D N s t' z z' -
          discardedQuadraticKernelFrame D N s t z z') := by
    dsimp only [ΔK, Kt, Kt']
    rw [hpull]
    exact hHS_eq
  have hHS_phys_le : kernelHSSq (vlasovMeasure f s) ΔK ≤ (2 * Mrow * Ca) ^ 2 := by
    rw [hHS_phys_eq]
    exact hframe_le
  have hpair_bound : (∫ Z : Config N, (pairKernelAverage ΔK Z) ^ 2
      ∂(productLaw f s N)) ≤ (2 * Mrow * Ca) ^ 2 :=
    hpair_le.trans hHS_phys_le
  -- rewrite the term difference
  have hterm_sub : ∀ Z : Config N,
      exactCoulombDiscQuadraticTerm D N s t' Z -
        exactCoulombDiscQuadraticTerm D N s t Z = pairKernelAverage ΔK Z := by
    intro Z
    unfold exactCoulombDiscQuadraticTerm
    exact pairKernelAverage_sub_kernel
      (exactCoulombBackwardDiscardedQuadraticKernel D N s t')
      (exactCoulombBackwardDiscardedQuadraticKernel D N s t) Z
  have hpair_meas : Measurable (fun Z : Config N => pairKernelAverage ΔK Z) :=
    measurable_pairKernelAverage hΔK_mU
  have hpair_abs : ∀ Z : Config N,
      |pairKernelAverage ΔK Z| ≤ (N : ℝ) * (C1 + C2) := by
    intro Z
    exact pairKernelAverage_abs_le (N := N) (P := ΔK) (C := C1 + C2) hΔK_bdd Z
  have hsqrt2_int : Integrable (fun Z : Config N => (pairKernelAverage ΔK Z) ^ 2)
      (productLaw f s N) := by
    haveI hprob : IsProbabilityMeasure (productLaw f s N) := by
      rw [show productLaw f s N = Measure.pi (fun _ : Fin N => vlasovMeasure f s) from rfl]
      infer_instance
    refine Integrable.of_bound (hpair_meas.pow_const 2).aestronglyMeasurable
      (((N : ℝ) * (C1 + C2)) ^ 2) (Filter.Eventually.of_forall fun Z => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hpair_abs Z) 2
  haveI hprobN : IsProbabilityMeasure (productLaw f s N) := by
    rw [show productLaw f s N = Measure.pi (fun _ : Fin N => vlasovMeasure f s) from rfl]
    infer_instance
  have hsqlin := smb_lintegral_ofReal_sq_eq_ofReal_integral_sq
    (μ := productLaw f s N) (g := fun Z : Config N => pairKernelAverage ΔK Z)
    hsqrt2_int
  -- elementary factor comparison
  have hcoef_nonneg : 0 ≤ 2 * Cr * CdiscCoeff * exactTruncationScale N := by
    exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hCr0) hCdiscCoeff0)
      (exactTruncationScale_nonneg N)
  have hminle := min_sqrt_mul_le (Δ := t' - t) (L := Llog) (d := softCutoffScale σ N)
    hΔ0 hLnonneg hdpos (by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt hL1)
  have hbase_le : 2 * Mrow * Ca ≤
      C * exactTruncationScale N * Real.sqrt Llog *
        min (Real.sqrt (t' - t)) ((t' - t) / Real.sqrt (softCutoffScale σ N)) := by
    have hmul := mul_le_mul_of_nonneg_left hminle hcoef_nonneg
    calc 2 * Mrow * Ca
        = (2 * Cr * CdiscCoeff * exactTruncationScale N) *
            min (Real.sqrt ((t' - t) * Llog))
              ((t' - t) / Real.sqrt (softCutoffScale σ N)) := by
          dsimp [Mrow, Ca]
          ring
      _ ≤ (2 * Cr * CdiscCoeff * exactTruncationScale N) *
            (Real.sqrt Llog * min (Real.sqrt (t' - t))
              ((t' - t) / Real.sqrt (softCutoffScale σ N))) := hmul
      _ = C * exactTruncationScale N * Real.sqrt Llog *
            min (Real.sqrt (t' - t))
              ((t' - t) / Real.sqrt (softCutoffScale σ N)) := by
          dsimp [C]
          ring
  have hbase0 : 0 ≤ 2 * Mrow * Ca :=
    mul_nonneg (mul_nonneg (by norm_num) hMrow0) hCa0
  have hsq_le := pow_le_pow_left₀ hbase0 hbase_le 2
  have hterm_sq : (fun Z : Config N =>
      (exactCoulombDiscQuadraticTerm D N s t' Z -
        exactCoulombDiscQuadraticTerm D N s t Z) ^ 2) =
      fun Z : Config N => (pairKernelAverage ΔK Z) ^ 2 := by
    funext Z
    rw [hterm_sub Z]
  calc (∫⁻ Z : Config N,
        ENNReal.ofReal
          ((exactCoulombDiscQuadraticTerm D N s t' Z -
            exactCoulombDiscQuadraticTerm D N s t Z) ^ 2)
        ∂(productLaw f s N))
      = ∫⁻ Z : Config N, ENNReal.ofReal ((pairKernelAverage ΔK Z) ^ 2)
          ∂(productLaw f s N) := by
          apply lintegral_congr
          intro Z
          rw [hterm_sub Z]
    _ = ENNReal.ofReal (∫ Z : Config N, (pairKernelAverage ΔK Z) ^ 2
          ∂(productLaw f s N)) := hsqlin
    _ ≤ ENNReal.ofReal ((2 * Mrow * Ca) ^ 2) := by
        exact ENNReal.ofReal_le_ofReal hpair_bound
    _ ≤ ENNReal.ofReal
          ((C * exactTruncationScale N *
              Real.sqrt (1 + Real.log (1 / softCutoffScale σ N)) *
              min (Real.sqrt (t' - t))
                ((t' - t) / Real.sqrt (softCutoffScale σ N))) ^ 2) := by
        refine ENNReal.ofReal_le_ofReal ?_
        simpa [Llog] using hsq_le

end RieszChaos.ProofsB
