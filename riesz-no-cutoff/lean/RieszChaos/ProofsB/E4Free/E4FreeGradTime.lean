module

public import RieszChaos.ProofsB.E3Grad.GradDiffDecomp
public import RieszChaos.ProofsB.E3Grad.SG24
public import RieszChaos.ProofsB.E3Grad.SG6
public import RieszChaos.ProofsB.E3Grad.SG23
public import RieszChaos.ProofsB.E3Grad.SG26
public import RieszChaos.ProofsB.E3Grad.SG12
public import RieszChaos.ProofsB.E3Grad.SG13
public import RieszChaos.ProofsB.E3Grad.SG21
public import RieszChaos.ProofsB.HSVolterra
public import RieszChaos.ProofsB.ECM1KernelBounds
public import RieszChaos.ProofsB.ECM1GradAux
public import RieszChaos.ProofsB.ECM1GradDeriv
public import RieszChaos.ProofsB.E4Inc.E4IncForceBridge

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
set_option linter.unnecessarySimpa false
set_option linter.style.haveILetI false

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology Interval InnerProduct InnerProductSpace ENNReal NNReal

namespace RieszChaos.ProofsB.E4Inc

open RieszChaos RieszChaos.Proofs RieszChaos.ProofsB
open RieszChaos.ProofsB.E3

variable {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}

/-- Backward scalar Grönwall inequality from the forward one. -/
lemma backward_gronwall {g : ℝ → ℝ} {a b A K : ℝ} (hab : a ≤ b) (hK : 0 ≤ K)
    (hgcont : ContinuousOn g (Set.Icc a b))
    (hg_nonneg : ∀ s ∈ Set.Icc a b, 0 ≤ g s)
    (hbound : ∀ s ∈ Set.Icc a b, g s ≤ A + K * ∫ r in s..b, g r) :
    ∀ s ∈ Set.Icc a b, g s ≤ A * Real.exp (K * (b - a)) := by
  let grev : ℝ → ℝ := fun v => g (b - v)
  have hcont_rev : ContinuousOn grev (Set.Icc (0 : ℝ) (b - a)) := by
    refine hgcont.comp (continuous_const.sub continuous_id).continuousOn ?_
    intro v hv
    exact ⟨by linarith [hv.2], by linarith [hv.1]⟩
  have hnonneg_rev : ∀ v ∈ Set.Icc (0 : ℝ) (b - a), 0 ≤ grev v := by
    intro v hv
    exact hg_nonneg (b - v) ⟨by linarith [hv.2], by linarith [hv.1, hab]⟩
  have hbound_rev : ∀ v ∈ Set.Icc (0 : ℝ) (b - a),
      grev v ≤ A + K * ∫ u in (0 : ℝ)..v, grev u := by
    intro v hv
    have hbv : b - v ∈ Set.Icc a b := ⟨by linarith [hv.2], by linarith [hv.1, hab]⟩
    have h1 := hbound (b - v) hbv
    have hsub : (∫ r in b - v..b, g r) = ∫ u in (0 : ℝ)..v, grev u := by
      have hcomp := intervalIntegral.integral_comp_sub_mul (f := g)
        (a := (0 : ℝ)) (b := v) (c := 1) (d := b) one_ne_zero
      simpa [grev] using hcomp
    rw [hsub] at h1
    exact h1
  have hgr := hsvolterra_integral_gronwall_bound (g := grev) (a := (0 : ℝ)) (b := b - a)
    (A := A) (K := K) (by linarith) hK hcont_rev hnonneg_rev hbound_rev
  intro s hs
  have hvs : b - s ∈ Set.Icc (0 : ℝ) (b - a) :=
    ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have hres := hgr (b - s) hvs
  have hgrev : grev (b - s) = g s := by simp [grev]
  rw [hgrev] at hres
  refine hres.trans ?_
  have hexp : K * (b - s - 0) ≤ K * (b - a) := by
    refine mul_le_mul_of_nonneg_left ?_ hK
    linarith [hs.1]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp) hA_nonneg
where
  hA_nonneg : 0 ≤ A := by
    by_contra hneg
    have hA0 := hg_nonneg b ⟨hab, le_rfl⟩
    -- from the bound at b: g b ≤ A, contradiction if g b ≥ 0
    have hb := hbound b ⟨hab, le_rfl⟩
    rw [intervalIntegral.integral_same, mul_zero, add_zero] at hb
    linarith

set_option maxHeartbeats 790000 in
/-- Pointwise first-variable gradient bound of the time integral of
`bSourceKernel`, with the exact interval length factor `b0 - a0`. -/
lemma gradNorm_bSource_timeIntegral_le_len
    (hb : ExactCoulombBase σ T0 χ f) (hΦ : IsSoftVlasovFrameOn T0 f Φ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (d : ℝ), 0 < d → d < 1 →
      ∀ (a0 b0 : ℝ), 0 ≤ a0 → b0 ≤ T0 → a0 ≤ b0 → ∀ z z' : Phase,
        gradNormKernel (fun z z' =>
            ∫ v in a0..b0, SoftGrad.bSourceKernel χ d f Φ v z z') z z' ≤
          (D / d ^ 3) * (b0 - a0) := by
  obtain ⟨D, hD0, hD⟩ := bSource_fderiv_snd_fixed_norm_le hb hΦ
  refine ⟨D, hD0, fun d hd0 hd1 a0 b0 ha0 hbT hab z z' => ?_⟩
  have hder := bSource_timeIntegral_hasFDerivAt hb hΦ hd0 hd1 ha0 hbT hab z z'
  unfold gradNormKernel
  rw [hder.fderiv]
  calc ‖∫ v in a0..b0,
        fderiv ℝ (fun x : Phase => SoftGrad.bSourceKernel χ d f Φ v x z') z‖
      ≤ (D / d ^ 3) * |b0 - a0| := by
        refine intervalIntegral.norm_integral_le_of_norm_le_const ?_
        intro v hv
        rw [Set.uIoc_of_le hab] at hv
        have hvS : v ∈ softTimeInterval T0 :=
          ⟨le_trans ha0 (le_of_lt hv.1), le_trans hv.2 hbT⟩
        exact hD d hd0 hd1 v hvS z z'
    _ = (D / d ^ 3) * (b0 - a0) := by
        rw [abs_of_nonneg (sub_nonneg.mpr hab)]


/-- Value bound for a kernel composition using the column `L¹` bound of `K`. -/
lemma compKernel_abs_le_rowL1 {μ : Measure Phase} [IsProbabilityMeasure μ]
    {K Q : Phase → Phase → ℝ} {CK CQ CR : ℝ}
    (hKc : Continuous (fun p : Phase × Phase => K p.1 p.2))
    (hQc : Continuous (fun p : Phase × Phase => Q p.1 p.2))
    (hCK0 : 0 ≤ CK) (hCQ0 : 0 ≤ CQ) (hCR0 : 0 ≤ CR)
    (hKb : ∀ z z' : Phase, |K z z'| ≤ CK)
    (hQb : ∀ z z' : Phase, |Q z z'| ≤ CQ)
    (hKcol : ∀ z' : Phase, ∫ w : Phase, |K w z'| ∂μ ≤ CR)
    (z z' : Phase) :
    |compKernel μ (fun _ => K) (fun _ => Q) 0 z z'| ≤ 2 * CR * CQ := by
  have hKz : Integrable (fun w : Phase => |K w z|) μ := by
    have hcont : Continuous (fun w : Phase => |K w z|) :=
      (hKc.comp (f := fun w : Phase => (w, z)) (by fun_prop)).abs
    refine Integrable.of_bound hcont.aestronglyMeasurable CK ?_
    filter_upwards with w
    rw [Real.norm_eq_abs, abs_abs]; exact hKb w z
  have hKz' : Integrable (fun w : Phase => |K w z'|) μ := by
    have hcont : Continuous (fun w : Phase => |K w z'|) :=
      (hKc.comp (f := fun w : Phase => (w, z')) (by fun_prop)).abs
    refine Integrable.of_bound hcont.aestronglyMeasurable CK ?_
    filter_upwards with w
    rw [Real.norm_eq_abs, abs_abs]; exact hKb w z'
  have h1 : |∫ w : Phase, K w z * Q w z' ∂μ| ≤ CQ * CR := by
    calc |∫ w : Phase, K w z * Q w z' ∂μ|
        ≤ ∫ w : Phase, |K w z * Q w z'| ∂μ := abs_integral_le_integral_abs
      _ = ∫ w : Phase, |K w z| * |Q w z'| ∂μ := by
          congr 1; funext w; rw [abs_mul]
      _ ≤ ∫ w : Phase, |K w z| * CQ ∂μ := by
          refine integral_mono ?_ (hKz.mul_const CQ) ?_
          · have hcont : Continuous (fun w : Phase => |K w z| * |Q w z'|) :=
              ((hKc.comp (f := fun w : Phase => (w, z)) (by fun_prop)).abs).mul
                ((hQc.comp (f := fun w : Phase => (w, z')) (by fun_prop)).abs)
            refine Integrable.of_bound hcont.aestronglyMeasurable (CK * CQ) ?_
            filter_upwards with w
            rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _))]
            exact mul_le_mul (hKb w z) (hQb w z') (abs_nonneg _) hCK0
          · intro w; exact mul_le_mul_of_nonneg_left (hQb w z') (abs_nonneg _)
      _ = (∫ w : Phase, |K w z| ∂μ) * CQ := by rw [integral_mul_const]
      _ ≤ CR * CQ := mul_le_mul_of_nonneg_right (hKcol z) hCQ0
      _ = CQ * CR := mul_comm _ _
  have h2 : |∫ w : Phase, Q z w * K w z' ∂μ| ≤ CQ * CR := by
    calc |∫ w : Phase, Q z w * K w z' ∂μ|
        ≤ ∫ w : Phase, |Q z w * K w z'| ∂μ := abs_integral_le_integral_abs
      _ = ∫ w : Phase, |Q z w| * |K w z'| ∂μ := by
          congr 1; funext w; rw [abs_mul]
      _ ≤ ∫ w : Phase, CQ * |K w z'| ∂μ := by
          refine integral_mono ?_ (hKz'.const_mul CQ) ?_
          · have hcont : Continuous (fun w : Phase => |Q z w| * |K w z'|) :=
              ((hQc.comp (f := fun w : Phase => (z, w)) (by fun_prop)).abs).mul
                ((hKc.comp (f := fun w : Phase => (w, z')) (by fun_prop)).abs)
            refine Integrable.of_bound hcont.aestronglyMeasurable (CQ * CK) ?_
            filter_upwards with w
            rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _))]
            exact mul_le_mul (hQb z w) (hKb w z') (abs_nonneg _) hCQ0
          · intro w; exact mul_le_mul_of_nonneg_right (hQb z w) (abs_nonneg _)
      _ = CQ * (∫ w : Phase, |K w z'| ∂μ) := by rw [integral_const_mul]
      _ ≤ CQ * CR := mul_le_mul_of_nonneg_left (hKcol z') hCQ0
  unfold compKernel
  refine (abs_add_le _ _).trans ?_
  calc |∫ w : Phase, K w z * Q w z' ∂μ| + |∫ w : Phase, Q z w * K w z' ∂μ|
      ≤ CQ * CR + CQ * CR := add_le_add h1 h2
    _ = 2 * CR * CQ := by ring

/-- Gradient bound for `compDerivExpr` using the column `L¹` bound of `K` and
the `L¹` bound on second-slot derivatives of `K`. -/
lemma compDerivExpr_norm_le_rowL1 {μ : Measure Phase} [IsProbabilityMeasure μ]
    {K Q : Phase → Phase → ℝ} {CK CQ DK DQ CL CR : ℝ}
    (hCK0 : 0 ≤ CK) (hCQ0 : 0 ≤ CQ) (hDK0 : 0 ≤ DK) (hDQ0 : 0 ≤ DQ)
    (hCL0 : 0 ≤ CL) (hCR0 : 0 ≤ CR)
    (hKc : Continuous (fun p : Phase × Phase => K p.1 p.2))
    (hQc : Continuous (fun p : Phase × Phase => Q p.1 p.2))
    (hKd : ContDiff ℝ 1 (fun p : Phase × Phase => K p.1 p.2))
    (hQd : ContDiff ℝ 1 (fun p : Phase × Phase => Q p.1 p.2))
    (hKb : ∀ z z' : Phase, |K z z'| ≤ CK)
    (hQb : ∀ z z' : Phase, |Q z z'| ≤ CQ)
    (hKD : ∀ p : Phase × Phase,
      ‖fderiv ℝ (fun q : Phase × Phase => K q.1 q.2) p‖ ≤ DK)
    (hQD : ∀ z w : Phase, ‖fstDeriv Q z w‖ ≤ DQ)
    (hKcol : ∀ z' : Phase, ∫ w : Phase, |K w z'| ∂μ ≤ CR)
    (hKsec : ∀ z : Phase, ∫ w : Phase, ‖secDeriv K w z‖ ∂μ ≤ CL)
    (z z' : Phase) :
    ‖compDerivExpr μ (fun _ => K) (fun _ => Q) 0 z z'‖ ≤ CQ * CL + DQ * CR := by
  have hsec : ∀ w : Phase, fderiv ℝ (fun x : Phase => K w x) z = secDeriv K w z := fun w =>
    fderiv_section_snd w z ((hKd.differentiable one_ne_zero) (w, z))
  have hfst : ∀ w : Phase, fderiv ℝ (fun x : Phase => Q x w) z = fstDeriv Q z w := fun w =>
    fderiv_section_fst z w ((hQd.differentiable one_ne_zero) (z, w))
  have hKf : Continuous (fun p : Phase × Phase =>
      fderiv ℝ (fun q : Phase × Phase => K q.1 q.2) p) :=
    hKd.continuous_fderiv one_ne_zero
  have hQf : Continuous (fun p : Phase × Phase =>
      fderiv ℝ (fun q : Phase × Phase => Q q.1 q.2) p) :=
    hQd.continuous_fderiv one_ne_zero
  have hsec_cont : Continuous (fun w : Phase => secDeriv K w z) := by
    have hmap : Continuous (fun w : Phase => ((w, z) : Phase × Phase)) :=
      continuous_id.prodMk continuous_const
    exact (hKf.comp hmap).clm_comp continuous_const
  have hfst_cont : Continuous (fun w : Phase => fstDeriv Q z w) := by
    have hmap : Continuous (fun w : Phase => ((z, w) : Phase × Phase)) :=
      continuous_const.prodMk continuous_id
    exact (hQf.comp hmap).clm_comp continuous_const
  have hQ1 : Continuous (fun w : Phase => Q w z') :=
    hQc.comp (f := fun w : Phase => (w, z')) (by fun_prop)
  have hK1 : Continuous (fun w : Phase => K w z') :=
    hKc.comp (f := fun w : Phase => (w, z')) (by fun_prop)
  let A : Phase → (Phase →L[ℝ] ℝ) := fun w => (Q w z') • secDeriv K w z
  let B : Phase → (Phase →L[ℝ] ℝ) := fun w => (K w z') • fstDeriv Q z w
  have hAcont : Continuous A := hQ1.smul hsec_cont
  have hBcont : Continuous B := hK1.smul hfst_cont
  have hsec_int : Integrable (fun w : Phase => ‖secDeriv K w z‖) μ := by
    refine Integrable.of_bound hsec_cont.norm.aestronglyMeasurable DK ?_
    filter_upwards with w
    rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
    exact RieszChaos.ProofsB.M6.m2_secL_norm_le hKD w z
  have hKint : Integrable (fun w : Phase => |K w z'|) μ := by
    refine Integrable.of_bound hK1.abs.aestronglyMeasurable CK ?_
    filter_upwards with w
    rw [Real.norm_eq_abs, abs_abs]; exact hKb w z'
  have hA_bound : ‖∫ w : Phase, A w ∂μ‖ ≤ CQ * CL := by
    calc ‖∫ w : Phase, A w ∂μ‖
        ≤ ∫ w : Phase, ‖A w‖ ∂μ := norm_integral_le_integral_norm A
      _ = ∫ w : Phase, |Q w z'| * ‖secDeriv K w z‖ ∂μ := by
          apply integral_congr_ae
          filter_upwards with w
          dsimp [A]
          rw [norm_smul, Real.norm_eq_abs]
      _ ≤ ∫ w : Phase, CQ * ‖secDeriv K w z‖ ∂μ := by
          refine integral_mono ?_ (hsec_int.const_mul CQ) ?_
          · refine Integrable.of_bound (hQ1.abs.mul hsec_cont.norm).aestronglyMeasurable
              (CQ * DK) ?_
            filter_upwards with w
            rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg _) (norm_nonneg _))]
            exact mul_le_mul (hQb w z') (RieszChaos.ProofsB.M6.m2_secL_norm_le hKD w z)
              (norm_nonneg _) hCQ0
          · intro w; exact mul_le_mul_of_nonneg_right (hQb w z') (norm_nonneg _)
      _ = CQ * ∫ w : Phase, ‖secDeriv K w z‖ ∂μ := by rw [integral_const_mul]
      _ ≤ CQ * CL := mul_le_mul_of_nonneg_left (hKsec z) hCQ0
  have hB_bound : ‖∫ w : Phase, B w ∂μ‖ ≤ DQ * CR := by
    calc ‖∫ w : Phase, B w ∂μ‖
        ≤ ∫ w : Phase, ‖B w‖ ∂μ := norm_integral_le_integral_norm B
      _ = ∫ w : Phase, |K w z'| * ‖fstDeriv Q z w‖ ∂μ := by
          apply integral_congr_ae
          filter_upwards with w
          dsimp [B]
          rw [norm_smul, Real.norm_eq_abs]
      _ ≤ ∫ w : Phase, |K w z'| * DQ ∂μ := by
          refine integral_mono ?_ (hKint.mul_const DQ) ?_
          · refine Integrable.of_bound (hK1.abs.mul hfst_cont.norm).aestronglyMeasurable
              (CK * DQ) ?_
            filter_upwards with w
            rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg _) (norm_nonneg _))]
            exact mul_le_mul (hKb w z') (hQD z w)
              (norm_nonneg _) hCK0
          · intro w
            exact mul_le_mul_of_nonneg_left (hQD z w)
              (abs_nonneg _)
      _ = (∫ w : Phase, |K w z'| ∂μ) * DQ := by rw [integral_mul_const]
      _ ≤ CR * DQ := mul_le_mul_of_nonneg_right (hKcol z') hDQ0
      _ = DQ * CR := mul_comm _ _
  have hcomp_eq : compDerivExpr μ (fun _ => K) (fun _ => Q) 0 z z' =
      (∫ w : Phase, A w ∂μ) + (∫ w : Phase, B w ∂μ) := by
    unfold compDerivExpr
    congr 1
    · apply integral_congr_ae; filter_upwards with w; simp [A, hsec w]
    · apply integral_congr_ae; filter_upwards with w; simp [B, hfst w]
  rw [hcomp_eq]
  exact (norm_add_le _ _).trans (add_le_add hA_bound hB_bound)


lemma gradNormKernel_eq_norm_fstDeriv {Q : Phase → Phase → ℝ}
    (hQd : ContDiff ℝ 1 (fun p : Phase × Phase => Q p.1 p.2)) (z z' : Phase) :
    gradNormKernel Q z z' = ‖fstDeriv Q z z'‖ := by
  unfold gradNormKernel
  rw [fderiv_section_fst z z' ((hQd.differentiable one_ne_zero) (z, z'))]


/-- Real column-`L¹` bound for `Kglob` from the lintegral row/column bound. -/
lemma Kglob_col_integral_le {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} (hb : ExactCoulombBase σ T0 χ f)
    (hΦ : IsSoftVlasovFrameOn T0 f Φ) {N : ℕ} (hN : 1 ≤ N)
    {CR : ℝ} (hCR0 : 0 ≤ CR)
    (hRC : ∀ (R : ℝ), 0 < R → ∀ t ∈ softTimeInterval T0,
      (∀ z : Phase, ∫⁻ z', ‖regularisedPulledBackKernel 2 χ R f Φ t z z'‖ₑ
        ∂(vlasovMeasure f 0) ≤ ENNReal.ofReal CR) ∧
      (∀ z' : Phase, ∫⁻ z, ‖regularisedPulledBackKernel 2 χ R f Φ t z z'‖ₑ
        ∂(vlasovMeasure f 0) ≤ ENNReal.ofReal CR))
    (u : ℝ) (z' : Phase) :
    ∫ w : Phase, |Kglob T0 χ (softCutoffScale σ N) f Φ u w z'|
      ∂(vlasovMeasure f 0) ≤ CR := by
  have hd0 : 0 < softCutoffScale σ N := softCutoffScale_pos (σ := σ) (by omega)
  have hmem : kpProj 0 T0 u ∈ softTimeInterval T0 :=
    ⟨(kpProj_mem hb.hT0.le u).1, (kpProj_mem hb.hT0.le u).2⟩
  have hcol := (hRC (softCutoffScale σ N) hd0 (kpProj 0 T0 u) hmem).2 z'
  have hcont : Continuous (fun w : Phase =>
      Kglob T0 χ (softCutoffScale σ N) f Φ u w z') :=
    (Kglob_continuous hb hΦ hd0).comp (f := fun w : Phase => (u, (w, z')))
      (by fun_prop)
  refine M6.m4_abs_integral_le_of_lintegral hcont hCR0 ?_
  simpa only [Kglob] using hcol

/-- Real `L¹` bound on the second-slot derivative of `Kglob`. -/
lemma Kglob_secDeriv_integral_le {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} (hb : ExactCoulombBase σ T0 χ f)
    (hΦ : IsSoftVlasovFrameOn T0 f Φ) {N : ℕ} (hN : 1 ≤ N)
    {CL : ℝ} (hCL0 : 0 ≤ CL)
    (hCL : ∀ (R : ℝ), 0 < R → R ≤ 1 → ∀ (r : ℝ) (z : Phase),
      ∫⁻ w : Phase, ENNReal.ofReal ‖M6.kpDsecL (Kx := fun r z z' =>
          regularisedPulledBackKernel 2 χ R f Φ (kpProj 0 T0 r) z z') r z w‖
        ∂(vlasovMeasure f 0) ≤ ENNReal.ofReal (CL / R))
    (u : ℝ) (z : Phase) :
    ∫ w : Phase, ‖secDeriv (Kglob T0 χ (softCutoffScale σ N) f Φ u) w z‖
      ∂(vlasovMeasure f 0) ≤ CL / softCutoffScale σ N := by
  have hd0 : 0 < softCutoffScale σ N := softCutoffScale_pos (σ := σ) (by omega)
  have hd1 : softCutoffScale σ N ≤ 1 := softCutoffScale_le_one hb.hσ0 hN
  have hCLd0 : 0 ≤ CL / softCutoffScale σ N := div_nonneg hCL0 hd0.le
  have hlint := hCL (softCutoffScale σ N) hd0 hd1 u z
  have hcont : Continuous (fun w : Phase =>
      ‖secDeriv (Kglob T0 χ (softCutoffScale σ N) f Φ u) w z‖) := by
    have hKdiff : ContDiff ℝ 1 (fun p : Phase × Phase =>
        Kglob T0 χ (softCutoffScale σ N) f Φ u p.1 p.2) :=
      Kglob_contDiff_phase hb hΦ hd0 u
    have hfcont : Continuous (fun p : Phase × Phase =>
        fderiv ℝ (fun q : Phase × Phase =>
          Kglob T0 χ (softCutoffScale σ N) f Φ u q.1 q.2) p) :=
      hKdiff.continuous_fderiv one_ne_zero
    have hsec_cont : Continuous (fun p : Phase × Phase =>
        secDeriv (Kglob T0 χ (softCutoffScale σ N) f Φ u) p.1 p.2) := by
      unfold secDeriv
      exact (hfcont.clm_comp continuous_const).comp
        (f := fun p : Phase × Phase => (p.1, p.2)) (by fun_prop)
    exact (hsec_cont.comp (f := fun w : Phase => (w, z)) (by fun_prop)).norm
  have hlin : ∀ w : Phase,
      ‖secDeriv (Kglob T0 χ (softCutoffScale σ N) f Φ u) w z‖ =
        ‖M6.kpDsecL (Kx := fun r z z' =>
          regularisedPulledBackKernel 2 χ (softCutoffScale σ N) f Φ (kpProj 0 T0 r) z z')
          u z w‖ := by
    intro w
    rfl
  have hlint' : ∫⁻ w : Phase,
      ‖(fun w : Phase => ‖secDeriv (Kglob T0 χ (softCutoffScale σ N) f Φ u) w z‖) w‖ₑ
        ∂(vlasovMeasure f 0) ≤ ENNReal.ofReal (CL / softCutoffScale σ N) := by
    refine le_trans (lintegral_mono fun w => ?_) hlint
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (norm_nonneg _), hlin w]
  have hint := M6.m4_abs_integral_le_of_lintegral hcont hCLd0 hlint'
  simpa only [abs_of_nonneg (norm_nonneg _)] using hint



end RieszChaos.ProofsB.E4Inc
