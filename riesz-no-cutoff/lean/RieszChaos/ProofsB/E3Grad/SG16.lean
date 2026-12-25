module

public import RieszChaos.ProofsB.E3Grad.SG15

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
set_option linter.unnecessarySimpa false
set_option linter.style.haveILetI false

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology Interval InnerProduct InnerProductSpace ENNReal NNReal

namespace RieszChaos.ProofsB.E3

open RieszChaos RieszChaos.Proofs RieszChaos.ProofsB
open RieszChaos.ProofsB.M6

variable {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}

set_option maxHeartbeats 790000 in
/-- Time-integrated Schur estimate: if at every `u ∈ [a0,b0]` the composition
kernel `T_u^* Q_u + Q_u T_u` has `gradL2` bounded by
`Csh * (ℓ rowSup(Q_u) + gradL2(Q_u))`, then the time integral has `gradL2`
at most the integral of the same bound. -/
lemma gradL2_timeIntegrated_comp_le
    {μ : Measure Phase} [IsProbabilityMeasure μ]
    {K Q : ℝ → Phase → Phase → ℝ} {CK CQ DK DQ : ℝ}
    (hCK0 : 0 ≤ CK) (hCQ0 : 0 ≤ CQ) (hDK0 : 0 ≤ DK) (hDQ0 : 0 ≤ DQ)
    (hKcont : Continuous (fun q : ℝ × (Phase × Phase) => K q.1 q.2.1 q.2.2))
    (hQcont : Continuous (fun q : ℝ × (Phase × Phase) => Q q.1 q.2.1 q.2.2))
    (hKdiff : ∀ u : ℝ, ContDiff ℝ 1 (fun p : Phase × Phase => K u p.1 p.2))
    (hQdiff : ∀ u : ℝ, ContDiff ℝ 1 (fun p : Phase × Phase => Q u p.1 p.2))
    (hKb : ∀ u z z', |K u z z'| ≤ CK)
    (hQb : ∀ u z z', |Q u z z'| ≤ CQ)
    (hKD : ∀ u (p : Phase × Phase),
      ‖fderiv ℝ (fun q : Phase × Phase => K u q.1 q.2) p‖ ≤ DK)
    (hQD : ∀ u (p : Phase × Phase),
      ‖fderiv ℝ (fun q : Phase × Phase => Q u q.1 q.2) p‖ ≤ DQ)
    {a0 b0 d Csh : ℝ} (hab : a0 ≤ b0)
    (hCsh0 : 0 ≤ Csh) (hlog0 : 0 ≤ 1 + Real.log (1 / d))
    (hschur : ∀ u ∈ Set.Icc a0 b0,
      gradL2 μ (compKernel μ K Q u) ≤
        Csh * ((1 + Real.log (1 / d)) * rowSupL2 μ (Q u) + gradL2 μ (Q u)))
    (hrowmeas : AEStronglyMeasurable (fun u : ℝ => rowSupL2 μ (Q u))
      (volume.restrict (Set.uIoc a0 b0)))
    (hgradmeas : AEStronglyMeasurable (fun u : ℝ => gradL2 μ (Q u))
      (volume.restrict (Set.uIoc a0 b0)))
    (hrowbdd : ∃ CR : ℝ, ∀ u ∈ Set.Icc a0 b0, rowSupL2 μ (Q u) ≤ CR)
    (hgradbdd : ∃ CG : ℝ, ∀ u ∈ Set.Icc a0 b0, gradL2 μ (Q u) ≤ CG) :
    gradL2 μ (timeIntegratedKernel (compKernel μ K Q) a0 b0) ≤
      Csh * ∫ u in a0..b0,
        ((1 + Real.log (1 / d)) * rowSupL2 μ (Q u) + gradL2 μ (Q u)) := by
  set ρ : Measure (Phase × Phase) := μ.prod μ with hρ
  set ν : Measure ℝ := volume.restrict (Set.uIoc a0 b0) with hν
  let G : ℝ → Phase → Phase → ℝ := fun u z z' =>
    ‖compDerivExpr μ K Q u z z'‖
  let H : ℝ → ℝ := fun u =>
    Csh * ((1 + Real.log (1 / d)) * rowSupL2 μ (Q u) + gradL2 μ (Q u))
  -- global nonnegativity of rowSupL2 for bounded continuous Q
  have hrow_nonneg : ∀ u : ℝ, 0 ≤ rowSupL2 μ (Q u) := by
    intro u
    have hbddrange : BddAbove (Set.range fun n : ℕ =>
        SoftGrad.rowL2 μ (Q u) (TopologicalSpace.denseSeq Phase n)) := by
      refine ⟨CQ, ?_⟩
      rintro _ ⟨n, rfl⟩
      exact SoftGrad.rowL2_le_of_abs_bound (μ := μ) hCQ0 (hQdiff u).continuous
        (hQb u) _
    have h := SoftGrad.rowSupD_nonneg μ (Q u) hbddrange
    simpa [rowSupL2] using h
  have hH0 : ∀ u : ℝ, 0 ≤ H u := by
    intro u
    have hrow0 := hrow_nonneg u
    have hgrad0 : 0 ≤ gradL2 μ (Q u) := Real.sqrt_nonneg _
    have hinner : 0 ≤ (1 + Real.log (1 / d)) * rowSupL2 μ (Q u) + gradL2 μ (Q u) := by
      have hmul : 0 ≤ (1 + Real.log (1 / d)) * rowSupL2 μ (Q u) :=
        mul_nonneg hlog0 hrow0
      linarith
    exact mul_nonneg hCsh0 hinner
  have hHmeas : AEStronglyMeasurable H ν := by
    have h1 : AEStronglyMeasurable (fun u : ℝ =>
        (1 + Real.log (1 / d)) * rowSupL2 μ (Q u)) ν :=
      hrowmeas.const_mul _
    have h2 : AEStronglyMeasurable (fun u : ℝ =>
        (1 + Real.log (1 / d)) * rowSupL2 μ (Q u) + gradL2 μ (Q u)) ν :=
      h1.add hgradmeas
    exact h2.const_mul Csh
  have hHbdd : ∃ CH : ℝ, ∀ u ∈ Set.Icc a0 b0, H u ≤ CH := by
    obtain ⟨CR, hCR⟩ := hrowbdd
    obtain ⟨CG, hCG⟩ := hgradbdd
    refine ⟨Csh * ((1 + Real.log (1 / d)) * CR + CG), fun u hu => ?_⟩
    have h1 := mul_le_mul_of_nonneg_left (hCR u hu) hlog0
    have h2 : (1 + Real.log (1 / d)) * rowSupL2 μ (Q u) + gradL2 μ (Q u) ≤
        (1 + Real.log (1 / d)) * CR + CG := by linarith [hCG u hu]
    exact mul_le_mul_of_nonneg_left h2 hCsh0
  -- derivative expression and its strong measurability
  have hDstrong : StronglyMeasurable (fun q : ℝ × (Phase × Phase) =>
      compDerivExpr μ K Q q.1 q.2.1 q.2.2) :=
    compDerivExpr_stronglyMeasurable (μ := μ) hKcont hQcont
  have hGstrong : StronglyMeasurable (fun q : ℝ × (Phase × Phase) =>
      G q.1 q.2.1 q.2.2) := hDstrong.norm
  have hGmeas : AEStronglyMeasurable (fun q : ℝ × (Phase × Phase) =>
      G q.1 q.2.1 q.2.2) (ν.prod ρ) := hGstrong.aestronglyMeasurable
  have hG0 : ∀ r z z', 0 ≤ G r z z' := fun r z z' => norm_nonneg _
  have hGpmeas : ∀ r ∈ Set.Icc a0 b0,
      AEMeasurable (fun p : Phase × Phase => G r p.1 p.2) ρ := by
    intro r hr
    let incl : Phase × Phase → ℝ × (Phase × Phase) := fun p => (r, p)
    have hincl : Measurable incl := measurable_const.prodMk measurable_id
    have hsec : StronglyMeasurable (fun p : Phase × Phase => G r p.1 p.2) := by
      have hcomp := hGstrong.comp_measurable hincl
      convert hcomp using 1
      funext p
      rfl
    exact hsec.aemeasurable
  have hGbd_const : ∀ u z z', G u z z' ≤ CQ * DK + CK * DQ := by
    intro u z z'
    exact compDerivExpr_norm_le (μ := μ) hCK0 hCQ0 hDK0 hDQ0
      hKdiff hQdiff hKb hQb hKD hQD u z z'
  -- pointwise Schur bound converted to L²-lintegral bound
  have hGlint : ∀ r ∈ Set.Icc a0 b0,
      (∫⁻ p : Phase × Phase, ENNReal.ofReal (G r p.1 p.2 ^ 2) ∂ρ) ≤
        ENNReal.ofReal (H r ^ 2) := by
    intro r hr
    have hEq_comp : ∀ z z', gradNormKernel (compKernel μ K Q r) z z' = G r z z' := by
      intro z z'
      exact compKernel_gradNorm_eq_family (μ := μ) hCK0 hCQ0 hKdiff hQdiff
        hKb hQb hKD hQD r z z'
    have hmeasG : AEStronglyMeasurable (fun p : Phase × Phase =>
        gradNormKernel (compKernel μ K Q r) p.1 p.2) ρ := by
      have hsm : StronglyMeasurable (fun p : Phase × Phase =>
          gradNormKernel (compKernel μ K Q r) p.1 p.2) := by
        let incl : Phase × Phase → ℝ × (Phase × Phase) := fun p => (r, p)
        have hincl : Measurable incl := measurable_const.prodMk measurable_id
        have hcomp := hGstrong.comp_measurable hincl
        convert hcomp using 1
        funext p
        exact hEq_comp p.1 p.2
      exact hsm.aestronglyMeasurable
    have hgrad := hschur r hr
    have hgrad' : gradL2 μ (compKernel μ K Q r) ≤ H r := hgrad
    have hHr0 : 0 ≤ H r := hH0 r
    have hbd : ∀ p : Phase × Phase,
        gradNormKernel (compKernel μ K Q r) p.1 p.2 ≤ CQ * DK + CK * DQ := by
      intro p
      rw [hEq_comp p.1 p.2]
      exact hGbd_const r p.1 p.2
    have hB0 : 0 ≤ CQ * DK + CK * DQ := by positivity
    have hres := lintegral_gradNorm_sq_le_of_gradL2_le (μ := μ)
      (Q := compKernel μ K Q r) (H := H r) (B := CQ * DK + CK * DQ)
      hmeasG hbd hB0 hHr0 hgrad'
    have hres_rho : (∫⁻ p : Phase × Phase,
        ENNReal.ofReal ((gradNormKernel (compKernel μ K Q r) p.1 p.2) ^ 2) ∂ρ) ≤
        ENNReal.ofReal ((H r) ^ 2) := by
      simpa [hρ] using hres
    have hcongr : (∫⁻ p : Phase × Phase,
        ENNReal.ofReal ((G r p.1 p.2) ^ 2) ∂ρ) =
        ∫⁻ p : Phase × Phase,
          ENNReal.ofReal ((gradNormKernel (compKernel μ K Q r) p.1 p.2) ^ 2) ∂ρ := by
      refine lintegral_congr fun p => ?_
      rw [← hEq_comp p.1 p.2]
    rw [hcongr]
    exact hres_rho
  -- apply kernelHSNorm time-integral Minkowski
  obtain ⟨hGHS, hGnorm_le⟩ := kernelHSNorm_timeIntegratedKernel_le_integral_norm
    (μ := μ) (G := G) (H := H) (a := a0) (b := b0) hab hGmeas hG0 hGpmeas
    hHmeas hH0 hHbdd hGlint
  -- compare gradL2 of the integrated kernel with kernelHSNorm of time-integrated G
  have hGint : ∀ z z' : Phase,
      IntervalIntegrable (fun u : ℝ => G u z z') volume a0 b0 := by
    intro z z'
    have hsec : StronglyMeasurable (fun u : ℝ => G u z z') := by
      let incl : ℝ → ℝ × (Phase × Phase) := fun u => (u, (z, z'))
      have hincl : Measurable incl := measurable_id.prodMk measurable_const
      have hcomp := hGstrong.comp_measurable hincl
      convert hcomp using 1
      funext u
      rfl
    have hmeasU : AEStronglyMeasurable (fun u : ℝ => G u z z') ν :=
      hsec.aestronglyMeasurable
    refine intervalIntegrable_of_aestronglyMeasurable_bound hab
      (by positivity : (0 : ℝ) ≤ CQ * DK + CK * DQ) hmeasU ?_
    filter_upwards with u
    rw [abs_of_nonneg (hG0 u z z')]
    exact hGbd_const u z z'
  -- continuity in time of each phase slice of compKernel
  have hcompcont : Continuous (fun q : ℝ × (Phase × Phase) =>
      compKernel μ K Q q.1 q.2.1 q.2.2) :=
    compKernel_continuous (μ := μ) hKcont hQcont hCK0 hCQ0 hKb hQb
  have hcont_slice : ∀ z' : Phase, Continuous (fun p : ℝ × Phase =>
      compKernel μ K Q p.1 p.2 z') := by
    intro z'
    have hmap : Continuous (fun p : ℝ × Phase =>
        ((p.1, (p.2, z')) : ℝ × (Phase × Phase))) := by
      have h1 : Continuous (fun p : ℝ × Phase => p.1) := continuous_fst
      have h2 : Continuous (fun p : ℝ × Phase => p.2) := continuous_snd
      exact h1.prodMk (h2.prodMk continuous_const)
    exact hcompcont.comp hmap
  have hderiv_all : ∀ u ∈ Set.uIcc a0 b0, ∀ z z' : Phase,
      HasFDerivAt (fun w : Phase => compKernel μ K Q u w z')
        (fderiv ℝ (fun w : Phase => compKernel μ K Q u w z') z) z :=
    fun u _ z z' => compKernel_hasFDerivAt_family (μ := μ) hCK0 hCQ0
      hKdiff hQdiff hKb hQb hKD hQD u z z'
  have hbdd_all : ∃ C : ℝ, ∀ u ∈ Set.uIcc a0 b0, ∀ z z' : Phase,
      ‖fderiv ℝ (fun w : Phase => compKernel μ K Q u w z') z‖ ≤ C :=
    ⟨CQ * DK + CK * DQ, fun u _ z z' => by
      rw [compKernel_fderiv_eq_compDerivExpr (μ := μ) hCK0 hCQ0
        hKdiff hQdiff hKb hQb hKD hQD u z z']
      exact hGbd_const u z z'⟩
  have hle_pointwise : ∀ z z' : Phase,
      gradNormKernel (timeIntegratedKernel (compKernel μ K Q) a0 b0) z z' ≤
        timeIntegratedKernel G a0 b0 z z' := by
    intro z z'
    refine gradNormKernel_timeIntegratedKernel_le (h := compKernel μ K Q)
      (a := a0) (b := b0) (G := G) hab hcont_slice hderiv_all hbdd_all ?_ ?_ z z'
    · intro u hu z0 z0'
      rw [compKernel_fderiv_eq_compDerivExpr (μ := μ) hCK0 hCQ0
        hKdiff hQdiff hKb hQb hKD hQD u z0 z0']
    · intro z0 z0'
      exact hGint z0 z0'
  have hTimeHS : IsHilbertSchmidtKernel μ (timeIntegratedKernel G a0 b0) := hGHS
  have hTimeK0 : ∀ z z', 0 ≤ timeIntegratedKernel G a0 b0 z z' := by
    intro z z'
    exact intervalIntegral.integral_nonneg hab (fun u _ => hG0 u z z')
  -- measurability of the squared gradNorm of the integrated kernel
  have hDerivSM := gradNormKernel_timeIntegrated_comp_eq_integral (μ := μ)
    hCK0 hCQ0 hDK0 hDQ0 hKcont hQcont hKdiff hQdiff hKb hQb hKD hQD hab
  have hQmeas : AEMeasurable (fun p : Phase × Phase =>
      (gradNormKernel (timeIntegratedKernel (compKernel μ K Q) a0 b0)
        p.1 p.2) ^ 2) ρ := by
    have hnormAEM : AEMeasurable (fun p : Phase × Phase =>
        ‖fderiv ℝ (fun w : Phase =>
          timeIntegratedKernel (compKernel μ K Q) a0 b0 w p.2) p.1‖) ρ :=
      hDerivSM.aestronglyMeasurable.aemeasurable.norm
    have hsq := hnormAEM.pow_const 2
    convert hsq using 1
    funext p
    rfl
  have hgrad_le : gradL2 μ (timeIntegratedKernel (compKernel μ K Q) a0 b0) ≤
      kernelHSNorm μ (timeIntegratedKernel G a0 b0) :=
    gradL2_le_kernelHSNorm_of_gradNorm_le (μ := μ) hTimeHS hTimeK0 hle_pointwise hQmeas
  have hHintegral : (∫ u in a0..b0, H u) = Csh * ∫ u in a0..b0,
      ((1 + Real.log (1 / d)) * rowSupL2 μ (Q u) + gradL2 μ (Q u)) := by
    dsimp [H]
    rw [intervalIntegral.integral_const_mul]
  rw [hHintegral] at hGnorm_le
  exact hgrad_le.trans hGnorm_le
