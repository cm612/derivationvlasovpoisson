module

public import RieszChaos.ProofsB.E4Free.E4FreeDerivRep
public import RieszChaos.ProofsB.ExactCoulombProjection
public import RieszChaos.ProofsB.ECPairing
public import RieszChaos.ProofsB.E3.Defs
public import RieszChaos.ProofsB.E4Free.E4FreeCompIdentityA

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
set_option linter.unnecessarySimpa false
set_option linter.style.haveILetI false

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal InnerProductSpace

namespace RieszChaos.ProofsB.E4Inc

open RieszChaos.ProofsB.E3

variable {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}

/-- Continuity in the phase pair of a fixed initial-time derivative of
`Pkernel`. -/
lemma continuous_ecPkernelDeriv_slice
    (D : ExactCoulombSetup σ T0 χ f) {N : ℕ} (hN : 1 ≤ N)
    [IsProbabilityMeasure (vlasovMeasure f 0)]
    {s t : ℝ} (hs : s ∈ softTimeInterval T0) (ht : t ∈ softTimeInterval T0) :
    Continuous (fun p : Phase × Phase => ecPkernelDeriv D hN t s p.1 p.2) := by
  have hjoint := continuousOn_ecPkernelDeriv D hN
  let g : Phase × Phase → (ℝ × ℝ) × (Phase × Phase) := fun p => ((t, s), p)
  have hg : Continuous g := by fun_prop
  have hcomp := hjoint.comp_continuous hg
    (fun p => ⟨⟨ht, hs⟩, mem_univ p⟩)
  simpa [g, Function.comp_def] using hcomp

/-- Continuity in the phase pair of the physical regularised pulled-back
kernel at a fixed soft time. -/
lemma continuous_regPulledBack_soft_e4
    (D : ExactCoulombSetup σ T0 χ f) {N : ℕ} (hN : 1 ≤ N)
    {s : ℝ} (hs : s ∈ softTimeInterval T0) :
    Continuous (fun p : Phase × Phase =>
      regularisedPulledBackKernel 2 χ (softCutoffScale σ N) f D.Φ s p.1 p.2) := by
  have hf : SoftProfileCoulomb T0 f := D.base.limiting
  have hT0 : 0 < T0 := D.base.hT0
  have hχ : SmoothCutoff χ := D.base.cutoff
  have hd0 : 0 < softCutoffScale σ N := softCutoffScale_pos (by omega)
  have hjoint := continuousOn_regularisedPulledBackKernel_soft_joint hf hT0 hχ hd0 D.frame
  let g : Phase × Phase → ℝ × Phase × Phase := fun p => (s, p.1, p.2)
  have hg : Continuous g := by fun_prop
  let hmap : ∀ p, g p ∈ softTimeInterval T0 ×ˢ (Set.univ : Set (Phase × Phase)) :=
    fun p => ⟨hs, mem_univ p⟩
  have hcomp := hjoint.comp_continuous hg hmap
  simpa [g, Function.comp_def] using hcomp

/-- **Canonical composition identity.**  The difference of the
initial-time derivatives of `Pkernel` at `t'` and `t` equals the
composition kernel `qKernelD ∘ K_s + K_s^T ∘ qKernelD` in the canonical
frame. -/
theorem ecPkernelDeriv_sub_eq_comp
    (D : ExactCoulombSetup σ T0 χ f) {N : ℕ} (hN : 1 ≤ N)
    [IsProbabilityMeasure (vlasovMeasure f 0)]
    {s t t' : ℝ} (hs : s ∈ softTimeInterval T0) (ht : t ∈ softTimeInterval T0)
    (ht' : t' ∈ softTimeInterval T0) (z z' : Phase) :
    ecPkernelDeriv D hN t' s z z' - ecPkernelDeriv D hN t s z z' =
      kernelComposition (vlasovMeasure f 0)
          (qKernelD D N s t t')
          (fun z z' => regularisedPulledBackKernel 2 χ (softCutoffScale σ N) f D.Φ s z z') z z' +
        kernelComposition (vlasovMeasure f 0)
          (transposedKernel (fun z z' =>
            regularisedPulledBackKernel 2 χ (softCutoffScale σ N) f D.Φ s z z'))
          (qKernelD D N s t t') z z' := by
  classical
  let μ0 := vlasovMeasure f 0
  haveI hprob0 : IsProbabilityMeasure μ0 := by infer_instance
  haveI hopen : μ0.IsOpenPosMeasure :=
    soft_isOpenPosMeasure_vlasovMeasure_zero D.base.limiting D.base.hT0
  let Ks : Phase → Phase → ℝ := fun z z' =>
    regularisedPulledBackKernel 2 χ (softCutoffScale σ N) f D.Φ s z z'
  let Kd : Phase → Phase → ℝ := qKernelD D N s t t'
  have hKm1 : Measurable (Function.uncurry (D.ops.Pkernel N s t')) :=
    (D.ops.Pkernel_phase_contDiff N s hs t' ht').continuous.measurable
  have hKm2 : Measurable (Function.uncurry (D.ops.Pkernel N s t)) :=
    (D.ops.Pkernel_phase_contDiff N s hs t ht).continuous.measurable
  have hKd_meas : Measurable (Function.uncurry Kd) := by
    have h := hKm1.sub hKm2
    convert h using 1
    funext p
    rfl
  have hKs_meas : Measurable (Function.uncurry Ks) := by
    have hf : SoftProfileCoulomb T0 f := D.base.limiting
    have hT0 : 0 < T0 := D.base.hT0
    have hχ : SmoothCutoff χ := D.base.cutoff
    have hd0 : 0 < softCutoffScale σ N := softCutoffScale_pos (by omega)
    exact m14_reg_pulled_measurable hf (ec_frameFields D) hT0 hχ hd0 hs
  have hKs_cont : Continuous (fun p : Phase × Phase => Ks p.1 p.2) :=
    continuous_regPulledBack_soft_e4 D hN hs
  have hKd_cont : Continuous (fun p : Phase × Phase => Kd p.1 p.2) := by
    have h1 : Continuous (fun p : Phase × Phase => D.ops.Pkernel N s t' p.1 p.2) :=
      (D.ops.Pkernel_phase_contDiff N s hs t' ht').continuous
    have h2 : Continuous (fun p : Phase × Phase => D.ops.Pkernel N s t p.1 p.2) :=
      (D.ops.Pkernel_phase_contDiff N s hs t ht).continuous
    exact h1.sub h2
  -- bounds
  obtain ⟨Ms, hMs0, hMsb⟩ := ec_regPulled_bound D (by omega : 0 < N)
  have hKs_abs : ∀ z z', |Ks z z'| ≤ Ms := fun z z' => hMsb s hs z z'
  have hKs_norm : ∀ z z', ‖Ks z z'‖ ≤ Ms := fun z z' => by
    rw [Real.norm_eq_abs]; exact hKs_abs z z'
  obtain ⟨CP, hCP0, hCP⟩ := D.ops.Pkernel_bounded
  have hd0 : 0 < softCutoffScale σ N := softCutoffScale_pos (by omega)
  let Md : ℝ := 2 * (CP / softCutoffScale σ N)
  have hMd0 : 0 ≤ Md := by
    dsimp [Md]
    exact mul_nonneg (by norm_num) (div_nonneg hCP0 hd0.le)
  have hKd_abs : ∀ z z', |Kd z z'| ≤ Md := by
    intro z z'
    have h1 := hCP N hN s hs t' ht' z z'
    have h2 := hCP N hN s hs t ht z z'
    have htri := abs_sub (D.ops.Pkernel N s t' z z') (D.ops.Pkernel N s t z z')
    dsimp [Kd, qKernelD, Md]
    have hd1 : CP / softCutoffScale σ N = CP * (softCutoffScale σ N)⁻¹ := rfl
    rw [hd1] at h1 h2
    have hmd_eq : 2 * (CP * (softCutoffScale σ N)⁻¹) =
        CP * (softCutoffScale σ N)⁻¹ + CP * (softCutoffScale σ N)⁻¹ := by ring
    linarith [htri, h1, h2, hmd_eq, abs_nonneg (D.ops.Pkernel N s t' z z'),
      abs_nonneg (D.ops.Pkernel N s t z z')]
  have hKd_norm : ∀ z z', ‖Kd z z'‖ ≤ Md := fun z z' => by
    rw [Real.norm_eq_abs]; exact hKd_abs z z'
  -- representation of `Kd`
  have hKd_rep : RepresentsIntegralOperator Kd
      (P_R (D.ops.Ud N) s t' - P_R (D.ops.Ud N) s t) :=
    qKernelD_represents_e4 D hN hs ht ht'
  -- representation of `Ks` and of its transpose
  have hKs_rep : RepresentsIntegralOperator Ks (D.ops.Td N s) :=
    D.ops.Td_rep N s hs
  have hKsHS : IsHilbertSchmidtKernel μ0 Ks :=
    RieszChaos.Proofs.hk_isHilbertSchmidtKernel hKs_meas hKs_norm
  have hKst_rep : RepresentsIntegralOperator (transposedKernel Ks)
      (ContinuousLinearMap.adjoint (D.ops.Td N s)) :=
    RieszChaos.representsIntegralOperator_adjoint_of_hilbertSchmidt hKsHS hKs_rep
  -- the two compositions
  have hcomp1_rep : RepresentsIntegralOperator
      (kernelComposition μ0 Kd Ks)
      ((P_R (D.ops.Ud N) s t' - P_R (D.ops.Ud N) s t) ∘L D.ops.Td N s) :=
    representsIntegralOperator_kernelComposition (μ := μ0) hKd_meas hKs_meas
      hMd0 hMs0 hKd_abs hKs_abs hKd_rep hKs_rep
  have hcomp2_rep : RepresentsIntegralOperator
      (kernelComposition μ0 (transposedKernel Ks) Kd)
      ((ContinuousLinearMap.adjoint (D.ops.Td N s)) ∘L
        (P_R (D.ops.Ud N) s t' - P_R (D.ops.Ud N) s t)) :=
    representsIntegralOperator_kernelComposition (μ := μ0)
      (measurable_uncurry_transposed hKs_meas) hKd_meas
      hMs0 hMd0 (fun z z' => hKs_abs z' z) hKd_abs hKst_rep hKd_rep
  -- integrability of the two composition kernels against any `L²` function
  have hcomp1_meas : Measurable (Function.uncurry (kernelComposition μ0 Kd Ks)) :=
    measurable_kernelComposition (μ := μ0) hKd_meas hKs_meas
  have hcomp2_meas : Measurable (Function.uncurry
      (kernelComposition μ0 (transposedKernel Ks) Kd)) :=
    measurable_kernelComposition (μ := μ0) (measurable_uncurry_transposed hKs_meas) hKd_meas
  have hcomp1_bound : ∀ z z', ‖kernelComposition μ0 Kd Ks z z'‖ ≤ Md * Ms := by
    intro z z'
    rw [Real.norm_eq_abs]
    have h := abs_kernelComposition_le (μ := μ0) hKd_meas hKs_meas hMd0 hMs0
      hKd_abs hKs_abs z z'
    exact h
  have hcomp2_bound : ∀ z z',
      ‖kernelComposition μ0 (transposedKernel Ks) Kd z z'‖ ≤ Md * Ms := by
    intro z z'
    rw [Real.norm_eq_abs]
    have h := abs_kernelComposition_le (μ := μ0)
      (measurable_uncurry_transposed hKs_meas) hKd_meas hMs0 hMd0
      (fun z z' => hKs_abs z' z) hKd_abs z z'
    have hcomm : Md * Ms = Ms * Md := mul_comm _ _
    simpa [hcomm] using h
  have hi1 : ∀ g : Lp ℝ 2 μ0, ∀ᵐ x ∂μ0,
      Integrable (fun y => kernelComposition μ0 Kd Ks x y * (g : Phase → ℝ) y) μ0 :=
    fun g => Filter.Eventually.of_forall fun x =>
      RieszChaos.Proofs.hk_integrable_mul hcomp1_meas hcomp1_bound x g
  have hi2 : ∀ g : Lp ℝ 2 μ0, ∀ᵐ x ∂μ0,
      Integrable (fun y => kernelComposition μ0 (transposedKernel Ks) Kd x y *
        (g : Phase → ℝ) y) μ0 :=
    fun g => Filter.Eventually.of_forall fun x =>
      RieszChaos.Proofs.hk_integrable_mul hcomp2_meas hcomp2_bound x g
  have hRrep : RepresentsIntegralOperator
      (fun z z' => kernelComposition μ0 Kd Ks z z' +
        kernelComposition μ0 (transposedKernel Ks) Kd z z')
      (((P_R (D.ops.Ud N) s t' - P_R (D.ops.Ud N) s t) ∘L D.ops.Td N s) +
        ((ContinuousLinearMap.adjoint (D.ops.Td N s)) ∘L
          (P_R (D.ops.Ud N) s t' - P_R (D.ops.Ud N) s t))) :=
    representsIntegralOperator_add hcomp1_rep hcomp2_rep hi1 hi2
  -- representation of the difference of derivatives
  obtain ⟨C1, hC10, hC1⟩ := ecPkernelDeriv_bound D hN ht'
  obtain ⟨C2, hC20, hC2⟩ := ecPkernelDeriv_bound D hN ht
  have hDeriv_meas1 : Measurable (Function.uncurry (ecPkernelDeriv D hN t' s)) :=
    (continuous_ecPkernelDeriv_slice D hN hs ht').measurable
  have hDeriv_meas2 : Measurable (Function.uncurry (ecPkernelDeriv D hN t s)) :=
    (continuous_ecPkernelDeriv_slice D hN hs ht).measurable
  have hDeriv_bound1 : ∀ z z', ‖ecPkernelDeriv D hN t' s z z'‖ ≤ C1 := by
    intro z z'; rw [Real.norm_eq_abs]; exact hC1 s hs z z'
  have hDeriv_bound2 : ∀ z z', ‖ecPkernelDeriv D hN t s z z'‖ ≤ C2 := by
    intro z z'; rw [Real.norm_eq_abs]; exact hC2 s hs z z'
  have hiD1 : ∀ g : Lp ℝ 2 μ0, ∀ᵐ x ∂μ0,
      Integrable (fun y => ecPkernelDeriv D hN t' s x y * (g : Phase → ℝ) y) μ0 :=
    fun g => Filter.Eventually.of_forall fun x =>
      RieszChaos.Proofs.hk_integrable_mul hDeriv_meas1 hDeriv_bound1 x g
  have hiD2 : ∀ g : Lp ℝ 2 μ0, ∀ᵐ x ∂μ0,
      Integrable (fun y => ecPkernelDeriv D hN t s x y * (g : Phase → ℝ) y) μ0 :=
    fun g => Filter.Eventually.of_forall fun x =>
      RieszChaos.Proofs.hk_integrable_mul hDeriv_meas2 hDeriv_bound2 x g
  have hD1rep := ecPkernelDeriv_represents D hN hs ht'
  have hD2rep := ecPkernelDeriv_represents D hN hs ht
  have hLrep : RepresentsIntegralOperator
      (fun z z' => ecPkernelDeriv D hN t' s z z' - ecPkernelDeriv D hN t s z z')
      ((-(ContinuousLinearMap.adjoint (D.ops.Td N s) *
            (ContinuousLinearMap.adjoint (D.ops.Ud N t' s) * D.ops.Ud N t' s) +
          (ContinuousLinearMap.adjoint (D.ops.Ud N t' s) * D.ops.Ud N t' s) * D.ops.Td N s)) -
        (-(ContinuousLinearMap.adjoint (D.ops.Td N s) *
            (ContinuousLinearMap.adjoint (D.ops.Ud N t s) * D.ops.Ud N t s) +
          (ContinuousLinearMap.adjoint (D.ops.Ud N t s) * D.ops.Ud N t s) * D.ops.Td N s))) :=
    representsIntegralOperator_sub_e4 (μ := μ0) hD1rep hD2rep hiD1 hiD2
  -- operator identity
  let Qop : Lp ℝ 2 μ0 →L[ℝ] Lp ℝ 2 μ0 :=
    P_R (D.ops.Ud N) s t' - P_R (D.ops.Ud N) s t
  let Tdop : Lp ℝ 2 μ0 →L[ℝ] Lp ℝ 2 μ0 := D.ops.Td N s
  have hunfoldQ : Qop =
      (1 - ContinuousLinearMap.adjoint (D.ops.Ud N t' s) * D.ops.Ud N t' s) -
        (1 - ContinuousLinearMap.adjoint (D.ops.Ud N t s) * D.ops.Ud N t s) := by
    simp only [Qop, P_R, ContinuousLinearMap.mul_def]
  have hQop_eq : Qop =
      (ContinuousLinearMap.adjoint (D.ops.Ud N t s) * D.ops.Ud N t s) -
        (ContinuousLinearMap.adjoint (D.ops.Ud N t' s) * D.ops.Ud N t' s) := by
    rw [hunfoldQ]
    simp only [ContinuousLinearMap.mul_def]
    abel
  have hdPdiff : ((-(ContinuousLinearMap.adjoint (D.ops.Td N s) *
            (ContinuousLinearMap.adjoint (D.ops.Ud N t' s) * D.ops.Ud N t' s) +
          (ContinuousLinearMap.adjoint (D.ops.Ud N t' s) * D.ops.Ud N t' s) * D.ops.Td N s)) -
        (-(ContinuousLinearMap.adjoint (D.ops.Td N s) *
            (ContinuousLinearMap.adjoint (D.ops.Ud N t s) * D.ops.Ud N t s) +
          (ContinuousLinearMap.adjoint (D.ops.Ud N t s) * D.ops.Ud N t s) * D.ops.Td N s))) =
      ContinuousLinearMap.adjoint Tdop * Qop + Qop * Tdop := by
    rw [hQop_eq]
    simp only [Tdop]
    simp only [mul_sub, sub_mul]
    abel
  -- pull `hLrep` and `hRrep` to the same operator
  have hLrep' : RepresentsIntegralOperator
      (fun z z' => ecPkernelDeriv D hN t' s z z' - ecPkernelDeriv D hN t s z z')
      (ContinuousLinearMap.adjoint Tdop * Qop + Qop * Tdop) := by
    rw [← hdPdiff]
    exact hLrep
  have hRrep' : RepresentsIntegralOperator
      (fun z z' => kernelComposition μ0 Kd Ks z z' +
        kernelComposition μ0 (transposedKernel Ks) Kd z z')
      (ContinuousLinearMap.adjoint Tdop * Qop + Qop * Tdop) := by
    have hR : RepresentsIntegralOperator
        (fun z z' => kernelComposition μ0 Kd Ks z z' +
          kernelComposition μ0 (transposedKernel Ks) Kd z z')
        ((P_R (D.ops.Ud N) s t' - P_R (D.ops.Ud N) s t) * D.ops.Td N s +
          ContinuousLinearMap.adjoint (D.ops.Td N s) *
            (P_R (D.ops.Ud N) s t' - P_R (D.ops.Ud N) s t)) := by
      simpa only [ContinuousLinearMap.mul_def] using hRrep
    have hop_eq : ContinuousLinearMap.adjoint Tdop * Qop + Qop * Tdop =
        ContinuousLinearMap.adjoint (D.ops.Td N s) *
            (P_R (D.ops.Ud N) s t' - P_R (D.ops.Ud N) s t) +
          (P_R (D.ops.Ud N) s t' - P_R (D.ops.Ud N) s t) * D.ops.Td N s := by
      simp only [Tdop, Qop]
    rw [hop_eq, add_comm]
    exact hR
  -- difference represents zero
  have hKdKs_bound : ∀ z z', ‖kernelComposition μ0 Kd Ks z z'‖ ≤ Md * Ms := hcomp1_bound
  have hKsKd_bound : ∀ z z',
      ‖kernelComposition μ0 (transposedKernel Ks) Kd z z'‖ ≤ Md * Ms := hcomp2_bound
  have hsum_meas : Measurable (Function.uncurry (fun z z' =>
      kernelComposition μ0 Kd Ks z z' +
        kernelComposition μ0 (transposedKernel Ks) Kd z z')) := by
    have h := hcomp1_meas.add hcomp2_meas
    convert h using 1
    funext p
    rfl
  have hsum_bound : ∀ z z',
      ‖kernelComposition μ0 Kd Ks z z' +
        kernelComposition μ0 (transposedKernel Ks) Kd z z'‖ ≤ 2 * (Md * Ms) := by
    intro z z'
    refine (norm_add_le _ _).trans ?_
    linarith [hKdKs_bound z z', hKsKd_bound z z']
  have hsubrep : RepresentsIntegralOperator (μ := μ0)
      (fun z z' => (ecPkernelDeriv D hN t' s z z' - ecPkernelDeriv D hN t s z z') -
        (kernelComposition μ0 Kd Ks z z' +
          kernelComposition μ0 (transposedKernel Ks) Kd z z'))
      (0 : Lp ℝ 2 μ0 →L[ℝ] Lp ℝ 2 μ0) := by
    -- subtraction of two operators that both equal `ContinuousLinearMap.adjoint Tdop * Qop + Qop * Tdop`
    have hsub_op := representsIntegralOperator_sub_e4 (μ := μ0) hLrep' hRrep'
      (by
        intro g
        filter_upwards with x
        have hI1 := RieszChaos.Proofs.hk_integrable_mul hDeriv_meas1 hDeriv_bound1 x g
        have hI2 := RieszChaos.Proofs.hk_integrable_mul hDeriv_meas2 hDeriv_bound2 x g
        have heq : (fun y => (ecPkernelDeriv D hN t' s x y -
            ecPkernelDeriv D hN t s x y) * (g : Phase → ℝ) y) =
            fun y => ecPkernelDeriv D hN t' s x y * (g : Phase → ℝ) y -
              ecPkernelDeriv D hN t s x y * (g : Phase → ℝ) y := by
          funext y; ring
        rw [heq]
        exact hI1.sub hI2)
      (by
        intro g
        filter_upwards with x
        exact RieszChaos.Proofs.hk_integrable_mul hsum_meas hsum_bound x g)
    simpa using hsub_op
  -- continuity and boundedness of the difference kernel
  have hLk_cont : Continuous (fun p : Phase × Phase =>
      ecPkernelDeriv D hN t' s p.1 p.2 - ecPkernelDeriv D hN t s p.1 p.2) :=
    (continuous_ecPkernelDeriv_slice D hN hs ht').sub
      (continuous_ecPkernelDeriv_slice D hN hs ht)
  have hcomp1_cont : Continuous (fun p : Phase × Phase =>
      kernelComposition μ0 Kd Ks p.1 p.2) :=
    continuous_kernelComposition_e4 (μ := μ0) hKd_cont hKs_cont hMd0 hMs0 hKd_abs hKs_abs
  have hcomp2_cont : Continuous (fun p : Phase × Phase =>
      kernelComposition μ0 (transposedKernel Ks) Kd p.1 p.2) := by
    have hKst_cont : Continuous (fun p : Phase × Phase =>
        transposedKernel Ks p.1 p.2) := by
      have h := hKs_cont.comp continuous_swap
      convert h using 1
      funext p
      rfl
    exact continuous_kernelComposition_e4 (μ := μ0) hKst_cont hKd_cont
      hMs0 hMd0 (fun z z' => hKs_abs z' z) hKd_abs
  have hRk_cont : Continuous (fun p : Phase × Phase =>
      kernelComposition μ0 Kd Ks p.1 p.2 +
        kernelComposition μ0 (transposedKernel Ks) Kd p.1 p.2) :=
    hcomp1_cont.add hcomp2_cont
  have hdiff_cont : Continuous (fun p : Phase × Phase =>
      (ecPkernelDeriv D hN t' s p.1 p.2 - ecPkernelDeriv D hN t s p.1 p.2) -
        (kernelComposition μ0 Kd Ks p.1 p.2 +
          kernelComposition μ0 (transposedKernel Ks) Kd p.1 p.2)) :=
    hLk_cont.sub hRk_cont
  let Cdiff : ℝ := (C1 + C2) + 2 * (Md * Ms)
  have hCdiff0 : 0 ≤ Cdiff := by
    dsimp [Cdiff]
    have h1 : 0 ≤ C1 + C2 := add_nonneg hC10 hC20
    have h2 : 0 ≤ Md * Ms := mul_nonneg hMd0 hMs0
    positivity
  have hdiff_bound : ∀ z z',
      |(ecPkernelDeriv D hN t' s z z' - ecPkernelDeriv D hN t s z z') -
        (kernelComposition μ0 Kd Ks z z' +
          kernelComposition μ0 (transposedKernel Ks) Kd z z')| ≤ Cdiff := by
    intro z z'
    have h1 := hDeriv_bound1 z z'
    have h2 := hDeriv_bound2 z z'
    have h3 := hsum_bound z z'
    have hsubnorm : ‖ecPkernelDeriv D hN t' s z z' - ecPkernelDeriv D hN t s z z'‖ ≤ C1 + C2 := by
      refine (norm_sub_le _ _).trans ?_
      linarith
    calc |(ecPkernelDeriv D hN t' s z z' - ecPkernelDeriv D hN t s z z') -
          (kernelComposition μ0 Kd Ks z z' +
            kernelComposition μ0 (transposedKernel Ks) Kd z z')|
        ≤ ‖ecPkernelDeriv D hN t' s z z' - ecPkernelDeriv D hN t s z z'‖ +
            ‖kernelComposition μ0 Kd Ks z z' +
              kernelComposition μ0 (transposedKernel Ks) Kd z z'‖ := by
          rw [← Real.norm_eq_abs]
          exact norm_sub_le _ _
      _ ≤ (C1 + C2) + 2 * (Md * Ms) := add_le_add hsubnorm h3
  have hzero := continuous_bounded_kernel_eq_zero_of_represents_zero (μ := μ0)
    hCdiff0 hdiff_cont hdiff_bound hsubrep
  have heq := hzero z z'
  linarith [sub_eq_zero.mp heq]

end RieszChaos.ProofsB.E4Inc
