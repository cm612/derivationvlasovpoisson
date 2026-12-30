module

public import RieszChaos.ProofsB.E4Free.E4FreeQuadTerm4

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
set_option linter.unnecessarySimpa false
set_option linter.style.haveILetI false

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology Finset
open scoped ENNReal InnerProductSpace

namespace RieszChaos.ProofsB.E4Inc

open RieszChaos RieszChaos.Proofs RieszChaos.ProofsB
open RieszChaos.ProofsB.E3

variable {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}

set_option maxHeartbeats 790000 in
/-- Build the per-instance package at fixed `(N, s, t, t')` from the uniform
data and the two soft-gradient bounds. -/
lemma physFreeQuad_instance
    (D : ExactCoulombSetup σ T0 χ f) {T : ℝ} (hT : T ≤ T0)
    (U : FreeQuadUniformData D T) {N : ℕ} (hN2 : 2 ≤ N)
    {s t t' : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T) (ht : t ∈ Set.Icc s T)
    (ht' : t' ∈ Set.Icc t T)
    (hgradN' : gradL2 (vlasovMeasure f 0) (qKernelD D N s t t') ≤
      U.Cg * (1 / softCutoffScale σ N) * quadM σ N t t')
    (hrowN' : rowSupL2 (vlasovMeasure f 0) (qKernelD D N s t t') ≤
      U.Cr * min (Real.sqrt ((t' - t) * (1 + Real.log (1 / softCutoffScale σ N))))
        ((t' - t) / Real.sqrt (softCutoffScale σ N))) :
    FreeQuadInstance U N s t t' := by
  have hχ : SmoothCutoff χ := D.base.cutoff
  have hσ0 : 0 < σ := D.base.hσ0
  have hσ1 : σ ≤ 1 := by linarith [D.base.hσ]
  have hN1 : 1 ≤ N := by omega
  have hNpos : 0 < N := by omega
  have hNne : (N : ℝ) ≠ 0 := by positivity
  have hs0 : s ∈ softTimeInterval T0 := ⟨hs.1, le_trans hs.2 hT⟩
  have ht0 : t ∈ softTimeInterval T0 :=
    ⟨le_trans hs.1 ht.1, le_trans ht.2 hT⟩
  have ht0' : t' ∈ softTimeInterval T0 :=
    ⟨le_trans (le_trans hs.1 ht.1) ht'.1, le_trans ht'.2 hT⟩
  haveI hprob0 : IsProbabilityMeasure (vlasovMeasure f 0) := e4_prob0 D
  let μs : Measure Phase := vlasovMeasure f s
  haveI hprobs : IsProbabilityMeasure μs := e4_phys_prob D hs0
  have hΔ0 : 0 ≤ t' - t := sub_nonneg.mpr ht'.1
  let d : ℝ := softCutoffScale σ N
  have hd0 : 0 < d := softCutoffScale_pos hNpos
  have hd1 : d ≤ 1 := softCutoffScale_le_one hσ0 hN1
  let m : ℝ := quadM σ N t t'
  have hm0 : 0 ≤ m := quadM_nonneg hΔ0
  let Llog : ℝ := quadLog N
  let Q : Phase → Phase → ℝ := physIncrementKernel D N s t t'
  let g : Phase → Phase → Pos := beG Q
  have hlogd_le : Real.log (1 / d) ≤ Real.log (N : ℝ) := by
    dsimp [d]
    exact log_one_div_softCutoffScale_le hσ0 hσ1 hN1
  have hrowMin := row_min_le_log_mul_min hΔ0 hd0 hd1 hN1 hlogd_le
  have hGle : gradL2 (vlasovMeasure f 0) (qKernelD D N s t t') ≤
      U.Cg * (1 / d) * m := by
    simpa only [d, m] using hgradN'
  have hrow_le : rowSupL2 (vlasovMeasure f 0) (qKernelD D N s t t') ≤
      U.Cr * Llog * m := by
    have h := mul_le_mul_of_nonneg_left hrowMin U.hCr0
    simpa only [d, m, Llog, quadLog, quadM, mul_assoc] using hrowN'.trans h
  have hQg_time : ∀ z z' : Phase, ‖g z z'‖ ≤ U.Ct * (t' - t) / d ^ 3 := by
    intro z z'
    simpa only [Q, g, d] using U.htime N hN2 s t t' hs0 ht0 ht0' ht.1 ht'.1 z z'
  have hQg_unif : ∀ z z' : Phase, ‖g z z'‖ ≤ U.Cu / d ^ 3 := by
    intro z z'
    simpa only [Q, g, d] using U.hunif N hN1 s hs0 t ht0 t' ht0' z z'
  let Mg : ℝ := U.Mg σ N t t'
  have hQg_bd' : ∀ z z' : Phase, ‖g z z'‖ ≤ (U.Cu + U.Ct) * m / d ^ 3 := by
    intro z z'
    by_cases hle : t' - t ≤ 1
    · have hΔm : t' - t ≤ m := by
        dsimp [m, quadM]
        refine le_min ?_ ?_
        · have hsq_le : (t' - t) ^ 2 ≤ t' - t := by nlinarith
          calc t' - t = Real.sqrt ((t' - t) ^ 2) := (Real.sqrt_sq hΔ0).symm
            _ ≤ Real.sqrt (t' - t) := Real.sqrt_le_sqrt hsq_le
        · have hsqrt1 : Real.sqrt d ≤ 1 :=
            (Real.sqrt_le_sqrt hd1).trans (by simp)
          rw [le_div_iff₀ (Real.sqrt_pos.mpr hd0)]
          nlinarith [mul_le_mul_of_nonneg_left hsqrt1 hΔ0]
      have hd3nn : 0 ≤ d ^ 3 := pow_nonneg hd0.le 3
      calc ‖g z z'‖ ≤ U.Ct * (t' - t) / d ^ 3 := hQg_time z z'
        _ ≤ U.Ct * m / d ^ 3 := by
            apply div_le_div_of_nonneg_right _ hd3nn
            exact mul_le_mul_of_nonneg_left hΔm U.hCt0
        _ ≤ (U.Cu + U.Ct) * m / d ^ 3 := by
            apply div_le_div_of_nonneg_right _ hd3nn
            exact mul_le_mul_of_nonneg_right (by linarith [U.hCu0]) hm0
    · have hge1 : 1 ≤ t' - t := by linarith
      have hm_ge1 : 1 ≤ m := by
        dsimp [m, quadM]
        refine le_min ?_ ?_
        · rw [← Real.sqrt_one]
          exact Real.sqrt_le_sqrt hge1
        · have hsqrt1 : Real.sqrt d ≤ 1 :=
            (Real.sqrt_le_sqrt hd1).trans (by simp)
          rw [le_div_iff₀ (Real.sqrt_pos.mpr hd0)]
          nlinarith [mul_le_mul_of_nonneg_left hsqrt1 (by norm_num : (0 : ℝ) ≤ 1)]
      have hd3nn : 0 ≤ d ^ 3 := pow_nonneg hd0.le 3
      have hCum : U.Cu ≤ U.Cu * m := by
        calc U.Cu = U.Cu * 1 := (mul_one _).symm
          _ ≤ U.Cu * m := mul_le_mul_of_nonneg_left hm_ge1 U.hCu0
      calc ‖g z z'‖ ≤ U.Cu / d ^ 3 := hQg_unif z z'
        _ ≤ U.Cu * m / d ^ 3 := div_le_div_of_nonneg_right hCum hd3nn
        _ ≤ (U.Cu + U.Ct) * m / d ^ 3 := by
            apply div_le_div_of_nonneg_right _ hd3nn
            exact mul_le_mul_of_nonneg_right (by linarith [U.hCt0]) hm0
  have hQg_bd : ∀ z z' : Phase, ‖g z z'‖ ≤ Mg := by
    intro z z'
    exact hQg_bd' z z'
  have hgm : Measurable (Function.uncurry g) := by
    dsimp only [g, Q, Function.uncurry]
    exact beG_physIncrementKernel_measurable D hs0 ht0 ht0'
  have hQm : Measurable (Function.uncurry Q) := by
    have hcd : ContDiff ℝ 1 (fun p : Phase × Phase => Q p.1 p.2) := by
      simpa only [Q] using physIncrementKernel_contDiff D hs0 ht0 ht0'
    have hfun : Function.uncurry Q = fun p : Phase × Phase => Q p.1 p.2 := rfl
    rw [hfun]
    exact hcd.continuous.measurable
  let CQ : ℝ := 2 * (U.CP / d)
  have hCQ0 : 0 ≤ CQ := by
    dsimp [CQ]
    exact mul_nonneg (by norm_num) (div_nonneg U.hCP0 hd0.le)
  have hQb : ∀ z z' : Phase, |Q z z'| ≤ CQ := by
    intro z z'
    have h1 := U.hCP N hN1 s hs0 t' ht0' (D.Φ 0 s z) (D.Φ 0 s z')
    have h2 := U.hCP N hN1 s hs0 t ht0 (D.Φ 0 s z) (D.Φ 0 s z')
    have htri := abs_sub (D.ops.Pkernel N s t' (D.Φ 0 s z) (D.Φ 0 s z'))
      (D.ops.Pkernel N s t (D.Φ 0 s z) (D.Φ 0 s z'))
    have hQeq : Q z z' =
        D.ops.Pkernel N s t' (D.Φ 0 s z) (D.Φ 0 s z') -
          D.ops.Pkernel N s t (D.Φ 0 s z) (D.Φ 0 s z') := rfl
    rw [hQeq]
    have h1' : |D.ops.Pkernel N s t' (D.Φ 0 s z) (D.Φ 0 s z')| ≤
        U.CP / softCutoffScale σ N := h1
    have h2' : |D.ops.Pkernel N s t (D.Φ 0 s z) (D.Φ 0 s z')| ≤
        U.CP / softCutoffScale σ N := h2
    dsimp [CQ, d]
    linarith [htri, h1', h2',
      abs_nonneg (D.ops.Pkernel N s t' (D.Φ 0 s z) (D.Φ 0 s z')),
      abs_nonneg (D.ops.Pkernel N s t (D.Φ 0 s z) (D.Φ 0 s z'))]
  have hIntG2 : Integrable (fun p : Phase × Phase => ‖g p.1 p.2‖ ^ 2)
      (μs.prod μs) := by
    refine integrable_bdd_prob (measurable_beG_physIncrementKernel_sq D hs0 ht0 ht0')
      (C := Mg ^ 2) (fun p => ?_)
    rw [abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (hQg_bd p.1 p.2) 2
  have hd_rpow : (1 / d) ^ 2 = d ^ (-2 : ℝ) := by
    have h1 : (1 / d) = d ^ (-1 : ℝ) := by
      rw [one_div, Real.rpow_neg_one]
    rw [h1, rpow_neg_one_sq hd0]
  let Rg : ℝ := U.Rg σ N t t'
  have hRg0 : 0 ≤ Rg := U.Rg_nonneg
  have hIter_le : ∫ z : Phase, ∫ z' : Phase, ‖g z z'‖ ^ 2 ∂μs ∂μs ≤ Rg := by
    have hMslice : ∀ w : Phase,
        ‖fderiv ℝ (fun z : Phase => D.Φ 0 s z) w‖ ≤ U.Ms := U.hMs s hs0
    have hIter := beG_physIncrementKernel_sq_integral_le D hN1 hs0 ht0 ht0'
      U.hMs0 hMslice
    have hIter' : ∫ z : Phase, ∫ z' : Phase, ‖g z z'‖ ^ 2 ∂μs ∂μs ≤
        U.Ms ^ 2 * (gradL2 (vlasovMeasure f 0) (qKernelD D N s t t')) ^ 2 := by
      simpa only [Q, g, μs] using hIter
    have hG2le : (gradL2 (vlasovMeasure f 0) (qKernelD D N s t t')) ^ 2 ≤
        (U.Cg * (1 / d) * m) ^ 2 :=
      pow_le_pow_left₀ (Real.sqrt_nonneg _) hGle 2
    have h2 : U.Ms ^ 2 * (gradL2 (vlasovMeasure f 0) (qKernelD D N s t t')) ^ 2 ≤
        Rg := by
      have hstep := mul_le_mul_of_nonneg_left hG2le (sq_nonneg U.Ms)
      have hEq : U.Ms ^ 2 * (U.Cg * (1 / d) * m) ^ 2 = Rg := by
        dsimp [Rg, FreeQuadUniformData.Rg, FreeQuadUniformData.RgC]
        rw [mul_pow, mul_pow, hd_rpow]
        ring
      exact hstep.trans_eq hEq
    exact hIter'.trans h2
  have hg_le : ∫ p : Phase × Phase, ‖g p.1 p.2‖ ^ 2 ∂(μs.prod μs) ≤ Rg := by
    have hval : ∫ p : Phase × Phase, ‖g p.1 p.2‖ ^ 2 ∂(μs.prod μs) =
        ∫ z : Phase, ∫ z' : Phase, ‖g z z'‖ ^ 2 ∂μs ∂μs :=
      integral_prod (fun p : Phase × Phase => ‖g p.1 p.2‖ ^ 2) hIntG2
    rw [hval]
    exact hIter_le
  have hQ2 : kernelHSSq μs Q ≤ (U.Cr * Llog * m) ^ 2 := by
    have hEq : kernelHSSq μs Q =
        ∫ p : Phase × Phase, Q p.1 p.2 ^ 2 ∂(μs.prod μs) :=
      kernelHSSq_eq_integral_prod hQm ⟨CQ, hCQ0, hQb⟩
    rw [hEq]
    have h := physIncrementKernel_sq_integral_le_rowSup D hN1 hs0 ht0 ht0'
      (Mrow := U.Cr * Llog * m) hrow_le
    simpa only [Q, μs] using h
  have hcent : ∀ x : Phase, ∫ y : Phase, g x y ∂μs = 0 := by
    intro x
    have hQg_raw' : ∀ z z' : Phase,
        ‖beG (physIncrementKernel D N s t t') z z'‖ ≤ Mg := by
      intro z z'
      simpa only [g, Q] using hQg_bd z z'
    have h := beG_physIncrementKernel_centred (N := N) D hN1 hs0 ht0 ht0'
      hQg_raw' x
    simpa only [g, Q, μs] using h
  exact ⟨hN2, hs, ht, ht', hGle, hQg_bd, hgm, hQm, hQb, hIntG2, hg_le, hQ2, hcent⟩

set_option maxHeartbeats 790000 in
/-- **The free-transport/quadratic bound.**  This is the single analytic
input `ExactCoulombPhysFreeQuadBound` of the physical `hInc` adapter. -/
theorem exactCoulombPhysFreeQuadBound_proved
    (D : ExactCoulombSetup σ T0 χ f) {T : ℝ} (hTpos : 0 < T) (hT : T ≤ T0) :
    ExactCoulombPhysFreeQuadBound D T := by
  obtain ⟨Cg, hCg0, hgradN⟩ := eq_softgrad_grad_Pkernel D hTpos hT
  obtain ⟨Cr, hCr0, hrowN⟩ := eq_softgrad_row_Pkernel D hTpos hT
  obtain ⟨Ms, hMs0, hMs⟩ :=
    soft_backward_flow_fderiv_bound D.base.limiting D.frame D.base.hT0
  obtain ⟨Ct, hCt0, htimeN⟩ := physIncrementKernel_beG_time_le D
  obtain ⟨Cu, hCu0, hunifN⟩ := physIncrementKernel_beG_uniform_bound D
  obtain ⟨CEreg, hCEreg0, hCEregN⟩ :=
    ecm1_regField_bound D.base.limiting D.base.hT0 D.base.cutoff
  obtain ⟨Cρ, hCρ0, hρb⟩ := soft_exists_spatialDensity_bound D.base.limiting
  obtain ⟨CT, hCT0, hCTN⟩ := kernelHSSq_regularisedLinearisedKernel_uniform D
  obtain ⟨C0row, hC0row0, hrowR⟩ :=
    regularisedForceKernel_row_sq_le D.base.limiting D.base.hT0 D.base.cutoff
  obtain ⟨CP, hCP0, hCP⟩ := D.ops.Pkernel_bounded
  obtain ⟨Bψ, hBψ0, hBψ⟩ := ecm1_score_bound D.base.limiting
  let U : FreeQuadUniformData D T :=
    { Cg := Cg
      Cr := Cr
      Ms := Ms
      Ct := Ct
      Cu := Cu
      CEreg := CEreg
      Cρ := Cρ
      CT := CT
      C0row := C0row
      CP := CP
      Bψ := Bψ
      hCg0 := hCg0
      hCr0 := hCr0
      hMs0 := hMs0
      hCt0 := hCt0
      hCu0 := hCu0
      hCEreg0 := hCEreg0
      hCρ0 := hCρ0
      hCT0 := hCT0
      hC0row0 := hC0row0
      hCP0 := hCP0
      hBψ0 := hBψ0
      hgradN := hgradN
      hrowN := hrowN
      hMs := hMs
      htime := htimeN
      hunif := hunifN
      hCEreg := hCEregN
      hρb := hρb
      hCT := hCTN
      hrowR := hrowR
      hCP := hCP
      hBψ := hBψ }
  refine ⟨U.Cfinal, 4, U.Cfinal_nonneg, ?_⟩
  filter_upwards [U.hgradN, U.hrowN, Filter.eventually_ge_atTop 2] with N hgradN' hrowN' hN2
  intro s hs t ht t' ht'
  haveI hprob0 : IsProbabilityMeasure (vlasovMeasure f 0) := e4_prob0 D
  haveI hprobs : IsProbabilityMeasure (vlasovMeasure f s) :=
    e4_phys_prob D ⟨hs.1, le_trans hs.2 hT⟩
  have hI : FreeQuadInstance U N s t t' :=
    physFreeQuad_instance D hT U hN2 hs ht ht'
      (hgradN' s hs t ht t' ht') (hrowN' s hs t ht t' ht')
  obtain ⟨h1m, h1i, h1b⟩ := physFreeQuad_f1 D hT U hI
  obtain ⟨h2m, h2i, h2b⟩ := physFreeQuad_f2 D hT U hI
  obtain ⟨h3m, h3i, h3b⟩ := physFreeQuad_f3 D hT U hI
  obtain ⟨h4m, h4i, h4b⟩ := physFreeQuad_f4 D hT U hI
  let X : ℝ := quadLog N ^ 4 * exactCoulombErrorFactor σ N * quadM σ N t t'
  have hdecomp : ∀ Z : Config N, physIncFreeQuadRemainder D T N s t t' Z =
      freeQuadF1 D N s t t' Z + freeQuadF2 D N s t t' Z +
        freeQuadF3 D N s t t' Z + freeQuadF4 D N s t t' Z := by
    intro Z
    rw [physIncFreeQuadRemainder_eq_decomp D hN2 hTpos hT hs ht ht' Z]
    simp only [freeQuadF1, freeQuadF2, freeQuadF3, freeQuadF4]
    ring
  have hprod : productLaw f s N = Measure.pi (fun _ : Fin N => vlasovMeasure f s) := rfl
  have hass := quad_lintegral_assembly (μ := Measure.pi fun _ : Fin N => vlasovMeasure f s)
    (F := fun Z : Config N => physIncFreeQuadRemainder D T N s t t' Z)
    (f1 := freeQuadF1 D N s t t') (f2 := freeQuadF2 D N s t t')
    (f3 := freeQuadF3 D N s t t') (f4 := freeQuadF4 D N s t t')
    (K1 := U.K1c) (K2 := U.K3c) (K3 := U.K4c) (K4 := U.K2c) (X := X)
    U.K1c_pos U.K3c_pos U.K4c_pos U.K2c_pos hdecomp
    h1m h2m h3m h4m
    (by simpa only [X, mul_assoc] using h1i)
    (by simpa only [X, mul_assoc] using h2i)
    (by simpa only [X, mul_assoc] using h3i)
    (by simpa only [X, mul_assoc] using h4i)
    (by simpa only [X, mul_assoc] using h1b)
    (by simpa only [X, mul_assoc] using h2b)
    (by simpa only [X, mul_assoc] using h3b)
    (by simpa only [X, mul_assoc] using h4b)
  -- absorb the extra `1` in `Cfinal = 1 + K1c + K2c + K3c + K4c`
  have hX0 : 0 ≤ X := by
    dsimp [X, quadLog, quadM]
    have hNge : (1 : ℝ) ≤ (N : ℝ) := by
      have hN1 : 1 ≤ N := by omega
      exact_mod_cast hN1
    have hlog0 : 0 ≤ 1 + Real.log (N : ℝ) := by
      have := Real.log_nonneg hNge; linarith
    have hΔ0 : 0 ≤ t' - t := sub_nonneg.mpr ht'.1
    exact mul_nonneg (mul_nonneg (pow_nonneg hlog0 4)
      (exactCoulombErrorFactor_nonneg σ N)) (quadM_nonneg hΔ0)
  have hKsum_le : U.K1c + U.K3c + U.K4c + U.K2c ≤ U.Cfinal := by
    dsimp [FreeQuadUniformData.Cfinal]
    linarith [U.K1c_nonneg, U.K2c_nonneg, U.K3c_nonneg, U.K4c_nonneg]
  have hbound_le : ((U.K1c + U.K3c + U.K4c + U.K2c) * X) ^ 2 ≤
      (U.Cfinal * X) ^ 2 := by
    have h0 : 0 ≤ U.K1c + U.K3c + U.K4c + U.K2c := by
      linarith [U.K1c_nonneg, U.K2c_nonneg, U.K3c_nonneg, U.K4c_nonneg]
    exact pow_le_pow_left₀ (mul_nonneg h0 hX0)
      (mul_le_mul_of_nonneg_right hKsum_le hX0) 2
  rw [hprod]
  refine ⟨hass.1, ?_⟩
  refine hass.2.trans ?_
  apply ENNReal.ofReal_le_ofReal
  simpa only [X, quadLog, quadM, mul_assoc] using hbound_le

end RieszChaos.ProofsB.E4Inc
