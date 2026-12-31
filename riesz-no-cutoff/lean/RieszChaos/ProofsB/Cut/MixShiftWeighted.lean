module
public import RieszChaos.ProofsB.Cut.MixShiftEnlarged
public import RieszChaos.ProofsB.Cut.SwcMixField
public import RieszChaos.ProofsB.Cut.MixJetMajorantSecond
public import RieszChaos.ProofsB.Mid.MidEnlargedImpulse

@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos RieszChaos.N2 MeasureTheory Set Finset
open scoped Interval ENNReal

set_option maxHeartbeats 650000 in
theorem cut_mix_shift_weighted (V : CutTrial)
    (hm : CutMixture V.α V.T V.g V.flow.Φ V.F) (hαl : 3/2 < V.α) (hα2 : V.α ≤ 2)
    {C₀ : ℝ} (hC₀ : 0≤C₀) :
    ∃ C : ℝ,0≤C ∧ ∃ u₀ : ℝ,0<u₀ ∧ u₀≤1 ∧
      ∀ N : ℕ,1≤N→∀ s∈Icc 0 V.T,∀ L : ℝ,0<L→L≤u₀→∀ B c d : ℝ,0<c→c≤B→4*B≤1→B≤L→0≤d→d<1/2→V.α≤2-d→
        let M := midCenteredMajorant V.α V.flow.Φ s L B c d C₀
        let μ := vlasovMeasure (V.F N) s
        Measurable (Function.uncurry M) ∧
        (∀ p z, M p z=M z p ∧ 0≤M p z) ∧
        (∀ p ζ,Integrable (fun z=>‖rieszKernel V.α (ζ-position z)‖*M p z) μ ∧
          ∫ z,‖rieszKernel V.α (ζ-position z)‖*M p z ∂μ≤C*(shellJ B c : ℝ)*B^(2*d)) := by
  obtain ⟨C2,hC2,u2,hu2,hu21,H2⟩ := cut_mix_majorant_second V hm hα2 hC₀
  obtain ⟨Cw,hCw,uw,huw,huw1,Hw⟩ := cut_mix_shift_enlarged V hm hαl hα2
  obtain ⟨Ck,hCk,Hk⟩ := cut_swc_mix_kernel_row V hm
  let C := Cw+Ck*C₀
  have hC : 0≤C := by unfold C; positivity
  let u₀ := min u2 uw
  have hu₀ : 0<u₀ := lt_min hu2 huw
  have hu₁ : u₀≤1 := (min_le_left _ _).trans hu21
  refine ⟨C,hC,u₀,hu₀,hu₁,?_⟩
  intro N hN s hs L hL hL0 B c d hc hcB hB4 hBL hd hd2 hdα M μ
  have hB : 0<B := hc.trans_le hcB
  have hB1 : B≤1 := by linarith
  have hL1 : L≤1 := hL0.trans hu₁
  have hs' : s∈profileTimeInterval V.T := ⟨hs.1,by linarith [hs.2]⟩
  haveI : IsProbabilityMeasure μ := V.prob N hN s hs'
  have hμ1 : μ.real univ=1 := by simp [measureReal_def]
  let J : ℝ := shellJ B c
  let A := midEnlargedImpulse V.α V.flow.Φ s L B c
  let b := C₀*L*J*B^(1+d)
  have hJ : 0≤J := by unfold J; positivity
  have hb : 0≤b := by unfold b; positivity
  have hM (p z : Phase) : M p z=A p z+b := rfl
  have hpow1 : B^(3-V.α)≤B^(1+d) := Real.rpow_le_rpow_of_exponent_ge hB hB1 (by linarith)
  have hpow2 : B^(4-2*V.α)≤B^(2*d) := Real.rpow_le_rpow_of_exponent_ge hB hB1 (by linarith)
  have hpowb : B^(1+d)≤B^(2*d) := Real.rpow_le_rpow_of_exponent_ge hB hB1 (by linarith)
  obtain ⟨hMm,hMsym,_⟩ := H2 N hN s hs L hL (hL0.trans (min_le_left _ _)) B c d hc hcB hB4 hd hd2 hdα
  refine ⟨hMm,hMsym,?_⟩
  · intro p ζ
    let K (z : Phase) := ‖rieszKernel V.α (ζ-position z)‖
    have hKm : Measurable K :=
      ((RieszChaos.Proofs.pr_rieszKernel_measurable V.α).comp (measurable_const.sub measurable_fst)).norm
    have hKI : Integrable K μ := by
      refine ⟨hKm.aestronglyMeasurable,?_⟩
      unfold HasFiniteIntegral
      simp only [K,Real.eNorm_eq_ofReal_abs,abs_of_nonneg (norm_nonneg _)]
      exact (Hk N hN s hs ζ).trans_lt ENNReal.ofReal_lt_top
    obtain ⟨hI,hR⟩ := Hw N hN s hs L hL (hL0.trans (min_le_right _ _)) B c hc hcB hB4 hBL ζ p
    have he (z : Phase) : K z*M p z=K z*A p z+b*K z := by rw [hM]; ring
    change Integrable (fun z=>K z*M p z) μ ∧ (∫ z,K z*M p z ∂μ)≤C*J*B^(2*d)
    simp_rw [he]
    refine ⟨hI.add (hKI.const_mul _),?_⟩
    rw [integral_add hI (hKI.const_mul _),integral_const_mul]
    have hkR : ∫ z,K z ∂μ≤Ck := by
      rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun z=>norm_nonneg _) hKI.aestronglyMeasurable]
      exact ENNReal.toReal_le_of_le_ofReal hCk (Hk N hN s hs ζ)
    have hAR := hR.trans (mul_le_mul_of_nonneg_left hpow2 (by positivity : 0≤Cw*J))
    have hbR : b*Ck≤Ck*C₀*J*B^(2*d) := by
      unfold b
      calc C₀*L*J*B^(1+d)*Ck = Ck*C₀*J*(L*B^(1+d)) := by ring
        _ ≤ Ck*C₀*J*B^(2*d) := by
          refine mul_le_mul_of_nonneg_left ((mul_le_of_le_one_left (Real.rpow_nonneg hB.le _) hL1).trans hpowb) (by positivity)
    calc _ ≤ Cw*J*B^(2*d)+b*Ck := add_le_add hAR (mul_le_mul_of_nonneg_left hkR hb)
      _ ≤ Cw*J*B^(2*d)+Ck*C₀*J*B^(2*d) := add_le_add_right hbR _
      _ = (Cw+Ck*C₀)*J*B^(2*d) := by ring


end RieszChaos.ProofsB
