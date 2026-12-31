module

public import RieszChaos.ProofsB.Cut.MixJetAnnulusEnlarged
public import RieszChaos.ProofsB.Mid.MidCenteredMajorantRows

@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos RieszChaos.N2 MeasureTheory Set

set_option maxHeartbeats 620000 in
theorem cut_mix_majorant_second (D : CutTrial)
    (hm : CutMixture D.α D.T D.g D.flow.Φ D.F) (hα2 : D.α ≤ 2)
    {C₀ : ℝ} (hC₀ : 0≤C₀) :
    ∃ C : ℝ,0≤C ∧ ∃ u₀ : ℝ,0<u₀ ∧ u₀≤1 ∧
      ∀ N : ℕ,1≤N → ∀ s∈Icc 0 D.T,∀ L : ℝ,0<L→L≤u₀→∀ B c d : ℝ,
      0<c→c≤B→4*B≤1→0≤d→d<1/2→D.α≤2-d→
        let M := midCenteredMajorant D.α D.flow.Φ s L B c d C₀
        let μ := vlasovMeasure (D.F N) s
        Measurable (Function.uncurry M) ∧
        (∀ p z, M p z=M z p ∧ 0≤M p z) ∧
        (∀ p,Integrable (fun z=>M p z^2) μ ∧ ∫ z,M p z^2 ∂μ≤C*L*(shellJ B c : ℝ)^2*B^(2*d)) := by
  obtain ⟨C2,hC2,u₀,hu₀,hu₁,H2⟩ := cut_mix_enlarged_impulse_L2 D hm hα2
  refine ⟨2*(C2+C₀^2),by positivity,u₀,hu₀,hu₁,?_⟩
  intro N hN s hs L hL hL0 B c d hc hcB hB4 hd hd2 hdα M μ
  have hB : 0<B := hc.trans_le hcB
  have hB1 : B≤1 := by linarith
  have hL1 : L≤1 := hL0.trans hu₁
  have hs' : s∈profileTimeInterval D.T := ⟨hs.1,by linarith [hs.2]⟩
  haveI : IsProbabilityMeasure μ := D.prob N hN s hs'
  have hμ1 : μ.real univ=1 := by simp [measureReal_def]
  let J : ℝ := shellJ B c
  let A := midEnlargedImpulse D.α D.flow.Φ s L B c
  let b := C₀*L*J*B^(1+d)
  have hJ : 0≤J := by unfold J; positivity
  have hb : 0≤b := by unfold b; positivity
  have hM (p z : Phase) : M p z=A p z+b := rfl
  have hpow2 : B^(4-2*D.α)≤B^(2*d) := Real.rpow_le_rpow_of_exponent_ge hB hB1 (by linarith)
  have hpowb2 : (B^(1+d))^2≤B^(2*d) := by
    rw [←Real.rpow_natCast,←Real.rpow_mul hB.le]
    exact Real.rpow_le_rpow_of_exponent_ge hB hB1 (by norm_num; linarith)
  refine ⟨?_,?_,?_⟩
  · exact (mid_enlarged_impulse_joint_measurable D.frame hs hL.le hL1 (α:=D.α) (B:=B) (c:=c)).add measurable_const
  · intro p z
    obtain ⟨he,h0⟩ := mid_enlarged_impulse_symm_nonneg D.α D.flow.Φ s L B c hL.le hB p z
    simp_rw [hM]
    exact ⟨congrArg (·+b) he,add_nonneg h0 hb⟩
  · intro p
    obtain ⟨hI,hR⟩ := H2 N hN s hs L hL hL0 B c hc hcB hB4 p
    have hAm : AEStronglyMeasurable (A p) μ := by
      refine hI.aestronglyMeasurable.aemeasurable.sqrt.aestronglyMeasurable.congr (ae_of_all _ fun z=>?_ )
      exact Real.sqrt_sq (mid_enlarged_impulse_symm_nonneg D.α D.flow.Φ s L B c hL.le hB p z).2
    have hcomp (z : Phase) : (M p z)^2≤2*((A p z)^2+b^2) := by rw [hM]; nlinarith [sq_nonneg (A p z-b)]
    have hcompI : Integrable (fun z=>2*((A p z)^2+b^2)) μ :=
      (hI.add (integrable_const _)).const_mul _
    have hMI : Integrable (fun z=>M p z^2) μ :=
      hcompI.mono' ((hAm.add aestronglyMeasurable_const).pow 2) (ae_of_all _ fun z=>by
        rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]; exact hcomp z)
    refine ⟨hMI,?_⟩
    have H := integral_mono hMI hcompI hcomp
    rw [integral_const_mul,integral_add hI (integrable_const _),integral_const] at H
    have hm1 : (vlasovMeasure (D.F N) s).real univ=1 := hμ1
    simp only [hm1,hμ1,one_smul] at H
    have hA2 := hR.trans (mul_le_mul_of_nonneg_left hpow2 (by positivity : 0≤C2*L*J^2))
    have hb2 : b^2≤C₀^2*L*J^2*B^(2*d) := by
      have hL2 : L^2≤L := by nlinarith
      unfold b
      simp only [mul_pow]
      gcongr
    calc _ ≤ 2*((∫ z,A p z^2 ∂μ)+b^2) := H
      _ ≤ 2*(C2*L*J^2*B^(2*d)+C₀^2*L*J^2*B^(2*d)) := by gcongr
      _ = 2*(C2+C₀^2)*L*J^2*B^(2*d) := by ring
end RieszChaos.ProofsB
