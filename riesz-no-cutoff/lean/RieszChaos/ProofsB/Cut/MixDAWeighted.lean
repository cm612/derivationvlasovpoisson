module
public import RieszChaos.ProofsB.Cut.MixDADomination
public import RieszChaos.ProofsB.Cut.MixDASums
public import RieszChaos.ProofsB.Cut.MixDASecondRows
@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos RieszChaos.N2 MeasureTheory Set
open scoped Interval ENNReal
set_option backward.isDefEq.respectTransparency true

set_option maxHeartbeats 700000 in
/-- Force-weighted first-velocity derivative rows of the actual A/LU,
uniform in the arbitrary initial force center. No loss except the
chosen c^-ε and the dyadic count. -/
theorem cut_DA_weighted_rows (V : CutTrial)
    (hm : CutMixture V.α V.T V.g V.flow.Φ V.F) (hα2 : V.α ≤ 2)
    {ε : ℝ} (hε : 0<ε) (hε1 : ε<1) :
    ∃ C : ℝ,0≤C ∧ ∃ u₀ : ℝ,0<u₀ ∧ u₀≤1 ∧
      ∀ N : ℕ, 1 ≤ N → ∀ s∈Icc 0 V.T,∀ L : ℝ,0<L→L≤u₀→
      ∀ c B ν d : ℝ,0<c→c≤B→B≤L→2*B≤1→0<ν→ν≤1→0≤d→d≤2-V.α→
      ∀ w : ℝ→ℝ,Measurable w→(∀ u∈Icc 0 L,|w u|≤1)→∀ ζ : Pos,∀ p : Phase,
      let G (z : Phase) := ‖rieszKernel V.α (ζ-position z)‖
      let D (p z : Phase) := ‖fderiv ℝ (fun a : Pos=>∫ u in (0:ℝ)..L,w u • centredKernel V.α (V.F N) V.χ B c ν V.flow.Φ (s+u) s (p.1,a) z) p.2‖
      let E (i k : Phase) := ‖fderiv ℝ (fun a : Pos=>∫ u in (0:ℝ)..L,w u • centredKernel V.α (V.F N) V.χ B c ν V.flow.Φ (s+u) s i (k.1,a)) k.2‖
      let μ := vlasovMeasure (V.F N) s
      let W := C*(shellJ B c+1 : ℕ)*(c^(-ε)*B^(2-V.α)+ν⁻¹*B^(4-2*V.α)+L^2*B^d)
      (Integrable (fun z=>G z*D p z) μ ∧ (∫ z,G z*D p z ∂μ)≤W) ∧
      (Integrable (fun z=>G z*E p z) μ ∧ (∫ z,G z*E p z ∂μ)≤W) := by
  obtain ⟨C,hC,HC⟩ := cut_DA_impulse_domination V hm hα2
  obtain ⟨K,hK,u₀,hu₀,hu₀1,HK⟩ := cut_DA_weighted_sums V hm hα2 hε hε1
  obtain ⟨Kf,hKf,HF⟩ := cut_swc_mix_kernel_row V hm
  obtain ⟨Kr,hKr,HR⟩ := cut_mix_impulse_derivative_rows V hm hα2
  obtain ⟨Kr',hKr',HR'⟩ := cut_DA_second_impulse_rows V hm hα2
  refine ⟨C*(K+Kf),by positivity,u₀,hu₀,hu₀1,?_⟩
  intro N hN s hs L hL hL0 c B ν d hc hcB hBL hB2 hν hν1 hd hdα w hw hwb ζ p G D E μ W
  have hL1 : L≤1 := hL0.trans hu₀1
  have hB : 0<B := hc.trans_le hcB
  have hs' : s∈profileTimeInterval V.T := ⟨hs.1,by linarith [hs.2]⟩
  let J : ℝ := shellJ B (c/2)
  let J' : ℝ := (shellJ B c+1 : ℕ)
  have hJ : J≤J' := by unfold J J'; exact_mod_cast mid_shell_count_half hB hc
  let S1 := midSpatialDerivativeSum V.α V.flow.Φ s L B c p
  let S2 := midDerivativeVelocitySum V.α V.flow.Φ s L B c p
  let R := J'*L^2*B^d
  have hR : 0≤R := by unfold R J'; positivity
  obtain ⟨hI1,hI2,hS1,hS2⟩ := HK N hN s hs L hL hL0 B c hc hcB hBL hB2 ζ p
  change Integrable (fun z=>G z*S1 z) μ at hI1
  change Integrable (fun z=>G z*S2 z) μ at hI2
  have hGm : Measurable G :=
    ((RieszChaos.Proofs.pr_rieszKernel_measurable V.α).comp (measurable_const.sub measurable_fst)).norm
  have hG : Integrable G μ := by
    refine ⟨hGm.aestronglyMeasurable,?_⟩
    unfold HasFiniteIntegral
    simp only [G,Real.eNorm_eq_ofReal_abs,abs_of_nonneg (norm_nonneg _)]
    exact (HF N hN s hs ζ).trans_lt ENNReal.ofReal_lt_top
  have hGb : ∫ z,G z ∂μ≤Kf := by
    have H := HF N hN s hs ζ
    have he : ENNReal.ofReal (∫ z,G z ∂μ)=∫⁻ z,ENNReal.ofReal (G z) ∂μ :=
      ofReal_integral_eq_lintegral_ofReal hG (ae_of_all _ fun _=>norm_nonneg _)
    rw [←he] at H
    exact (ENNReal.ofReal_le_ofReal_iff hKf).mp H
  let M (z : Phase) := C*(G z*S1 z+ν⁻¹*(G z*S2 z)+R*G z)
  have hMI : Integrable M μ := ((hI1.add (hI2.const_mul _)).add (hG.const_mul _)).const_mul _
  have hMb : ∫ z,M z ∂μ≤W := by
    unfold M
    have he1 := integral_add (hI1.add (hI2.const_mul ν⁻¹)) (hG.const_mul R)
    change (∫ z,G z*S1 z+ν⁻¹*(G z*S2 z)+R*G z ∂μ)=
      (∫ z,G z*S1 z+ν⁻¹*(G z*S2 z) ∂μ)+∫ z,R*G z ∂μ at he1
    have he2 := integral_add hI1 (hI2.const_mul ν⁻¹)
    change (∫ z,G z*S1 z+ν⁻¹*(G z*S2 z) ∂μ)=
      (∫ z,G z*S1 z ∂μ)+∫ z,ν⁻¹*(G z*S2 z) ∂μ at he2
    rw [integral_const_mul,he1,he2,integral_const_mul,integral_const_mul]
    have h1 : ∫ z,G z*S1 z ∂μ≤K*J'*c^(-ε)*B^(2-V.α) :=
      hS1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hJ hK) (by positivity)) (by positivity))
    have h2 : ∫ z,G z*S2 z ∂μ≤K*J'*B^(4-2*V.α) :=
      hS2.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hJ hK) (by positivity))
    refine (mul_le_mul_of_nonneg_left (add_le_add (add_le_add h1 (mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr hν.le))) (mul_le_mul_of_nonneg_left hGb hR)) hC).trans ?_
    unfold W R J'
    have hJ0 : 0≤(↑(shellJ B c+1):ℝ) := by positivity
    have h1 : 0≤c^(-ε)*B^(2-V.α) := by positivity
    have h2 : 0≤ν⁻¹*B^(4-2*V.α) := by positivity
    have h3 : 0≤L^2*B^d := by positivity
    nlinarith [mul_nonneg (mul_nonneg (mul_nonneg hC hKf) hJ0) h1,
      mul_nonneg (mul_nonneg (mul_nonneg hC hKf) hJ0) h2,
      mul_nonneg (mul_nonneg (mul_nonneg hC hK) hJ0) h3]
  have hD1 := (HR N hN s hs L hL hL1 c B ν d hc hcB hBL hν hν1 hd hdα w hw hwb p).1
  have hD2 := (HR' N hN s hs L hL hL1 c B ν d hc hcB hBL hν hν1 hd hdα w hw hwb p).2.1
  have hrow (Q : Phase→ℝ) (hQ : Integrable Q μ) (hQ0 : ∀ z,0≤Q z)
      (hdom : ∀ z,Q z≤C*(S1 z+ν⁻¹*S2 z+R)) :
      Integrable (fun z=>G z*Q z) μ ∧ (∫ z,G z*Q z ∂μ)≤W := by
    have hpoint (z : Phase) : G z*Q z≤M z :=
      (mul_le_mul_of_nonneg_left (hdom z) (norm_nonneg _)).trans_eq (by unfold M; ring)
    have hI : Integrable (fun z=>G z*Q z) μ := hMI.mono' (hGm.aestronglyMeasurable.mul hQ.aestronglyMeasurable)
      (ae_of_all _ fun z=>by rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (norm_nonneg _) (hQ0 z))]; exact hpoint z)
    exact ⟨hI,(integral_mono hI hMI hpoint).trans hMb⟩
  exact ⟨hrow (D p) hD1 (fun _=>norm_nonneg _)
      (fun z=>(HC N hN s hs L hL hL1 c B ν d hc hcB hBL hν hν1 hd hdα w hw hwb p z).1),
    hrow (E p) hD2 (fun _=>norm_nonneg _)
      (fun z=>(HC N hN s hs L hL hL1 c B ν d hc hcB hBL hν hν1 hd hdα w hw hwb p z).2.2.2)⟩

end RieszChaos.ProofsB
