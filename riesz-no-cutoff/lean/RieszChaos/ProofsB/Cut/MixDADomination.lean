module

public import RieszChaos.ProofsB.Cut.MixDARawDomination
public import RieszChaos.ProofsB.Cut.MixDASecondDerivative
public import RieszChaos.ProofsB.Mid.MidActualImpulseRows
public import RieszChaos.ProofsB.Mid.MidActualSecondImpulseRows

@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos RieszChaos.N2 MeasureTheory Set
open scoped Interval
set_option backward.isDefEq.respectTransparency true

set_option maxHeartbeats 750000 in
/-- Actual centered time derivative pointwise estimate. The centering
cost is exactly the first row C(J+1)L² B^d; both physical orientations
have the same positive derivative shell majorant. -/
theorem cut_DA_impulse_domination (V : CutTrial)
    (hmix : CutMixture V.α V.T V.g V.flow.Φ V.F) (hα2 : V.α ≤ 2) :
    ∃ C : ℝ,0≤C ∧ ∀ N : ℕ, 1 ≤ N → ∀ s∈Icc 0 V.T,∀ L : ℝ,0<L→L≤1→
      ∀ c B ν d : ℝ,0<c→c≤B→B≤L→0<ν→ν≤1→0≤d→d≤2-V.α→
      ∀ w : ℝ→ℝ,Measurable w→(∀ u∈Icc 0 L,|w u|≤1)→∀ p z : Phase,
      let D (p z : Phase) := ‖fderiv ℝ (fun a : Pos=>∫ u in (0:ℝ)..L,w u • centredKernel V.α (V.F N) V.χ B c ν V.flow.Φ (s+u) s (p.1,a) z) p.2‖
      let E (p z : Phase) := ‖fderiv ℝ (fun a : Pos=>∫ u in (0:ℝ)..L,w u • centredKernel V.α (V.F N) V.χ B c ν V.flow.Φ (s+u) s z (p.1,a)) p.2‖
      let M := C*(midSpatialDerivativeSum V.α V.flow.Φ s L B c p z+ν⁻¹*midDerivativeVelocitySum V.α V.flow.Φ s L B c p z+
        (shellJ B c+1 : ℕ)*L^2*B^d)
      D p z≤M ∧ D z p≤M ∧ E p z≤M ∧ E z p≤M := by
  obtain ⟨C,hC,H⟩ := cut_DA_weighted_impulse_domination V hmix
  obtain ⟨K,hK,HK⟩ := cut_mix_raw_derivative_rows V hmix hα2
  obtain ⟨Csup,hCs,HS⟩ := cut_mix_raw_derivative_uniform V hmix
  refine ⟨C+2*K,by positivity,?_⟩
  intro N hN s hs L hL hL1 c B ν d hc hcB hBL hν hν1 hd hdα w hw hwb p z D E M
  have hs' : s∈profileTimeInterval V.T := ⟨hs.1,by linarith [hs.2]⟩
  let μ := vlasovMeasure (V.F N) s
  let τ := volume.restrict (Ioc (0:ℝ) L)
  haveI : IsFiniteMeasure τ := ⟨by simp [τ]⟩
  let F (u : ℝ) (p z : Phase) := midRawDerivNorm V.α V.χ B c ν V.flow.Φ (s+u) s p z
  let S := midSpatialDerivativeSum V.α V.flow.Φ s L B c p z+ν⁻¹*midDerivativeVelocitySum V.α V.flow.Φ s L B c p z
  let R := (shellJ B c+1 : ℕ)*L^2*B^d
  let W := 2*K*(shellJ B c+1 : ℕ)*L*B^d
  have hB : 0<B := hc.trans_le hcB
  have hR : 0≤R := by unfold R; positivity
  have hW : 0≤W := by unfold W; positivity
  have hFm (p z : Phase) : Integrable (fun u=>F u p z) τ := by
    have hm := mid_raw_derivative_clamped_measurable V.hα.1 V.frame V.hχ hs hL.le hL1 hc hcB hν
    have hmap : Measurable (fun u : ℝ=>(u,p,z)) := measurable_id.prodMk measurable_const
    have hm' : Measurable ((fun q : ℝ×Phase×Phase=>fderiv ℝ (fun a : Pos=>rawKernel V.α V.χ B c ν V.flow.Φ (s+clamp01 L q.1) s (q.2.1.1,a) q.2.2) q.2.1.2) ∘ (fun u : ℝ=>(u,p,z))) := hm.comp hmap
    let G (u : ℝ) := F (clamp01 L u) p z
    have hGm : Measurable G := hm'.norm
    have hG : Integrable G τ := (integrable_const (Csup*(c^(-(1+V.α))+ν⁻¹*c^(-V.α)))).mono' hGm.aestronglyMeasurable
      (ae_of_all _ fun u=>by
        have ht := clamp01_mem hL.le u
        have hn : 0≤G u := norm_nonneg _
        rw [Real.norm_eq_abs,abs_of_nonneg hn]
        exact HS s hs (clamp01 L u) ht.1 (ht.2.trans hL1) c B ν hc hcB hν p.1 p.2 z)
    refine hG.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    unfold G
    rw [clamp01_eq_of_mem_Ioc hu]
  have hrow (u : ℝ) (hu : u∈Ioc 0 L) (p : Phase) : (∫ y,F u p y ∂μ)≤W := by
    refine (HK N hN s hs u hu.1.le (hu.2.trans hL1) c B ν d hc hcB (hBL.trans hL1) hν hd hdα p).2.2.1.trans ?_
    have hν2 : ν^2≤1 := by nlinarith
    have he : B^(1+d)=B*B^d := by rw [Real.rpow_add hB,Real.rpow_one]
    rw [he]
    have h1 := mul_le_mul_of_nonneg_right hu.2 (Real.rpow_nonneg hB.le d)
    have h2 : ν^2*(B*B^d)≤L*B^d :=
      (mul_le_of_le_one_left (by positivity) hν2).trans (mul_le_mul_of_nonneg_right hBL (Real.rpow_nonneg hB.le _))
    unfold W
    exact (mul_le_mul_of_nonneg_left (add_le_add h1 h2) (by positivity : 0≤K*(shellJ B c+1 : ℕ))).trans_eq (by ring)
  have hD (p z : Phase) : D p z≤(∫ u in (0:ℝ)..L,F u p z)+2*K*R := by
    have he := (cut_mix_impulse_velocity_derivative V hmix hN hs hL hL1 hc hcB hν w hw hwb p.1 p.2 z).fderiv
    unfold D
    rw [he,intervalIntegral.integral_of_le hL.le,intervalIntegral.integral_of_le hL.le]
    refine (norm_integral_le_integral_norm _).trans ?_
    have hineq : ∀ᵐ u ∂τ,‖w u • fderiv ℝ (fun a : Pos=>centredKernel V.α (V.F N) V.χ B c ν V.flow.Φ (s+u) s (p.1,a) z) p.2‖≤F u p z+W := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
      rw [norm_smul,Real.norm_eq_abs]
      refine (mul_le_of_le_one_left (norm_nonneg _) (hwb u ⟨hu.1.le,hu.2⟩)).trans ?_
      rw [(cut_mix_centered_derivative V hmix hN hs hu.1.le (hu.2.trans hL1) hc hcB hν p.1 p.2 z).fderiv]
      exact (norm_sub_le _ _).trans (add_le_add le_rfl ((norm_integral_le_integral_norm _).trans (hrow u hu p)))
    have H' := integral_mono_of_nonneg (μ:=τ) (ae_of_all _ fun _=>norm_nonneg _) ((hFm p z).add (integrable_const W)) hineq
    change _ ≤ ∫ u,F u p z+W ∂τ at H'
    rw [integral_add (hFm p z) (integrable_const W),integral_const,smul_eq_mul] at H'
    have hv : τ.real univ=L := by
      rw [measureReal_def]
      change ((volume.restrict (Ioc 0 L)) univ).toReal=L
      rw [Measure.restrict_apply_univ,Real.volume_Ioc]
      simp [ENNReal.toReal_ofReal hL.le]
    rw [hv] at H'
    exact H'.trans_eq (by unfold W R; ring)
  have hE (p z : Phase) : E p z≤(∫ u in (0:ℝ)..L,F u p z)+2*K*R := by
    have he := (cut_DA_second_impulse_derivative V hmix hN hs hL hL1 hc hcB hν w hw hwb p.1 p.2 z).fderiv
    unfold E
    rw [he,intervalIntegral.integral_of_le hL.le,intervalIntegral.integral_of_le hL.le]
    refine (norm_integral_le_integral_norm _).trans ?_
    have hineq : ∀ᵐ u ∂τ,‖w u • fderiv ℝ (fun a : Pos=>centredKernel V.α (V.F N) V.χ B c ν V.flow.Φ (s+u) s z (p.1,a)) p.2‖≤F u p z := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
      rw [norm_smul,Real.norm_eq_abs]
      refine (mul_le_of_le_one_left (norm_nonneg _) (hwb u ⟨hu.1.le,hu.2⟩)).trans ?_
      have ht : s+u∈profileTimeInterval V.T := ⟨by linarith [hs.1,hu.1],by linarith [hs.2,hu.2]⟩
      rw [(cut_DA_centered_second_velocity_derivative (f := V.F N) V.hα.1 V.frame V.hχ hs' ht hc hcB hν z p.1 p.2).fderiv,norm_neg]
      exact le_rfl
    have hh := integral_mono_of_nonneg (μ:=τ) (ae_of_all _ fun _=>norm_nonneg _) (hFm p z) hineq
    exact hh.trans (le_add_of_nonneg_right (by positivity))
  obtain ⟨H1,H2⟩ := H s hs L hL hL1 c B ν hc hcB hν p z
  have hS : 0≤S := by
    unfold S midSpatialDerivativeSum midDerivativeVelocitySum midSpatialDerivativeBallImpulse midBallImpulse
    apply add_nonneg
    · exact Finset.sum_nonneg (fun j _=>intervalIntegral.integral_nonneg hL.le (fun u hu=>indicator_nonneg (fun _ _=>mul_nonneg hu.1 (Real.rpow_nonneg (shellA_pos hB j).le _)) _))
    · exact mul_nonneg (inv_nonneg.mpr hν.le) (Finset.sum_nonneg (fun j _=>intervalIntegral.integral_nonneg hL.le (fun u hu=>indicator_nonneg (fun _ _=>Real.rpow_nonneg (shellA_pos hB j).le _) _)))
  have hfinal : C*S+2*K*R≤M := by
    change C*S+2*K*R≤(C+2*K)*(S+R)
    nlinarith
  exact ⟨(hD p z).trans ((add_le_add H1 le_rfl).trans hfinal),
    (hD z p).trans ((add_le_add H2 le_rfl).trans hfinal),
    (hE p z).trans ((add_le_add H1 le_rfl).trans hfinal),
    (hE z p).trans ((add_le_add H2 le_rfl).trans hfinal)⟩

end RieszChaos.ProofsB
