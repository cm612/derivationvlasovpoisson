module

public import RieszChaos.ProofsB.Mid.MidWeightedImpulseDomination
public import RieszChaos.ProofsB.Mid.MidActualImpulseRows
public import RieszChaos.ProofsB.Mid.MidActualSecondImpulseRows

@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos RieszChaos.N2 MeasureTheory Set
open scoped Interval
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 750000

/-- Actual centered time derivative pointwise estimate. The centering
cost is exactly the first row C(J+1)L² B^d; both physical orientations
have the same positive derivative shell majorant. -/
theorem mid_centered_impulse_domination {α T : ℝ} {f : ℝ→Phase→ℝ} {Φ : ℝ→ℝ→Phase→Phase}
    (hα : IsRieszExponent α) (hα2 : α≤2) (hbase : BaseProfile α T f) (hframe : IsVlasovFrame α T f Φ)
    {χ : ℝ→ℝ} (hχ : SmoothCutoff χ) :
    ∃ C : ℝ,0≤C ∧ ∀ s∈Icc 0 T,∀ L : ℝ,0<L→L≤1→
      ∀ c B ν d : ℝ,0<c→c≤B→B≤L→0<ν→ν≤1→0≤d→d≤2-α→
      ∀ w : ℝ→ℝ,Measurable w→(∀ u∈Icc 0 L,|w u|≤1)→∀ p z : Phase,
      let D (p z : Phase) := ‖fderiv ℝ (fun a : Pos=>∫ u in (0:ℝ)..L,w u • centredKernel α f χ B c ν Φ (s+u) s (p.1,a) z) p.2‖
      let M := C*(midSpatialDerivativeSum α Φ s L B c p z+ν⁻¹*midDerivativeVelocitySum α Φ s L B c p z+
        (shellJ B c+1 : ℕ)*L^2*B^d)
      D p z≤M ∧ D z p≤M := by
  obtain ⟨C,hC,H⟩ := mid_weighted_impulse_domination hα.1 hbase hframe hχ
  obtain ⟨K,hK,HK⟩ := mid_actual_raw_derivative_rows hα.1 hα2 hbase hframe hχ
  obtain ⟨Csup,hCs,HS⟩ := mid_raw_derivative_uniform hα.1 hbase hframe hχ
  refine ⟨C+2*K,by positivity,?_⟩
  intro s hs L hL hL1 c B ν d hc hcB hBL hν hν1 hd hdα w hw hwb p z D M
  have hs' : s∈profileTimeInterval T := ⟨hs.1,by linarith [hs.2]⟩
  let μ := vlasovMeasure f s
  let τ := volume.restrict (Ioc (0:ℝ) L)
  haveI : IsFiniteMeasure τ := ⟨by simp [τ]⟩
  let F (u : ℝ) (p z : Phase) := midRawDerivNorm α χ B c ν Φ (s+u) s p z
  let S := midSpatialDerivativeSum α Φ s L B c p z+ν⁻¹*midDerivativeVelocitySum α Φ s L B c p z
  let R := (shellJ B c+1 : ℕ)*L^2*B^d
  let W := 2*K*(shellJ B c+1 : ℕ)*L*B^d
  have hB : 0<B := hc.trans_le hcB
  have hR : 0≤R := by unfold R; positivity
  have hW : 0≤W := by unfold W; positivity
  have hFm (p z : Phase) : Integrable (fun u=>F u p z) τ := by
    have hm := mid_raw_derivative_clamped_measurable hα.1 hframe hχ hs hL.le hL1 hc hcB hν
    have hmap : Measurable (fun u : ℝ=>(u,p,z)) := measurable_id.prodMk measurable_const
    have hm' : Measurable ((fun q : ℝ×Phase×Phase=>fderiv ℝ (fun a : Pos=>rawKernel α χ B c ν Φ (s+clamp01 L q.1) s (q.2.1.1,a) q.2.2) q.2.1.2) ∘ (fun u : ℝ=>(u,p,z))) := hm.comp hmap
    let G (u : ℝ) := F (clamp01 L u) p z
    have hGm : Measurable G := hm'.norm
    have hG : Integrable G τ := (integrable_const (Csup*(c^(-(1+α))+ν⁻¹*c^(-α)))).mono' hGm.aestronglyMeasurable
      (ae_of_all _ fun u=>by
        have ht := clamp01_mem hL.le u
        have hn : 0≤G u := norm_nonneg _
        rw [Real.norm_eq_abs,abs_of_nonneg hn]
        exact HS s hs' (clamp01 L u) ht.1 (ht.2.trans hL1) (by linarith [hs.2,ht.2]) c B ν hc hcB hν p.1 p.2 z)
    refine hG.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    unfold G
    rw [clamp01_eq_of_mem_Ioc hu]
  have hrow (u : ℝ) (hu : u∈Ioc 0 L) (p : Phase) : (∫ y,F u p y ∂μ)≤W := by
    refine (HK s hs u hu.1.le (hu.2.trans hL1) c B ν d hc hcB (hBL.trans hL1) hν hd hdα p).2.2.1.trans ?_
    have hν2 : ν^2≤1 := by nlinarith
    have he : B^(1+d)=B*B^d := by rw [Real.rpow_add hB,Real.rpow_one]
    rw [he]
    have h1 := mul_le_mul_of_nonneg_right hu.2 (Real.rpow_nonneg hB.le d)
    have h2 : ν^2*(B*B^d)≤L*B^d :=
      (mul_le_of_le_one_left (by positivity) hν2).trans (mul_le_mul_of_nonneg_right hBL (Real.rpow_nonneg hB.le _))
    unfold W
    exact (mul_le_mul_of_nonneg_left (add_le_add h1 h2) (by positivity : 0≤K*(shellJ B c+1 : ℕ))).trans_eq (by ring)
  have hD (p z : Phase) : D p z≤(∫ u in (0:ℝ)..L,F u p z)+2*K*R := by
    have he := (mid_actual_impulse_velocity_derivative hα.1 hbase hframe hχ hs hL hL1 hc hcB hν w hw hwb p.1 p.2 z).fderiv
    unfold D
    rw [he,intervalIntegral.integral_of_le hL.le,intervalIntegral.integral_of_le hL.le]
    refine (norm_integral_le_integral_norm _).trans ?_
    have hineq : ∀ᵐ u ∂τ,‖w u • fderiv ℝ (fun a : Pos=>centredKernel α f χ B c ν Φ (s+u) s (p.1,a) z) p.2‖≤F u p z+W := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
      rw [norm_smul,Real.norm_eq_abs]
      refine (mul_le_of_le_one_left (norm_nonneg _) (hwb u ⟨hu.1.le,hu.2⟩)).trans ?_
      rw [(mid_actual_centered_derivative hα.1 hbase hframe hχ hs hu.1.le (hu.2.trans hL1) hc hcB hν p.1 p.2 z).fderiv]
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
    (hD z p).trans ((add_le_add H2 le_rfl).trans hfinal)⟩

end RieszChaos.ProofsB
