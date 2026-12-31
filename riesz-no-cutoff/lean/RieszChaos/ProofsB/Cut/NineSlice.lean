module
public import RieszChaos.ProofsB.Cut.DiscardSliceCentring

public import RieszChaos.ProofsB.Mid.MidProjectionIBP
public import RieszChaos.Proofs.BeApplyIBP

@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos RieszChaos.Proofs MeasureTheory Set
open scoped InnerProduct InnerProductSpace
set_option backward.isDefEq.respectTransparency false

structure cut_nine_slice (f : ℝ → Phase → ℝ) (s K : ℝ) : Prop where
  prob : IsProbabilityMeasure (vlasovMeasure f s)
  cd : ContDiff ℝ 2 (f s)
  pos : ∀ z, 0 < f s z
  meas : Measurable (velocityScore f s)
  nonneg : 0 ≤ K
  bound : ∀ z, ‖velocityScore f s z‖ ≤ K

variable {f : ℝ → Phase → ℝ} {s K : ℝ}

set_option maxHeartbeats 750000 in
theorem cut_nine_integrable (L : cut_nine_slice f s K) (g : Phase → ℝ) :
    Integrable g (vlasovMeasure f s) ↔ Integrable (fun z => f s z • g z) (volume : Measure Phase) := by
  unfold vlasovMeasure
  rw [integrable_withDensity_iff_integrable_smul' L.cd.continuous.measurable.ennreal_ofReal
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp_rw [ENNReal.toReal_ofReal (L.pos _).le]

set_option maxHeartbeats 750000 in
theorem cut_nine_integral (L : cut_nine_slice f s K) (g : Phase → ℝ) :
    ∫ z, g z ∂vlasovMeasure f s = ∫ z, f s z • g z ∂(volume : Measure Phase) := by
  unfold vlasovMeasure
  rw [integral_withDensity_eq_integral_toReal_smul L.cd.continuous.measurable.ennreal_ofReal
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) g]
  simp_rw [ENNReal.toReal_ofReal (L.pos _).le]

set_option maxHeartbeats 750000 in
theorem cut_nine_velocity_slice_ibp (L : cut_nine_slice f s K)
    (p U : Phase→ℝ) (e : Pos)
    (hp : ∀ x : Pos,Differentiable ℝ (fun v : Pos=>p (x,v)))
    (hU : ∀ x : Pos,Differentiable ℝ (fun v : Pos=>U (x,v)))
    (h1 : Integrable (fun z : Phase=>U z*fderiv ℝ (fun v : Pos=>p (z.1,v)) z.2 e) (vlasovMeasure f s))
    (h2 : Integrable (fun z : Phase=>p z*(⟪velocityScore f s z,e⟫_ℝ * U z+fderiv ℝ (fun v : Pos=>U (z.1,v)) z.2 e)) (vlasovMeasure f s))
    (h3 : Integrable (fun z : Phase=>U z*p z) (vlasovMeasure f s)) :
    (∫ z : Phase,U z*fderiv ℝ (fun v : Pos=>p (z.1,v)) z.2 e ∂(vlasovMeasure f s)) =
      -(∫ z : Phase,p z*(⟪velocityScore f s z,e⟫_ℝ * U z+fderiv ℝ (fun v : Pos=>U (z.1,v)) z.2 e) ∂(vlasovMeasure f s)) := by
  let A (z : Phase) := f s z*U z*fderiv ℝ (fun v : Pos=>p (z.1,v)) z.2 e
  let B (z : Phase) := p z*fderiv ℝ (fun v : Pos=>f s (z.1,v)*U (z.1,v)) z.2 e
  let C (z : Phase) := f s z*U z*p z
  have hf : Differentiable ℝ (f s) := L.cd.differentiable (by simp)
  have hfs (x : Pos) : Differentiable ℝ (fun v : Pos=>f s (x,v)) := hf.comp ((differentiable_const x).prodMk differentiable_id)
  have hB (z : Phase) : B z=f s z*(p z*(⟪velocityScore f s z,e⟫_ℝ * U z+fderiv ℝ (fun v : Pos=>U (z.1,v)) z.2 e)) := by
    unfold B
    have h := ((hfs z.1 z.2).hasFDerivAt.mul (hU z.1 z.2).hasFDerivAt).fderiv
    change fderiv ℝ (fun v : Pos=>f s (z.1,v)*U (z.1,v)) z.2 = _ at h
    rw [h]
    change p z*(f s z*fderiv ℝ (fun v : Pos=>U (z.1,v)) z.2 e+U z*fderiv ℝ (fun v : Pos=>f s (z.1,v)) z.2 e)=_
    rw [be_fderiv_slice hf,←cut_score_inner_of_slice L.cd L.pos]
    ring
  have hAI : Integrable A volume := by
    have H := (cut_nine_integrable L _).mp h1
    convert H using 1
    funext z
    simp [A,smul_eq_mul,mul_assoc]
  have hBI : Integrable B volume := by
    have H := (cut_nine_integrable L _).mp h2
    convert H using 1
    funext z
    rw [hB,smul_eq_mul]
  have hCI : Integrable C volume := by
    have H := (cut_nine_integrable L _).mp h3
    convert H using 1
    funext z
    simp [C,smul_eq_mul,mul_assoc]
  have hA' : Integrable A ((volume : Measure Pos).prod volume) := by rw [←Measure.volume_eq_prod]; exact hAI
  have hB' : Integrable B ((volume : Measure Pos).prod volume) := by rw [←Measure.volume_eq_prod]; exact hBI
  have hC' : Integrable C ((volume : Measure Pos).prod volume) := by rw [←Measure.volume_eq_prod]; exact hCI
  have hslices : ∀ᵐ x : Pos ∂volume, (∫ v : Pos,A (x,v))= -(∫ v : Pos,B (x,v)) := by
    filter_upwards [hA'.prod_right_ae,hB'.prod_right_ae,hC'.prod_right_ae] with x hAx hBx hCx
    have hprod : Differentiable ℝ (fun v : Pos=>f s (x,v)*U (x,v)) := (hfs x).mul (hU x)
    have HB : Integrable (fun v : Pos=>fderiv ℝ (fun v : Pos=>f s (x,v)*U (x,v)) v e*p (x,v)) volume := by
      convert hBx using 1
      funext v
      unfold B
      exact mul_comm _ _
    have H := be_slice_ibp e (fun v=>hprod v) (fun v=>hp x v) HB hAx hCx
    unfold A B
    rw [H]
    congr 1
    apply integral_congr_ae
    exact ae_of_all _ (fun _=>mul_comm _ _)
  have H : (∫ z,A z ∂volume)= -(∫ z,B z ∂volume) := by
    rw [Measure.volume_eq_prod,integral_prod _ hA',integral_prod _ hB']
    exact (integral_congr_ae hslices).trans (integral_neg _)
  rw [cut_nine_integral L,cut_nine_integral L]
  change (∫ z,f s z*(U z*fderiv ℝ (fun v : Pos=>p (z.1,v)) z.2 e)) =
    -(∫ z,f s z*(p z*(⟪velocityScore f s z,e⟫_ℝ * U z+fderiv ℝ (fun v : Pos=>U (z.1,v)) z.2 e)))
  simp_rw [←hB,←mul_assoc]
  exact H

end RieszChaos.ProofsB
