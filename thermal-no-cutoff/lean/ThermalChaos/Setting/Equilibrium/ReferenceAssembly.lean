module
public import ThermalChaos.Setting.Equilibrium.ReferenceDescent

@[expose] public section
namespace ThermalChaos.EquilibriumProofs
open ThermalChaos MeasureTheory Set
open scoped ENNReal NNReal

theorem ed_canonical_wrap (g : Geometry) (s : Sign) (β : ℝ) (ρ : Position g→ℝ) (x : Pos) :
    canonicalRho g s β ρ (wrap g x).val=canonicalRho g s β ρ x := by
  cases g with
  | trap w => rfl
  | torus =>
    let k := wrapVec x-x
    have hk : k∈lattice := FlowProofs.fc_wrap_shift x
    have he : (wrap .torus x).val=x+k := by change wrapVec x=x+k;unfold k;abel
    unfold canonicalRho thermalShape
    rw [he,ed_potential_periodic ρ x k hk]
    rfl

theorem ed_density_const (g : Geometry) (s : Sign) (β : ℝ) (ρ : Position g→ℝ)
    (L : NNReal) (hL : LipschitzWith L (E g s ρ))
    (hreg : ContDiff ℝ 1 (canonicalRho g s β ρ))
    (hstat : ∀ z : LiftPhase, fderiv ℝ (fun w : LiftPhase => canonicalRho g s β ρ w.1 * maxwell β w.2) z (z.2, E g s ρ z.1) = 0)
    (t : ℝ) (z : Phase g) :
    canonicalRho g s β ρ (referenceFlow g s ρ t z).1.val*maxwell β (referenceFlow g s ρ t z).2 =
      canonicalRho g s β ρ z.1.val*maxwell β z.2 := by
  have hflow := (ed_reference_flow_of g s ρ L hL).1
  let f := fun z : LiftPhase=>canonicalRho g s β ρ z.1*maxwell β z.2
  have hmax : ContDiff ℝ 1 (maxwell β) := by
    unfold maxwell
    exact contDiff_const.mul (((contDiff_const.mul (contDiff_norm_sq ℝ)).div_const _).exp)
  have hf : Differentiable ℝ f := ((hreg.comp contDiff_fst).mul (hmax.comp contDiff_snd)).differentiable (by simp)
  let Z := lift g z
  have hd (r : ℝ) : HasDerivAt (fun r=>f (referenceLift g s ρ r Z)) 0 r := by
    have h := (hf (referenceLift g s ρ r Z)).hasFDerivAt.comp_hasDerivAt r (hflow.deriv Z r)
    exact hstat _ ▸ h
  have he := is_const_of_deriv_eq_zero (fun r=>(hd r).differentiableAt) (fun r=>(hd r).deriv) t 0
  rw [hflow.zero] at he
  change canonicalRho g s β ρ (wrap g (referenceLift g s ρ t Z).1).val*maxwell β (referenceLift g s ρ t Z).2=f Z
  rw [ed_canonical_wrap]
  exact he

theorem ed_phase_density (g : Geometry) (hg : ValidGeometry g) (s : Sign) (β Cρ : ℝ)
    (hCρ : 0<Cρ) (ρ : Position g→ℝ) (heq : Equilibrium g s β Cρ ρ) :
    phaseLaw g β ρ=(phaseMeasure g).withDensity (fun z=>ENNReal.ofReal (canonicalRho g s β ρ z.1.val*maxwell β z.2)) := by
  letI : SigmaFinite (positionMeasure g) := by unfold positionMeasure;infer_instance
  letI : SigmaFinite (phaseMeasure g) := by unfold phaseMeasure;infer_instance
  have hρ := heq.density
  have hc := FlowProofs.fe_canonical_meas g hg s β Cρ hCρ ρ hρ
  have hphase : ∀ᵐ z ∂phaseMeasure g, ρ z.1=canonicalRho g s β ρ z.1.val := by
    change ∀ᵐ z ∂(positionMeasure g).prod volume,ρ z.1=canonicalRho g s β ρ z.1.val
    have hm : MeasurableSet {z : Phase g | ρ z.1=canonicalRho g s β ρ z.1.val} :=
      measurableSet_eq_fun (hρ.1.comp measurable_fst) (hc.comp (measurable_subtype_coe.comp measurable_fst))
    apply (Measure.ae_prod_iff_ae_ae hm).mpr
    filter_upwards [heq.gibbs] with x hx
    exact ae_of_all _ fun _=>hx
  unfold phaseLaw
  apply withDensity_congr_ae
  filter_upwards [hphase] with z hz
  unfold thermalDensity
  rw [hz]

theorem ed_descent_of (g : Geometry) (hg : ValidGeometry g) (s : Sign) (β Cρ : ℝ)
    (hCρ : 0<Cρ) (ρ : Position g→ℝ) (heq : Equilibrium g s β Cρ ρ)
    (L : NNReal) (hL : LipschitzWith L (E g s ρ))
    (hreg : ContDiff ℝ 1 (canonicalRho g s β ρ))
    (hstat : ∀ z : LiftPhase, fderiv ℝ (fun w : LiftPhase => canonicalRho g s β ρ w.1 * maxwell β w.2) z (z.2, E g s ρ z.1) = 0)
    (t : ℝ) :
    Measurable (referenceFlow g s ρ t) ∧ MeasurePreserving (referenceFlow g s ρ t) (phaseLaw g β ρ) (phaseLaw g β ρ) := by
  have hmp := ed_phase_volume g s ρ L hL t
  have hm := hmp.measurable
  have hmi := (ed_phase_volume g s ρ L hL (-t)).measurable
  let F := referenceFlow g s ρ t
  let S := referenceFlow g s ρ (-t)
  have hSF : Function.LeftInverse S F := ed_reference_inverse g s ρ L hL t
  have hFS : Function.RightInverse S F := fun z=>by simpa only [neg_neg] using ed_reference_inverse g s ρ L hL (-t) z
  let e : MeasurableEquiv (Phase g) (Phase g) :=
    { toFun:=F,invFun:=S,left_inv:=hSF,right_inv:=hFS,measurable_toFun:=hm,measurable_invFun:=hmi }
  have hE : MeasurableEmbedding F := e.measurableEmbedding
  refine ⟨hm,⟨hm,?_⟩⟩
  rw [ed_phase_density g hg s β Cρ hCρ ρ heq]
  rw [CoulombCutoff.map_withDensity_of_measurePreserving hmp hE hSF]
  congr 1
  funext z
  exact congrArg ENNReal.ofReal (ed_density_const g s β ρ L hL hreg hstat (-t) z)

theorem referenceFlow_facts_of (g : Geometry) (hg : ValidGeometry g) (s : Sign)
    (β C : ℝ) (hβ : 0<β) (hC : 0<C) (ρ : Position g→ℝ) (heq : Equilibrium g s β C ρ)
    (hU : ContDiff ℝ 2 (potential g ρ)) (B : ℝ) (hB : 0<B)
    (hbound : ∀ x,‖fderiv ℝ (E g s ρ) x‖≤B)
    (hreg : ContDiff ℝ 1 (canonicalRho g s β ρ))
    (hstat : ∀ z : LiftPhase, fderiv ℝ (fun w : LiftPhase => canonicalRho g s β ρ w.1 * maxwell β w.2) z (z.2, E g s ρ z.1) = 0) :
    (∀ z, ∃! γ, IsReferenceTrajectory g s ρ z γ) ∧
    Continuous (fun p : ℝ × LiftPhase => referenceLift g s ρ p.1 p.2) ∧
    (∀ t, Measurable (referenceFlow g s ρ t) ∧
      MeasurePreserving (referenceFlow g s ρ t) (phaseLaw g β ρ) (phaseLaw g β ρ)) := by
  obtain ⟨L,hL⟩ := ed_E_lipschitz_of g s ρ hU B hB hbound
  obtain ⟨huniq,hcont⟩ := ed_reference_exists_unique_of g s ρ ⟨L,hL⟩
  exact ⟨huniq,hcont,ed_descent_of g hg s β C hC ρ heq L hL hreg hstat⟩

end ThermalChaos.EquilibriumProofs
