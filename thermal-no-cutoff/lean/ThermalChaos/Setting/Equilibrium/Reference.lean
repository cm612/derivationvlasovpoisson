module
public import ThermalChaos.Infra.Flow.Assembly
public import ThermalChaos.Infra.Flow.PathEvents

@[expose] public section
namespace ThermalChaos.EquilibriumProofs
open ThermalChaos MeasureTheory Set
open scoped ENNReal NNReal

theorem ed_E_lipschitz_of (g : Geometry) (s : Sign) (ρ : Position g→ℝ)
    (hU : ContDiff ℝ 2 (potential g ρ)) (B : ℝ) (hB : 0<B)
    (hbound : ∀ x, ‖fderiv ℝ (E g s ρ) x‖≤B) :
    ∃ L : NNReal,LipschitzWith L (E g s ρ) := by
  have hgrad (f : Pos→ℝ) (hf : ContDiff ℝ 2 f) : ContDiff ℝ 1 (gradient f) :=
    ((InnerProductSpace.toDual ℝ Pos).symm.toContinuousLinearEquiv.contDiff).comp (hf.fderiv_right (by norm_num))
  have hW : ContDiff ℝ 2 (W g) := (FlowProofs.fa_W_smooth g).of_le (by simp)
  have hE : ContDiff ℝ 1 (E g s ρ) := (hgrad _ hW).neg.add ((hgrad _ hU).const_smul s.val)
  exact ⟨⟨B,hB.le⟩,lipschitzWith_of_nnNorm_fderiv_le (hE.differentiable (by simp)) (fun x=>hbound x)⟩

theorem ed_reference_flow_of (g : Geometry) (s : Sign) (ρ : Position g→ℝ)
    (L : NNReal) (hL : LipschitzWith L (E g s ρ)) :
    CoulombCutoff.IsFlow (fun z : LiftPhase=>(z.2,E g s ρ z.1)) (referenceLift g s ρ) ∧
    (∀ z, ∃! γ, IsReferenceTrajectory g s ρ z γ) ∧
    Continuous (fun p : ℝ×LiftPhase=>referenceLift g s ρ p.1 p.2) ∧
    (∀ t,MeasurePreserving (referenceLift g s ρ t) (volume : Measure LiftPhase) volume) ∧
    (∀ t z,referenceLift g s ρ (-t) (referenceLift g s ρ t z)=z) := by
  let G := fun _ : ℝ=>E g s ρ
  let F := fun z : LiftPhase=>(z.2,E g s ρ z.1)
  have hLip : LipschitzWith (max 1 L) F := CoulombCutoff.lipschitzWith_vlasovField (G:=G) (fun _=>hL) 0
  obtain ⟨Φ,hΦ⟩ := CoulombCutoff.exists_flow_of_lipschitz hLip
  have htr (z : LiftPhase) : IsReferenceTrajectory g s ρ z (fun t=>Φ t z) := ⟨hΦ.zero z,hΦ.deriv z⟩
  have hu (z : LiftPhase) (γ : ℝ→LiftPhase) (hγ : IsReferenceTrajectory g s ρ z γ) :
      γ=(fun t=>Φ t z) := CoulombCutoff.ode_global_unique hLip hγ.2 (hΦ.deriv z) (hγ.1.trans (hΦ.zero z).symm)
  have he : referenceLift g s ρ=Φ := by
    funext t z
    unfold referenceLift
    have h : ∃ γ,IsReferenceTrajectory g s ρ z γ := ⟨_,htr z⟩
    rw [dif_pos h]
    exact congrFun (hu z (Classical.choose h) (Classical.choose_spec h)) t
  rw [he]
  refine ⟨hΦ,fun z=>⟨_,htr z,fun γ hγ=>hu z γ hγ⟩,
    CoulombCutoff.continuous_flow hLip hΦ,?_,CoulombCutoff.flow_neg_comp hLip hΦ⟩
  intro t
  let Ψ := fun r u z=>Φ (r-u) z
  have hΨ : CoulombCutoff.IsTimeDepFlow (CoulombCutoff.vlasovField G) Ψ := by
    refine ⟨fun u z=>by simp [Ψ,hΦ.zero],?_⟩
    intro u z r
    exact (hΦ.deriv z (r-u)).comp_sub_const r u
  simpa [Ψ] using CoulombCutoff.vlasovFlow_measurePreserving (G:=G)
    (hL.continuous.comp continuous_snd) (fun _=>hL) hΨ t 0

theorem ed_reference_exists_unique_of (g : Geometry) (s : Sign) (ρ : Position g→ℝ)
    (hLip : ∃ L : NNReal,LipschitzWith L (E g s ρ)) :
    (∀ z, ∃! γ, IsReferenceTrajectory g s ρ z γ) ∧
      Continuous (fun p : ℝ × LiftPhase => referenceLift g s ρ p.1 p.2) := by
  obtain ⟨L,hL⟩ := hLip
  exact ⟨(ed_reference_flow_of g s ρ L hL).2.1,(ed_reference_flow_of g s ρ L hL).2.2.1⟩

theorem ed_lift_invariance_of (g : Geometry) (s : Sign) (β : ℝ) (ρ : Position g→ℝ)
    (L : NNReal) (hL : LipschitzWith L (E g s ρ))
    (hreg : ContDiff ℝ 1 (canonicalRho g s β ρ))
    (hstat : ∀ z : LiftPhase, fderiv ℝ (fun w : LiftPhase => canonicalRho g s β ρ w.1 * maxwell β w.2) z (z.2, E g s ρ z.1) = 0)
    (t : ℝ) :
    (volume.withDensity (fun z : LiftPhase => ENNReal.ofReal (canonicalRho g s β ρ z.1 * maxwell β z.2))).map
        (fun z => referenceLift g s ρ t z) =
      volume.withDensity (fun z : LiftPhase => ENNReal.ofReal (canonicalRho g s β ρ z.1 * maxwell β z.2)) := by
  obtain ⟨hflow,_,hc,hmp,hinv⟩ := ed_reference_flow_of g s ρ L hL
  let f := fun z : LiftPhase=>canonicalRho g s β ρ z.1*maxwell β z.2
  have hmax : ContDiff ℝ 1 (maxwell β) := by
    unfold maxwell
    exact contDiff_const.mul (((contDiff_const.mul (contDiff_norm_sq ℝ)).div_const _).exp)
  have hf : Differentiable ℝ f := ((hreg.comp contDiff_fst).mul (hmax.comp contDiff_snd)).differentiable (by simp)
  have hfconst (z : LiftPhase) (u : ℝ) : f (referenceLift g s ρ u z)=f z := by
    have hd (r : ℝ) : HasDerivAt (fun r=>f (referenceLift g s ρ r z)) 0 r := by
      have h := (hf (referenceLift g s ρ r z)).hasFDerivAt.comp_hasDerivAt r (hflow.deriv z r)
      exact (hstat _ ▸ h)
    have he := is_const_of_deriv_eq_zero (fun r=>(hd r).differentiableAt) (fun r=>(hd r).deriv) u 0
    simpa only [hflow.zero] using he
  have hct (r : ℝ) : Continuous (referenceLift g s ρ r) := hc.comp (continuous_const.prodMk continuous_id)
  let e : Homeomorph LiftPhase LiftPhase :=
    { toFun := referenceLift g s ρ t
      invFun := referenceLift g s ρ (-t)
      left_inv := hinv t
      right_inv := fun z=>by simpa only [neg_neg] using hinv (-t) z
      continuous_toFun := hct t
      continuous_invFun := hct (-t) }
  have hm : MeasurableEmbedding (referenceLift g s ρ t) := e.toMeasurableEquiv.measurableEmbedding
  rw [CoulombCutoff.map_withDensity_of_measurePreserving (hmp t) hm (hinv t)]
  congr 1
  funext z
  exact congrArg ENNReal.ofReal (hfconst z (-t))

end ThermalChaos.EquilibriumProofs
