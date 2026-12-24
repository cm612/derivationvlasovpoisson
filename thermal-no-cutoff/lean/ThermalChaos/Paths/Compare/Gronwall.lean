module
public import ThermalChaos.Paths.Compare.GronwallAux
public import ThermalChaos.Paths.Force.ReferenceLipschitz
public import ThermalChaos.Setting.Equilibrium.Reference

@[expose] public section
namespace ThermalChaos.PathsProofs
open ThermalChaos MeasureTheory Set
open scoped ENNReal NNReal

theorem gw_lift_bound (g : Geometry) (hg : ValidGeometry g) (s : Sign) (β Cρ T : ℝ)
    (hβ : 0<β) (hCρ : 0<Cρ) (hT : 0<T) :
    ∃ B : ℝ,0<B ∧ ∀ ρ : Position g→ℝ,Equilibrium g s β Cρ ρ→∀ N : ℕ,2≤N→
      ∀ Z : Config g N,survives g s T Z→∀ i : Fin N,∀ t∈Icc 0 T,
        ‖liveLift g s t Z i-referenceLift g s ρ t (lift g (Z i))‖≤B*forcingError g s ρ T Z i := by
  obtain ⟨L,hL,h⟩ := E_periodic_lipschitz g hg s β Cρ hβ hCρ
  refine ⟨Real.exp ((1+L)*T),Real.exp_pos _,?_⟩
  intro ρ hρ N hN Z hs i
  have hLip : LipschitzWith (⟨L,hL.le⟩ : NNReal) (E g s ρ) := by
    apply lipschitzWith_iff_dist_le_mul.mpr
    intro x y
    rw [dist_eq_norm,dist_eq_norm]
    exact (h ρ hρ).1 x y
  obtain ⟨hflow,_,hc,_,_⟩ := EquilibriumProofs.ed_reference_flow_of g s ρ (⟨L,hL.le⟩ : NNReal) hLip
  let X := fun t=>liveLift g s t Z i
  let R := fun t=>referenceLift g s ρ t (lift g (Z i))
  let f := fun t=>X t-R t
  let df := fun t=>((X t).2-(R t).2,particleAcceleration g s (liveLift g s t Z) i-E g s ρ (R t).1)
  let w := fun t=>‖particleAcceleration g s (liveLift g s t Z) i-E g s ρ (X t).1‖
  have hγ := FlowProofs.fb_trajectory_restrict g hg s N Z T hT hs
  have hXc : ContinuousOn X (Icc 0 T) := (continuous_apply i).comp_continuousOn hγ.2.2.1
  have hRc : Continuous R := hc.comp (continuous_id.prodMk continuous_const)
  have hf : ContinuousOn f (Icc 0 T) := hXc.sub hRc.continuousOn
  have hdf : ContinuousOn df (Icc 0 T) := (hXc.snd.sub hRc.continuousOn.snd).prodMk
    ((live_acc_continuous g hg s N T hT Z hs i).sub (hLip.continuous.comp_continuousOn hRc.continuousOn.fst))
  have hw : ContinuousOn w (Icc 0 T) := forcing_continuous g hg s Cρ hCρ ρ hρ.density N T hT Z hs i
  have hf0 : f 0=0 := by
    unfold f X R
    rw [hflow.zero,show liveLift g s 0 Z i=lift g (Z i) from congrFun hγ.2.1 i,sub_self]
  have hd (t : ℝ) (ht : t∈Icc 0 T) : HasDerivWithinAt f (df t) (Icc 0 T) t := by
    have h1 := hasDerivWithinAt_pi.mp (hγ.2.2.2 t ht).2 i
    have h2 := (hflow.deriv (lift g (Z i)) t).hasDerivWithinAt (s:=Icc 0 T)
    exact h1.sub h2
  have hb (t : ℝ) (ht : t∈Icc 0 T) : ‖df t‖≤(1+L)*‖f t‖+w t := by
    change max ‖(X t).2-(R t).2‖ ‖particleAcceleration g s (liveLift g s t Z) i-E g s ρ (R t).1‖≤_
    have hpos : ‖(X t).1-(R t).1‖≤‖f t‖ := le_max_left _ _
    have hvel : ‖(X t).2-(R t).2‖≤‖f t‖ := le_max_right _ _
    have hw0 : 0≤w t := norm_nonneg _
    apply max_le
    · exact hvel.trans (by nlinarith [mul_nonneg hL.le (norm_nonneg (f t))])
    · calc
        _≤w t+‖E g s ρ (X t).1-E g s ρ (R t).1‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
        _≤w t+L*‖(X t).1-(R t).1‖ := add_le_add le_rfl ((h ρ hρ).1 _ _)
        _≤_ := by nlinarith [mul_le_mul_of_nonneg_left hpos hL.le,norm_nonneg (f t)]
  exact accumulated_gronwall T (1+L) hT (by positivity) f df w hf hdf hw hf0 hd (fun _ _=>norm_nonneg _) hb

theorem gw_phase_le_lift (g : Geometry) (x y : LiftPhase) :
    phaseDistance g (project g x) (project g y)≤2*‖x-y‖ := by
  unfold phaseDistance project
  simp only
  rw [GreenProofs.gf_periodic]
  have hd := (GreenProofs.geometry_facts_proof).2.2.2.2.2.2.2.1 g x.1 y.1 |>.2.1
  have h1 : ‖x.1-y.1‖≤‖x-y‖ := le_max_left _ _
  have h2 : ‖x.2-y.2‖≤‖x-y‖ := le_max_right _ _
  linarith

theorem gw_phase_bound (g : Geometry) (hg : ValidGeometry g) (s : Sign) (β Cρ T : ℝ) (hβ : 0 < β)
    (hCρ : 0 < Cρ) (hT : 0 < T) :
    ∃ C : ℝ, 0 < C ∧ ∀ ρ : Position g → ℝ, Equilibrium g s β Cρ ρ → ∀ N : ℕ, 2 ≤ N →
      ∀ Z : Config g N, survives g s T Z → ∀ i : Fin N,
        sSup {r | ∃ t ∈ Icc 0 T, r = phaseDistance g (liveFlow g s t Z i) (referenceFlow g s ρ t (Z i))} ≤
          C * forcingError g s ρ T Z i := by
  obtain ⟨B,hB,hb⟩ := gw_lift_bound g hg s β Cρ T hβ hCρ hT
  refine ⟨2*B,by positivity,?_⟩
  intro ρ hρ N hN Z hs i
  apply csSup_le
  · exact ⟨_,0,⟨le_rfl,hT.le⟩,rfl⟩
  · rintro r ⟨t,ht,rfl⟩
    exact (gw_phase_le_lift g _ _).trans (by nlinarith [hb ρ hρ N hN Z hs i t ht])

theorem gw_second_term (g : Geometry) (hg : ValidGeometry g) (s : Sign) (β Cρ T : ℝ) (hβ : 0 < β)
    (hCρ : 0 < Cρ) (hT : 0 < T) :
    ∃ C : ℝ, 0 < C ∧ ∀ ρ : Position g → ℝ, Equilibrium g s β Cρ ρ → ∀ N : ℕ, 2 ≤ N →
      ∀ Z : Config g N, survives g s T Z → ∀ i : Fin N,
        ∫ t in Icc 0 T, ‖particleAcceleration g s (liveLift g s t Z) i -
          E g s ρ (referenceFlow g s ρ t (Z i)).1.val‖ ≤ C * forcingError g s ρ T Z i := by
  obtain ⟨B,hB,hb⟩ := gw_lift_bound g hg s β Cρ T hβ hCρ hT
  obtain ⟨L,hL,h⟩ := E_periodic_lipschitz g hg s β Cρ hβ hCρ
  refine ⟨1+L*B*T,by positivity,?_⟩
  intro ρ hρ N hN Z hs i
  let R := fun t=>referenceLift g s ρ t (lift g (Z i))
  let f := fun t=>‖particleAcceleration g s (liveLift g s t Z) i-E g s ρ (R t).1‖
  let w := fun t=>‖particleAcceleration g s (liveLift g s t Z) i-E g s ρ (liveLift g s t Z i).1‖
  let F := forcingError g s ρ T Z i
  have he (t : ℝ) : E g s ρ (referenceFlow g s ρ t (Z i)).1.val=E g s ρ (R t).1 :=
    motion_E_wrap g s ρ _
  have hLip : LipschitzWith (⟨L,hL.le⟩ : NNReal) (E g s ρ) := by
    apply lipschitzWith_iff_dist_le_mul.mpr
    intro x y
    rw [dist_eq_norm,dist_eq_norm]
    exact (h ρ hρ).1 x y
  have hRc : Continuous R := (EquilibriumProofs.ed_reference_flow_of g s ρ (⟨L,hL.le⟩ : NNReal) hLip).2.2.1.comp
    (continuous_id.prodMk continuous_const)
  have hf : ContinuousOn f (Icc 0 T) := ((live_acc_continuous g hg s N T hT Z hs i).sub
    ((hLip.continuous.comp hRc.fst).continuousOn)).norm
  have hw : ContinuousOn w (Icc 0 T) := forcing_continuous g hg s Cρ hCρ ρ hρ.density N T hT Z hs i
  have hwI : Integrable w (volume.restrict (Icc 0 T)) := hw.integrableOn_compact isCompact_Icc
  simp_rw [he]
  change (∫ t in Icc 0 T,f t)≤(1+L*B*T)*F
  calc
    _≤∫ t in Icc 0 T,w t+L*(B*F) := by
      apply setIntegral_mono_on (hf.integrableOn_compact isCompact_Icc) (hwI.add (integrable_const _)) measurableSet_Icc
      intro t ht
      calc
        _≤w t+‖E g s ρ (liveLift g s t Z i).1-E g s ρ (R t).1‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
        _≤w t+L*‖(liveLift g s t Z i).1-(R t).1‖ := add_le_add le_rfl ((h ρ hρ).1 _ _)
        _≤_ := by
          have hD : ‖(liveLift g s t Z i).1-(R t).1‖≤‖liveLift g s t Z i-R t‖ := le_max_left _ _
          exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (hD.trans (hb ρ hρ N hN Z hs i t ht)) hL.le)
    _=_ := by
      rw [integral_add hwI (integrable_const _),setIntegral_const,Measure.real,Real.volume_Icc,sub_zero,ENNReal.toReal_ofReal hT.le,smul_eq_mul]
      change F+T*(L*(B*F))=_
      ring

theorem gronwall_comparison_proof (g : Geometry) (hg : ValidGeometry g) (s : Sign) (β Cρ T : ℝ)
    (hβ : 0 < β) (hCρ : 0 < Cρ) (hT : 0 < T) :
    ∃ C : ℝ, 0 < C ∧ ∀ ρ : Position g → ℝ, Equilibrium g s β Cρ ρ → ∀ N : ℕ, 2 ≤ N →
      ∀ Z : Config g N, survives g s T Z →
        pathError g s ρ T Z ≤ C * (q N * ∑ i, forcingError g s ρ T Z i) := by
  obtain ⟨C₁,hC₁,h1⟩ := gw_phase_bound g hg s β Cρ T hβ hCρ hT
  obtain ⟨C₂,hC₂,h2⟩ := gw_second_term g hg s β Cρ T hβ hCρ hT
  refine ⟨C₁+C₂,by positivity,?_⟩
  intro ρ hρ N hN Z hs
  unfold pathError
  have hq : 0≤q N := by unfold q;positivity
  calc
    _≤q N*∑ i : Fin N,(C₁+C₂)*forcingError g s ρ T Z i := by
      apply mul_le_mul_of_nonneg_left _ hq
      apply Finset.sum_le_sum
      intro i hi
      have hP := h1 ρ hρ N hN Z hs i
      have hQ := h2 ρ hρ N hN Z hs i
      linarith
    _=_ := by rw [←Finset.mul_sum];ring

end ThermalChaos.PathsProofs
