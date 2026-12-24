module
public import ThermalChaos.Paths.Compare.Gronwall
public import ThermalChaos.Stop.Shared.Path

@[expose] public section
namespace ThermalChaos.PathsProofs
open ThermalChaos MeasureTheory Set
open scoped ENNReal NNReal

theorem double_integral_bounds (T : ℝ) (hT : 0<T) (δ η a : ℝ→Pos)
    (hδ : ContinuousOn δ (Icc 0 T)) (hη : ContinuousOn η (Icc 0 T)) (ha : ContinuousOn a (Icc 0 T))
    (hδ0 : δ 0=0) (hη0 : η 0=0)
    (hd : ∀ t∈Ioo 0 T,HasDerivAt δ (η t) t) (hv : ∀ t∈Ioo 0 T,HasDerivAt η (a t) t) :
    ∀ t∈Icc 0 T,‖η t‖≤∫ u in Icc 0 T,‖a u‖ ∧
      ‖δ t‖≤t*(∫ u in Icc 0 T,‖a u‖) := by
  let F := ∫ u in Icc 0 T,‖a u‖
  have hF : 0≤F := integral_nonneg (fun u=>norm_nonneg _)
  have hb (t : ℝ) (ht : t∈Icc 0 T) : ‖η t‖≤F := by
    have hsub : Icc 0 t⊆Icc 0 T := Icc_subset_Icc le_rfl ht.2
    have hsub' : Ioo 0 t⊆Ioo 0 T := fun x hx=>⟨hx.1,hx.2.trans_le ht.2⟩
    have h := StopProofs.ftc_norm_bound ht.1 (hη.mono hsub) (fun x hx=>hv x (hsub' hx)) (ha.mono hsub)
    rw [hη0,sub_zero] at h
    apply h.trans
    exact setIntegral_mono_set (ha.norm.integrableOn_compact isCompact_Icc) (ae_of_all _ fun _=>norm_nonneg _)
      (Filter.Eventually.of_forall hsub)
  intro t ht
  refine ⟨hb t ht,?_⟩
  have hsub : Icc 0 t⊆Icc 0 T := Icc_subset_Icc le_rfl ht.2
  have hsub' : Ioo 0 t⊆Ioo 0 T := fun x hx=>⟨hx.1,hx.2.trans_le ht.2⟩
  have h := StopProofs.ftc_norm_bound ht.1 (hδ.mono hsub) (fun x hx=>hd x (hsub' hx)) (hη.mono hsub)
  rw [hδ0,sub_zero] at h
  calc
    _≤∫ u in Icc 0 t,‖η u‖ := h
    _≤∫ _u in Icc 0 t,F := setIntegral_mono_on ((hη.mono hsub).norm.integrableOn_compact isCompact_Icc)
      (integrable_const _) measurableSet_Icc (fun u hu=>hb u (hsub hu))
    _=_ := by rw [setIntegral_const,Measure.real,Real.volume_Icc,sub_zero,ENNReal.toReal_ofReal ht.1,smul_eq_mul]

theorem live_ref_double_bound (g : Geometry) (hg : ValidGeometry g) (s : Sign) (β Cρ : ℝ)
    (hβ : 0<β) (hCρ : 0<Cρ) (ρ : Position g→ℝ) (heq : Equilibrium g s β Cρ ρ)
    (N : ℕ) (T : ℝ) (hT : 0<T) (Z : Config g N) (hs : survives g s T Z) (i : Fin N) :
    let R := fun t=>referenceLift g s ρ t (lift g (Z i))
    let F := ∫ t in Icc 0 T,‖particleAcceleration g s (liveLift g s t Z) i-E g s ρ (referenceFlow g s ρ t (Z i)).1.val‖
    ∀ t∈Icc 0 T,‖(liveLift g s t Z i).2-(R t).2‖≤F ∧
      ‖(liveLift g s t Z i).1-(R t).1‖≤t*F := by
  obtain ⟨L,hL,h⟩ := E_periodic_lipschitz g hg s β Cρ hβ hCρ
  have hLip : LipschitzWith (⟨L,hL.le⟩ : NNReal) (E g s ρ) := by
    apply lipschitzWith_iff_dist_le_mul.mpr
    intro x y
    rw [dist_eq_norm,dist_eq_norm]
    exact (h ρ heq).1 x y
  obtain ⟨hflow,_,hc,_,_⟩ := EquilibriumProofs.ed_reference_flow_of g s ρ _ hLip
  let X := fun t=>liveLift g s t Z i
  let R := fun t=>referenceLift g s ρ t (lift g (Z i))
  let δ := fun t=>(X t).1-(R t).1
  let η := fun t=>(X t).2-(R t).2
  let a := fun t=>particleAcceleration g s (liveLift g s t Z) i-E g s ρ (R t).1
  have hγ := FlowProofs.fb_trajectory_restrict g hg s N Z T hT hs
  have hXc : ContinuousOn X (Icc 0 T) := (continuous_apply i).comp_continuousOn hγ.2.2.1
  have hRc : Continuous R := hc.comp (continuous_id.prodMk continuous_const)
  have hδ : ContinuousOn δ (Icc 0 T) := hXc.fst.sub hRc.continuousOn.fst
  have hη : ContinuousOn η (Icc 0 T) := hXc.snd.sub hRc.continuousOn.snd
  have ha : ContinuousOn a (Icc 0 T) := (live_acc_continuous g hg s N T hT Z hs i).sub (hLip.continuous.comp_continuousOn hRc.continuousOn.fst)
  have hXR : X 0=R 0 := by unfold X R;rw [hflow.zero];exact congrFun hγ.2.1 i
  have hδ0 : δ 0=0 := by unfold δ;rw [hXR,sub_self]
  have hη0 : η 0=0 := by unfold η;rw [hXR,sub_self]
  have hder (t : ℝ) (ht : t∈Ioo 0 T) : HasDerivAt X ((X t).2,particleAcceleration g s (liveLift g s t Z) i) t := by
    exact (hasDerivWithinAt_pi.mp (hγ.2.2.2 t ⟨ht.1.le,ht.2.le⟩).2 i).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  have hd (t : ℝ) (ht : t∈Ioo 0 T) : HasDerivAt δ (η t) t := by
    have h1 : HasDerivAt (fun u=>(X u).1) (X t).2 t := (hder t ht).fst
    have h2 : HasDerivAt (fun u=>(R u).1) (R t).2 t := (hflow.deriv (lift g (Z i)) t).fst
    exact h1.sub h2
  have hv (t : ℝ) (ht : t∈Ioo 0 T) : HasDerivAt η (a t) t := by
    have h1 : HasDerivAt (fun u=>(X u).2) (particleAcceleration g s (liveLift g s t Z) i) t := (hder t ht).snd
    have h2 : HasDerivAt (fun u=>(R u).2) (E g s ρ (R t).1) t := (hflow.deriv (lift g (Z i)) t).snd
    exact h1.sub h2
  have hh := double_integral_bounds T hT δ η a hδ hη ha hδ0 hη0 hd hv
  have he (t : ℝ) : E g s ρ (referenceFlow g s ρ t (Z i)).1.val=E g s ρ (R t).1 := motion_E_wrap g s ρ _
  dsimp only
  simp_rw [he]
  exact hh

theorem force_double_integration_proof (g : Geometry) (hg : ValidGeometry g) (s : Sign) (β Cρ : ℝ)
    (hβ : 0 < β) (hCρ : 0 < Cρ) (ρ : Position g → ℝ) (heq : Equilibrium g s β Cρ ρ)
    (Lip : ℝ) (hLip : ∀ x y : Pos, ‖E g s ρ x - E g s ρ y‖ ≤ Lip * ‖x - y‖)
    (N : ℕ) (hN : 2 ≤ N) (T : ℝ) (hT : 0 < T) (Z : Config g N) (hs : survives g s T Z) :
    (∫ t in Icc 0 T, Yforce g ρ 0 (configPos (liveFlow g s t Z))) ≤
      (1 + T^2 * Lip / 2) * (q N * ∑ i,
        ∫ t in Icc 0 T, ‖particleAcceleration g s (liveLift g s t Z) i -
          E g s ρ (referenceFlow g s ρ t (Z i)).1.val‖) := by
  have hL : 0≤Lip := by
    have h := hLip 0 (EuclideanSpace.single (0 : Fin 3) (1:ℝ))
    have hn : ‖(0:Pos)-EuclideanSpace.single (0 : Fin 3) (1:ℝ)‖=1 := by simp
    rw [hn,mul_one] at h
    exact (norm_nonneg _).trans h
  have hLip' : LipschitzWith (⟨Lip,hL⟩ : NNReal) (E g s ρ) := by
    apply lipschitzWith_iff_dist_le_mul.mpr
    intro x y;rw [dist_eq_norm,dist_eq_norm];exact hLip x y
  have hq : 0≤q N := by unfold q;positivity
  rw [←forcing_eq_Y0_proof g hg s Cρ hCρ ρ heq.density N hN T hT Z hs]
  let F := fun i : Fin N=>∫ t in Icc 0 T,‖particleAcceleration g s (liveLift g s t Z) i-
    E g s ρ (referenceFlow g s ρ t (Z i)).1.val‖
  have hpt (i : Fin N) : forcingError g s ρ T Z i≤(1+T^2*Lip/2)*F i := by
    let R := fun t=>referenceLift g s ρ t (lift g (Z i))
    let a := fun t=>‖particleAcceleration g s (liveLift g s t Z) i-E g s ρ (R t).1‖
    let w := fun t=>‖particleAcceleration g s (liveLift g s t Z) i-E g s ρ (liveLift g s t Z i).1‖
    have he (t : ℝ) : E g s ρ (referenceFlow g s ρ t (Z i)).1.val=E g s ρ (R t).1 := motion_E_wrap g s ρ _
    have hF : (∫ t in Icc 0 T,a t)=F i := by unfold a F;simp_rw [he]
    have hRc : Continuous R := (EquilibriumProofs.ed_reference_flow_of g s ρ _ hLip').2.2.1.comp
      (continuous_id.prodMk continuous_const)
    have ha : ContinuousOn a (Icc 0 T) := ((live_acc_continuous g hg s N T hT Z hs i).sub
      ((hLip'.continuous.comp hRc.fst).continuousOn)).norm
    have hw : ContinuousOn w (Icc 0 T) := forcing_continuous g hg s Cρ hCρ ρ heq.density N T hT Z hs i
    have hI : Integrable a (volume.restrict (Icc 0 T)) := ha.integrableOn_compact isCompact_Icc
    have hID : Integrable (fun t : ℝ=>t*(Lip*F i)) (volume.restrict (Icc 0 T)) :=
      (continuous_id.mul continuous_const).continuousOn.integrableOn_compact isCompact_Icc
    change (∫ t in Icc 0 T,w t)≤_
    calc
      _≤∫ t in Icc 0 T,a t+t*(Lip*F i) := by
        apply setIntegral_mono_on (hw.integrableOn_compact isCompact_Icc) (hI.add hID) measurableSet_Icc
        intro t ht
        have hh := (live_ref_double_bound g hg s β Cρ hβ hCρ ρ heq N T hT Z hs i t ht).2
        calc
          _≤a t+‖E g s ρ (R t).1-E g s ρ (liveLift g s t Z i).1‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
          _≤a t+Lip*‖(R t).1-(liveLift g s t Z i).1‖ := add_le_add le_rfl (hLip _ _)
          _≤_ := by
            rw [norm_sub_rev]
            change ‖(liveLift g s t Z i).1-(R t).1‖≤t*F i at hh
            change a t+Lip*‖(liveLift g s t Z i).1-(R t).1‖≤a t+t*(Lip*F i)
            nlinarith [mul_le_mul_of_nonneg_left hh hL]
      _=_ := by
        rw [integral_add hI hID,hF,integral_mul_const,integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le hT.le,integral_id]
        ring
  calc
    _≤q N*∑ i : Fin N,(1+T^2*Lip/2)*F i :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _=>hpt i) hq
    _=_ := by rw [←Finset.mul_sum];ring

end ThermalChaos.PathsProofs
