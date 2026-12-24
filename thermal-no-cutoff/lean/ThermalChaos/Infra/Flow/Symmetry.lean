module
public import ThermalChaos.Infra.Flow.Measurable
public import Mathlib.Analysis.Calculus.Deriv.Comp

@[expose] public section
namespace ThermalChaos.FlowProofs
open ThermalChaos MeasureTheory Set
open scoped ENNReal

/-- Relabelling commutes with the force. -/
theorem fd_perm_acceleration (g : Geometry) (s : Sign) {N : ℕ}
    (π : Equiv.Perm (Fin N)) (Z : LiftConfig N) (i : Fin N) :
    particleAcceleration g s (fun j=>Z (π j)) i=particleAcceleration g s Z (π i) := by
  unfold particleAcceleration
  congr 2
  simp only [Finset.sum_filter]
  exact Fintype.sum_equiv π _ _ fun j=>by simp only [ne_eq,Equiv.apply_eq_iff_eq]

theorem fd_perm_trajectory (g : Geometry) (s : Sign) {N : ℕ} (π : Equiv.Perm (Fin N))
    (Z : LiftConfig N) (S : ℝ) (γ : ℝ→LiftConfig N) (hγ : TrajectoryOn g s Z S γ) :
    TrajectoryOn g s (fun i=>Z (π i)) S (fun t i=>γ t (π i)) := by
  refine ⟨hγ.1,by funext i;exact congrFun hγ.2.1 (π i),?_,?_⟩
  · exact continuousOn_pi.mpr fun i=>(continuous_apply (π i)).comp_continuousOn hγ.2.2.1
  · intro t ht
    refine ⟨fun i j hij=>(hγ.2.2.2 t ht).1 (π i) (π j) (fun he=>hij (π.injective he)),?_⟩
    apply hasDerivWithinAt_pi.mpr
    intro i
    have hh := hasDerivWithinAt_pi.mp (hγ.2.2.2 t ht).2 (π i)
    change HasDerivWithinAt (fun u=>γ u (π i)) ((γ t (π i)).2,particleAcceleration g s (fun j=>γ t (π j)) i) (Icc 0 S) t
    rw [fd_perm_acceleration]
    exact hh

theorem fd_perm_survives (g : Geometry) (s : Sign) {N : ℕ} (π : Equiv.Perm (Fin N))
    (t : ℝ) (Z : LiftConfig N) :
    liftSurvives g s t (fun i=>Z (π i))↔liftSurvives g s t Z := by
  constructor
  · rintro ⟨ht,S,hS,γ,hγ⟩
    have hh := fd_perm_trajectory g s π.symm _ S γ hγ
    exact ⟨ht,S,hS,_,by simpa only [Equiv.apply_symm_apply] using hh⟩
  · rintro ⟨ht,S,hS,γ,hγ⟩
    exact ⟨ht,S,hS,_,fd_perm_trajectory g s π Z S γ hγ⟩

theorem fd_perm_liftFlow (g : Geometry) (hg : ValidGeometry g) (s : Sign) {N : ℕ}
    (π : Equiv.Perm (Fin N)) (t : ℝ) (Z : LiftConfig N) (ht : liftSurvives g s t Z) :
    liftFlow g s t (fun i=>Z (π i))=fun i=>liftFlow g s t Z (π i) := by
  have ht' := ht
  obtain ⟨ht0,S,hS,γ,hγ⟩ := ht
  have hperm := fd_perm_trajectory g s π Z S γ hγ
  rw [fb_liftFlow_eq g hg s _ S _ hperm t ⟨ht0,hS.le⟩ ((fd_perm_survives g s π t Z).mpr ht'),
    fb_liftFlow_eq g hg s Z S γ hγ t ⟨ht0,hS.le⟩ ht']

/-- FD7. -/
theorem fd_symmetric (g : Geometry) (hg : ValidGeometry g) (s : Sign) (N : ℕ) (t : ℝ) (ht : 0 ≤ t) :
    SymmetricEvent g (survivalDomain g s N t) ∧
      ∀ (π : Equiv.Perm (Fin N)) (Z : Config g N),
        killedFlow g s t (fun i => Z (π i)) = fun i => killedFlow g s t Z (π i) := by
  have hs (π : Equiv.Perm (Fin N)) (Z : Config g N) :
      survives g s t (fun i=>Z (π i))↔survives g s t Z := fd_perm_survives g s π t (liftConfig g Z)
  refine ⟨fun π Z=>(hs π Z).symm,?_⟩
  intro π Z
  unfold killedFlow
  by_cases h : survives g s t Z
  · rw [if_pos h,if_pos ((hs π Z).mpr h)]
    have he := fd_perm_liftFlow g hg s π t (liftConfig g Z) h
    funext i
    congr 1
    unfold liveFlow
    rw [liveLift_eq_liftFlow,liveLift_eq_liftFlow]
    exact congrArg (fun X=>project g (X i)) he
  · rw [if_neg h,if_neg (fun hp=>h ((hs π Z).mp hp))]

/-- FD8. Time reversal of a collision-free trajectory. -/
theorem fd_reverse (g : Geometry) (s : Sign) {N : ℕ} (Z : LiftConfig N) (S : ℝ) (γ : ℝ → LiftConfig N)
    (h : TrajectoryOn g s Z S γ) :
    TrajectoryOn g s (flipVel (γ S)) S (fun r => flipVel (γ (S - r))) := by
  have hm : MapsTo (fun t : ℝ=>S-t) (Icc 0 S) (Icc 0 S) := fun t ht=>⟨by linarith [ht.2],by linarith [ht.1]⟩
  have hcont : ContinuousOn (fun t=>γ (S-t)) (Icc 0 S) := h.2.2.1.comp (by fun_prop) hm
  have hcont' : ContinuousOn (fun t=>flipVel (γ (S-t))) (Icc 0 S) := by
    apply continuousOn_pi.mpr
    intro i
    exact (continuous_fst.comp_continuousOn ((continuous_apply i).comp_continuousOn hcont)).prodMk
      ((continuous_snd.comp_continuousOn ((continuous_apply i).comp_continuousOn hcont)).neg)
  refine ⟨h.1,by simp, hcont',?_⟩
  intro t ht
  have ht' := hm ht
  refine ⟨(h.2.2.2 (S-t) ht').1,?_⟩
  have htime : HasDerivWithinAt (fun u : ℝ=>S-u) (-1) (Icc 0 S) t := by
    have hh := ((hasDerivAt_id t).const_sub S).hasDerivWithinAt (s:=Icc 0 S)
    simpa using hh
  apply hasDerivWithinAt_pi.mpr
  intro i
  have hdi := (hasDerivWithinAt_pi.mp (h.2.2.2 (S-t) ht').2 i)
  have hdp : HasDerivWithinAt (fun u=>(γ u i).1) (γ (S-t) i).2 (Icc 0 S) (S-t) := hdi.fst
  have hdv : HasDerivWithinAt (fun u=>(γ u i).2) (particleAcceleration g s (γ (S-t)) i) (Icc 0 S) (S-t) := hdi.snd
  have hp := hdp.scomp t htime hm
  have hv := hdv.scomp t htime hm
  have hp' : HasDerivWithinAt (fun u=>(γ (S-u) i).1) (-(γ (S-t) i).2) (Icc 0 S) t := by simpa only [Function.comp_def,neg_one_smul] using hp
  have hv' : HasDerivWithinAt (fun u=>-(γ (S-u) i).2) (particleAcceleration g s (γ (S-t)) i) (Icc 0 S) t := by
    change HasDerivWithinAt (-(fun u=>(γ (S-u) i).2)) (particleAcceleration g s (γ (S-t)) i) (Icc 0 S) t
    simpa only [Function.comp_def,neg_one_smul,neg_neg] using hv.neg
  exact hp'.prodMk hv'

/-- FD9a on the lift. -/
theorem fd_lift_injOn (g : Geometry) (hg : ValidGeometry g) (s : Sign) (N : ℕ) (t : ℝ) (ht : 0 ≤ t) :
    InjOn (liftFlow g s t) {Z : LiftConfig N | liftSurvives g s t Z} := by
  intro X hX Y hY hXY
  have hX' := hX
  have hY' := hY
  obtain ⟨_,S,hS,γ,hγ⟩ := hX
  obtain ⟨_,T,hT,ψ,hψ⟩ := hY
  have hx := fb_liftFlow_eq g hg s X S γ hγ t ⟨ht,hS.le⟩ hX'
  have hy := fb_liftFlow_eq g hg s Y T ψ hψ t ⟨ht,hT.le⟩ hY'
  have he : γ t=ψ t := hx.symm.trans (hXY.trans hy)
  by_cases h0 : t=0
  · rw [h0,hγ.2.1,hψ.2.1] at he
    exact he
  · have hpos : 0<t := lt_of_le_of_ne ht (Ne.symm h0)
    have hγ' := fd_reverse g s X t γ (fb_restrict g s X S t γ hγ hpos hS.le)
    have hψ' := fd_reverse g s Y t ψ (fb_restrict g s Y T t ψ hψ hpos hT.le)
    have hψ'' : TrajectoryOn g s (flipVel (γ t)) t (fun r=>flipVel (ψ (t-r))) := he.symm ▸ hψ'
    have hh := fa_unique g hg s N (flipVel (γ t)) t t _ _ hγ' hψ'' t ⟨ht,by simp⟩
    change flipVel (γ (t-t))=flipVel (ψ (t-t)) at hh
    rw [sub_self,hγ.2.1,hψ.2.1] at hh
    funext i
    have h := congrFun hh i
    change ((X i).1,-(X i).2)=((Y i).1,-(Y i).2) at h
    have h1 := congrArg (fun z : LiftPhase=>z.1) h
    have h2 := congrArg (fun z : LiftPhase=>z.2) h
    change (X i).1=(Y i).1 at h1
    change -(X i).2= -(Y i).2 at h2
    exact Prod.ext h1 (neg_inj.mp h2)


/-- Shift positions by per-label periods, leaving velocities unchanged. -/
def fdShift {N : ℕ} (k : Fin N→Pos) (Z : LiftConfig N) : LiftConfig N :=
  fun i=>((Z i).1+k i,(Z i).2)

theorem fd_shift_trajectory (s : Sign) {N : ℕ} (k : Fin N→Pos) (hk : ∀ i,k i∈lattice)
    (Z : LiftConfig N) (S : ℝ) (γ : ℝ→LiftConfig N) (hγ : TrajectoryOn .torus s Z S γ) :
    TrajectoryOn .torus s (fdShift k Z) S (fun t=>fdShift k (γ t)) := by
  let v : LiftConfig N := fun i=>(k i,0)
  have he (Y : LiftConfig N) : fdShift k Y=Y+v := by
    funext i
    change ((Y i).1+k i,(Y i).2)=((Y i).1+k i,(Y i).2+0)
    simp
  have hF (Y : LiftConfig N) : particleField .torus s (fdShift k Y)=particleField .torus s Y := by
    funext i
    exact Prod.ext rfl (fc_shift_invariant s Y k hk i)
  refine ⟨hγ.1,congrArg (fdShift k) hγ.2.1,?_,?_⟩
  · simp_rw [he]
    exact hγ.2.2.1.add continuousOn_const
  · intro t ht
    obtain ⟨hd,hder⟩ := hγ.2.2.2 t ht
    refine ⟨?_,?_⟩
    · intro i j hij hc
      have hx : (fdShift k (γ t) i).1-(fdShift k (γ t) j).1=((γ t i).1-(γ t j).1)+(k i-k j) := by
        change (γ t i).1+k i-((γ t j).1+k j)=((γ t i).1-(γ t j).1)+(k i-k j)
        abel
      rw [hx] at hc
      have hc' := latticeSub.sub_mem hc (latticeSub.sub_mem (hk i) (hk j))
      have hm : (γ t i).1-(γ t j).1∈latticeSub := by simpa only [add_sub_cancel_right] using hc'
      exact hd i j hij hm
    · rw [hF]
      simp_rw [he]
      exact hder.add_const v

theorem fd_shift_liftFlow (s : Sign) {N : ℕ} (k : Fin N→Pos) (hk : ∀ i,k i∈lattice)
    (Z : LiftConfig N) (t : ℝ) (ht : liftSurvives .torus s t Z) :
    liftSurvives .torus s t (fdShift k Z) ∧
      liftFlow .torus s t (fdShift k Z)=fdShift k (liftFlow .torus s t Z) := by
  have ht' := ht
  obtain ⟨ht0,S,hS,γ,hγ⟩ := ht
  have hγ' := fd_shift_trajectory s k hk Z S γ hγ
  have hs : liftSurvives .torus s t (fdShift k Z) := ⟨ht0,S,hS,_,hγ'⟩
  refine ⟨hs,?_⟩
  rw [fb_liftFlow_eq .torus trivial s _ S _ hγ' t ⟨ht0,hS.le⟩ hs,
    fb_liftFlow_eq .torus trivial s Z S γ hγ t ⟨ht0,hS.le⟩ ht']

theorem fd_liftConfig_injective (g : Geometry) {N : ℕ} : Function.Injective (liftConfig g (N:=N)) := by
  intro X Y h
  funext i
  have h' := congrFun h i
  have hp : (X i).1.val=(Y i).1.val := congrArg (fun z : LiftPhase=>z.1) h'
  have hv : (X i).2=(Y i).2 := congrArg (fun z : LiftPhase=>z.2) h'
  exact Prod.ext (Subtype.ext hp) hv

/-- Two points in the canonical cell cannot differ by a nonzero period. -/
theorem fd_cell_lattice_unique (x y : Pos) (hx : x∈cell) (hy : y∈cell) (hxy : x-y∈lattice) : x=y := by
  ext i
  obtain ⟨k,hk⟩ := hxy i
  change x i-y i=(k:ℝ) at hk
  have hk1 : (-1:ℝ)<k := by linarith [(hx i).1,(hy i).2]
  have hk2 : (k:ℝ)<1 := by linarith [(hy i).1,(hx i).2]
  have hkz : k=0 := by
    have h1 : (-1:ℤ)<k := by exact_mod_cast hk1
    have h2 : k<1 := by exact_mod_cast hk2
    omega
  rw [hkz,Int.cast_zero] at hk
  exact sub_eq_zero.mp hk

/-- FD9: injectivity on canonical cell configurations. -/
theorem fd_injOn (g : Geometry) (hg : ValidGeometry g) (s : Sign) (N : ℕ) (t : ℝ) (ht : 0 ≤ t) :
    InjOn (liveFlow g s t) (survivalDomain g s N t) := by
  intro X hX Y hY hXY
  have hXs : liftSurvives g s t (liftConfig g X) := hX
  have hYs : liftSurvives g s t (liftConfig g Y) := hY
  let A := liftFlow g s t (liftConfig g X)
  let B := liftFlow g s t (liftConfig g Y)
  have he : projectConfig g A=projectConfig g B := by
    change liveFlow g s t X=liveFlow g s t Y at hXY
    unfold liveFlow at hXY
    simp_rw [liveLift_eq_liftFlow] at hXY
    exact hXY
  cases g with
  | trap w =>
    have hAB : A=B := by
      funext i
      have hh := congrFun he i
      have hp : (A i).1=(B i).1 := congrArg (fun p : Phase (.trap w)=>p.1.val) hh
      have hv : (A i).2=(B i).2 := congrArg (fun p : Phase (.trap w)=>p.2) hh
      exact Prod.ext hp hv
    exact fd_liftConfig_injective _ (fd_lift_injOn _ hg s N t ht hXs hYs hAB)
  | torus =>
    let k := fun i : Fin N=>(A i).1-(B i).1
    have hv (i : Fin N) : (A i).2=(B i).2 := congrArg (fun p : Phase .torus=>p.2) (congrFun he i)
    have hk (i : Fin N) : k i∈lattice := by
      have hw : wrapVec (A i).1=wrapVec (B i).1 :=
        congrArg (fun p : Phase .torus=>p.1.val) (congrFun he i)
      have hl := latticeSub.sub_mem (fc_wrap_shift (B i).1) (fc_wrap_shift (A i).1)
      have heq : (wrapVec (B i).1-(B i).1)-(wrapVec (A i).1-(A i).1)=k i := by rw [hw];unfold k;abel
      rwa [heq] at hl
    have hAB : A=fdShift k B := by
      funext i
      refine Prod.ext ?_ (hv i)
      change (A i).1=(B i).1+((A i).1-(B i).1)
      abel
    obtain ⟨hYs',hB⟩ := fd_shift_liftFlow s k hk (liftConfig .torus Y) t hYs
    have hstarts := fd_lift_injOn .torus trivial s N t ht hXs hYs' (hAB.trans hB.symm)
    apply fd_liftConfig_injective .torus
    funext i
    have hh := congrFun hstarts i
    have hv' := congrArg (fun z : LiftPhase=>z.2) hh
    change (liftConfig .torus X i).2=(liftConfig .torus Y i).2 at hv' 
    have hpos : (liftConfig .torus X i).1-(liftConfig .torus Y i).1=k i := by
      have hh' := congrArg Prod.fst hh
      change (liftConfig .torus X i).1=(liftConfig .torus Y i).1+k i at hh'
      rw [hh']
      abel
    exact Prod.ext (fd_cell_lattice_unique _ _ (X i).1.2 (Y i).1.2 (hpos.symm ▸ hk i)) hv'

end ThermalChaos.FlowProofs
