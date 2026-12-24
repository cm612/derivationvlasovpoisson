module
public import ChaosF.Section4.Proofs.SquareImpulsePrefix
public import ChaosF.Section4.Proofs.RatioSupport
public import ChaosF.Section4.Proofs.PriceExteriorRow

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Finset Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000 in
/-- Exact exterior/inner decomposition of the deviation on an arbitrary
prefix. The exterior difference is charged by its absolute full-step
integral, whereas the reference exterior impulse remains centred. -/
theorem square_pointwise {N : ℕ} (I : Step N) (E : Env) {pad Cf cf : ℝ}
    (hE : E.Good pad Cf cf) (ht : I.InTime E.T) (hN : 2≤N) (hh : 0<I.h)
    (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (hd : 0<I.d) (he : 0<E.ε N)
    (Z : ℝ → Config N) (hZ : E.Solution Z) (back : Bool) (t : ℝ) (ht₁ : t∈Icc I.a I.b) (i : Fin N) :
    ‖I.dev E Z back t i‖≤
      ‖impulseVec I.h (I.from' back) t (fun u=>outRow (outForce χ E.ζ (E.ε N) I.d) E.f u (I.ref E Z back u) univ i)‖+
      (∑ k∈univ.erase i,∫ u in I.a..I.b,charge N*‖ratioInnerForce χ I E ((Z u i).1-(Z u k).1)‖)+
      ∑ k∈univ.erase i,I.fdiff E Z (outForce χ E.ζ (E.ε N) I.d) back i k := by
  classical
  let a := I.from' back
  let Kout := outForce χ E.ζ (E.ε N) I.d
  let Kin := ratioInnerForce χ I E
  let G := fun u => outRow Kout E.f u (I.ref E Z back u) univ i
  let P := fun k u => charge N • Kin ((Z u i).1-(Z u k).1)
  let R := fun k u => charge N • (Kout ((Z u i).1-(Z u k).1)-Kout ((I.ref E Z back u i).1-(I.ref E Z back u k).1))
  let L := univ.erase i
  have hst : uIcc a (I.to' back)=Icc I.a I.b := (price_step_ends ht back).2.2.1
  have hsub : uIcc a t⊆Icc I.a I.b := by rw [←hst]; exact uIcc_subset_uIcc left_mem_uIcc (hst.symm ▸ ht₁)
  have hcore : Continuous (E.K N) := pointwise_core_cont hE.cut he
  have hKin : Continuous Kin := (hχ.smooth.continuous.comp (continuous_norm.div_const _)).smul hcore
  have hKout : Continuous Kout := hcore.sub hKin
  have hphys (j : Fin N) : ContinuousOn (fun u=>Z u j) (Icc I.a I.b) := by
    intro u hu
    exact ((ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Fin N=>Phase) j).hasFDerivAt.comp_hasDerivAt u (hZ.2 u)).continuousAt.continuousWithinAt
  have href (j : Fin N) : ContinuousOn (fun u=>I.ref E Z back u j) (Icc I.a I.b) := by
    have hw (u : ℝ) (hu : u∈Icc I.a I.b) : u∈paddedWindow E.T pad :=
      ⟨by linarith [ht.start,hu.1,hE.data.pad_pos],by linarith [ht.stop,hu.2,hE.data.pad_pos]⟩
    have ha : a∈Icc I.a I.b := by rw [←hst]; exact left_mem_uIcc
    exact fun u hu=>(hE.flow.deriv a (hw _ ha) u (hw _ hu) (Z a j)).continuousAt.continuousWithinAt
  have hp (k : Fin N) : ContinuousOn (P k) (Icc I.a I.b) := (show ContinuousOn (fun _ : ℝ => charge N) (Icc I.a I.b) from continuousOn_const).smul
    (hKin.continuousOn.comp ((hphys i).fst.sub (hphys k).fst) (mapsTo_univ _ _))
  have hr (k : Fin N) : ContinuousOn (R k) (Icc I.a I.b) := (show ContinuousOn (fun _ : ℝ => charge N) (Icc I.a I.b) from continuousOn_const).smul
    ((hKout.continuousOn.comp ((hphys i).fst.sub (hphys k).fst) (mapsTo_univ _ _)).sub
      (hKout.continuousOn.comp ((href i).fst.sub (href k).fst) (mapsTo_univ _ _)))
  have hg : ContinuousOn G (Icc I.a I.b) := by
    unfold G outRow
    apply continuousOn_finsetSum
    intro k _
    exact ((show ContinuousOn (fun _ : ℝ => charge N) (Icc I.a I.b) from continuousOn_const).smul
      (hKout.continuousOn.comp ((href i).fst.sub (href k).fst) (mapsTo_univ _ _))).sub
      ((show ContinuousOn (fun _ : ℝ => ((N:ℝ)-1)⁻¹) (Icc I.a I.b) from continuousOn_const).smul (pointwise_field_cont hE I ht back Z i))
  have hNreal : (1:ℝ)<N := by exact_mod_cast (show 1<N by omega)
  have hN' : (N:ℝ)-1≠0 := ne_of_gt (sub_pos.mpr hNreal)
  have hsum (u : ℝ) : (∑ k∈L,((N:ℝ)-1)⁻¹ • ChaosF.E E.f u (I.ref E Z back u i).1)=ChaosF.E E.f u (I.ref E Z back u i).1 := by
    unfold L
    rw [sum_const,card_erase_of_mem (Finset.mem_univ i),card_univ,Fintype.card_fin,←Nat.cast_smul_eq_nsmul ℝ,
      Nat.cast_sub (by omega : 1≤N),Nat.cast_one,smul_smul,mul_inv_cancel₀ hN',one_smul]
  have hforce (x : Pos) : E.K N x=Kin x+Kout x := by unfold Kin Kout ratioInnerForce outForce Env.K; abel
  have heq (u : ℝ) : (∑ k∈univ.erase i,charge N • E.K N ((Z u i).1-(Z u k).1))-
      ChaosF.E E.f u (I.ref E Z back u i).1=G u+(∑ k∈L,P k u)+(∑ k∈L,R k u) := by
    unfold G P R outRow L
    simp_rw [hforce,smul_add,smul_sub,sum_add_distrib,sum_sub_distrib]
    have hsum' : (∑ k∈univ.erase i,((N:ℝ)-1)⁻¹ • ChaosF.E E.f u (I.ref E Z back u i).1)=ChaosF.E E.f u (I.ref E Z back u i).1 := hsum u
    rw [hsum']
    change _=_; abel
  rw [square_dev_prefix hE hN I ht hh Z hZ back i t ht₁]
  simp_rw [heq]
  have hp' : ContinuousOn (fun u => ∑ k∈L,P k u) (uIcc a t) :=
    (continuousOn_finsetSum _ fun k _=>hp k).mono hsub
  have hr' : ContinuousOn (fun u => ∑ k∈L,R k u) (uIcc a t) :=
    (continuousOn_finsetSum _ fun k _=>hr k).mono hsub
  -- use additivity via subtraction and the definition of the impulse
  have hadd (F Q : ℝ → Pos) (hF : ContinuousOn F (uIcc a t)) (hQ : ContinuousOn Q (uIcc a t)) :
      impulseVec I.h a t (fun u=>F u+Q u)=impulseVec I.h a t F+impulseVec I.h a t Q := by
    unfold impulseVec
    have hs : (fun u=>((t-u)/I.h) • (F u+Q u))=fun u=>((t-u)/I.h) • F u+((t-u)/I.h) • Q u := by funext u; rw [smul_add]
    rw [hs,intervalIntegral.integral_add,intervalIntegral.integral_add]
    · rfl
    · exact hF.intervalIntegrable
    · exact hQ.intervalIntegrable
    · exact ((show Continuous (fun u : ℝ=>(t-u)/I.h) by fun_prop).continuousOn.smul hF).intervalIntegrable
    · exact ((show Continuous (fun u : ℝ=>(t-u)/I.h) by fun_prop).continuousOn.smul hQ).intervalIntegrable
  change ‖impulseVec I.h a t (fun u=>G u+(∑ k∈L,P k u)+(∑ k∈L,R k u))‖≤_
  rw [hadd (fun u=>G u+(∑ k∈L,P k u)) (fun u=>∑ k∈L,R k u) ((hg.mono hsub).add hp') hr',
    hadd G (fun u=>∑ k∈L,P k u) (hg.mono hsub) hp',
    pointwise_impulse_sum L I.h a t P (fun k _=>(hp k).mono hsub),
    pointwise_impulse_sum L I.h a t R (fun k _=>(hr k).mono hsub)]
  refine (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl) |>.trans ?_
  apply add_le_add
  · apply add_le_add le_rfl
    refine (norm_sum_le _ _).trans ?_
    apply sum_le_sum
    intro k _
    refine (square_impulse_prefix_norm I ht hh back t ht₁ _ (hp k)).trans_eq ?_
    apply intervalIntegral.integral_congr
    intro u _
    change ‖charge N • Kin ((Z u i).1-(Z u k).1)‖ = _
    rw [norm_smul,Real.norm_of_nonneg (by unfold charge; positivity)]
  · refine (norm_sum_le _ _).trans ?_
    apply sum_le_sum
    intro k _
    refine (square_impulse_prefix_norm I ht hh back t ht₁ _ (hr k)).trans_eq ?_
    unfold Step.fdiff
    apply intervalIntegral.integral_congr
    intro u _
    change ‖charge N • (Kout ((Z u i).1-(Z u k).1)-Kout ((I.ref E Z back u i).1-(I.ref E Z back u k).1))‖ = _
    rw [norm_smul,Real.norm_of_nonneg (by unfold charge; positivity)]
end ChaosF.Proofs
