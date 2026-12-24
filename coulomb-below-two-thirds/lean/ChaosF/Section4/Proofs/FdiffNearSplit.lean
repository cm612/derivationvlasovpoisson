module
public import ChaosF.Section4.Proofs.SquarePointwise
public import ChaosF.Section4.Proofs.PriceExteriorLinear

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Finset Classical
set_option backward.isDefEq.respectTransparency false

/-- Oriented weighted position integral with the unnormalised weight. -/
noncomputable def fdiffPosInt {N : ℕ} (I : Step N) (back : Bool) (t : ℝ) (F : ℝ → Pos) : Pos :=
  ∫ u in I.from' back..t,(t-u) • F u

theorem fdiff_posInt_eq {N : ℕ} (I : Step N) (hh : 0<I.h) (back : Bool) (t : ℝ) (F : ℝ → Pos) :
    fdiffPosInt I back t F=I.h • (impulseVec I.h (I.from' back) t F).1 := by
  unfold fdiffPosInt impulseVec
  change (∫ u in I.from' back..t,(t-u) • F u)=I.h • (∫ u in I.from' back..t,((t-u)/I.h) • F u)
  rw [←intervalIntegral.integral_smul]
  apply intervalIntegral.integral_congr
  intro u _
  change (t-u) • F u=I.h • (((t-u)/I.h) • F u)
  rw [smul_smul,show I.h*((t-u)/I.h)=t-u by field_simp]

set_option maxHeartbeats 600000 in
/-- Isolate the physical full force of the near pair itself. The
exterior impulse of the other sources is evaluated on the reference
array with precisely the excluded-pair centering. -/
theorem fdiff_near_pos_split {N : ℕ} (I : Step N) (E : Env) {pad Cf cf : ℝ}
    (hE : E.Good pad Cf cf) (ht : I.InTime E.T) (hN : 2≤N) (hh : 0<I.h)
    (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (he : 0<E.ε N)
    (Z : ℝ → Config N) (hZ : E.Solution Z) (back : Bool) (t : ℝ) (ht₁ : t∈Icc I.a I.b)
    (i j : Fin N) (hij : i≠j) :
    let L := (univ.erase i).erase j
    let Kout := outForce χ E.ζ (E.ε N) I.d
    let F := fun u=>ChaosF.E E.f u (I.ref E Z back u i).1
    (Z t i).1-(I.ref E Z back t i).1 =
      (fdiffPosInt I back t (fun u=>charge N • E.K N ((Z u i).1-(Z u j).1)))+
      (∑ k∈L,fdiffPosInt I back t (fun u=>charge N • ratioInnerForce χ I E ((Z u i).1-(Z u k).1)))+
      I.h • (I.extImp E χ I.d back (Z (I.from' back)) L t i).1+
      (∑ k∈L,fdiffPosInt I back t (fun u=>charge N • (Kout ((Z u i).1-(Z u k).1)-Kout ((I.ref E Z back u i).1-(I.ref E Z back u k).1))))-
      fdiffPosInt I back t (fun u=>((N:ℝ)-1)⁻¹ • F u) := by
  classical
  intro L Kout F
  let a := I.from' back
  let A := fun u=>charge N • E.K N ((Z u i).1-(Z u j).1)
  let P := fun k u=>charge N • ratioInnerForce χ I E ((Z u i).1-(Z u k).1)
  let Q := fun k u=>charge N • (Kout ((Z u i).1-(Z u k).1)-Kout ((I.ref E Z back u i).1-(I.ref E Z back u k).1))
  let G := fun u=>outRow Kout E.f u (I.ref E Z back u) L i
  let M := fun u=>((N:ℝ)-1)⁻¹ • F u
  have hst : uIcc a (I.to' back)=Icc I.a I.b := (price_step_ends ht back).2.2.1
  have hsub : uIcc a t⊆Icc I.a I.b := by rw [←hst]; exact uIcc_subset_uIcc left_mem_uIcc (hst.symm ▸ ht₁)
  have hcore : Continuous (E.K N) := pointwise_core_cont hE.cut he
  have hKin : Continuous (ratioInnerForce χ I E) := (hχ.smooth.continuous.comp (continuous_norm.div_const _)).smul hcore
  have hKout : Continuous Kout := hcore.sub hKin
  have hphys (k : Fin N) : ContinuousOn (fun u=>Z u k) (Icc I.a I.b) := by
    intro u hu
    exact ((ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Fin N=>Phase) k).hasFDerivAt.comp_hasDerivAt u (hZ.2 u)).continuousAt.continuousWithinAt
  have href := miss_ref_cont I E Z hE ht back
  have hqcont : ContinuousOn (fun _ : ℝ=>charge N) (Icc I.a I.b) := continuousOn_const
  have hAc : ContinuousOn A (Icc I.a I.b) :=
    hqcont.smul (hcore.continuousOn.comp ((hphys i).fst.sub (hphys j).fst) (mapsTo_univ _ _))
  have hPc (k : Fin N) : ContinuousOn (P k) (Icc I.a I.b) :=
    hqcont.smul (hKin.continuousOn.comp ((hphys i).fst.sub (hphys k).fst) (mapsTo_univ _ _))
  have hQc (k : Fin N) : ContinuousOn (Q k) (Icc I.a I.b) := hqcont.smul
    ((hKout.continuousOn.comp ((hphys i).fst.sub (hphys k).fst) (mapsTo_univ _ _)).sub
      (hKout.continuousOn.comp ((href i).fst.sub (href k).fst) (mapsTo_univ _ _)))
  have hMc : ContinuousOn M (Icc I.a I.b) :=
    (show ContinuousOn (fun _ : ℝ=>((N:ℝ)-1)⁻¹) (Icc I.a I.b) from continuousOn_const).smul (pointwise_field_cont hE I ht back Z i)
  have hGc : ContinuousOn G (Icc I.a I.b) := by
    unfold G outRow
    apply continuousOn_finsetSum
    intro k _
    exact (hqcont.smul (hKout.continuousOn.comp ((href i).fst.sub (href k).fst) (mapsTo_univ _ _))).sub hMc
  have hL : L.erase i=L := by ext k; simp [L,and_comm]
  have hNreal : (1:ℝ)<N := by exact_mod_cast (show 1<N by omega)
  have hN' : (N:ℝ)-1≠0 := ne_of_gt (sub_pos.mpr hNreal)
  have hj : j∈univ.erase i := mem_erase.mpr ⟨hij.symm,mem_univ _⟩
  have hsum (u : ℝ) : (∑ k∈L,M u)+M u=F u := by
    change (∑ k∈(univ.erase i).erase j,M u)+M u=F u
    rw [sum_erase_add _ _ hj]
    unfold M
    rw [sum_const,card_erase_of_mem (Finset.mem_univ i),card_univ,Fintype.card_fin,←Nat.cast_smul_eq_nsmul ℝ,
      Nat.cast_sub (by omega : 1≤N),Nat.cast_one,smul_smul,mul_inv_cancel₀ hN',one_smul]
  have hforce (x : Pos) : E.K N x=ratioInnerForce χ I E x+Kout x := by unfold Kout ratioInnerForce outForce Env.K; abel
  have heq (u : ℝ) : (∑ k∈univ.erase i,charge N • E.K N ((Z u i).1-(Z u k).1))-F u =
      A u+(∑ k∈L,P k u)+G u+(∑ k∈L,Q k u)-M u := by
    rw [←sum_erase_add _ _ hj]
    change (∑ k∈L,charge N • E.K N ((Z u i).1-(Z u k).1))+A u-F u=_
    simp_rw [hforce,smul_add,sum_add_distrib]
    -- unfold only G,P,Q, keeping the isolated pair as a single term
    unfold G outRow P Q
    rw [hL]
    simp_rw [smul_sub,sum_sub_distrib]
    change _=_ 
    rw [←hsum u]
    abel
  have hdev := square_dev_prefix hE hN I ht hh Z hZ back i t ht₁
  change I.dev E Z back t i=impulseVec I.h a t (fun u=>(∑ k∈univ.erase i,charge N • E.K N ((Z u i).1-(Z u k).1))-F u) at hdev
  simp_rw [heq] at hdev
  have hadd (F Q : ℝ → Pos) (hF : ContinuousOn F (uIcc a t)) (hQ : ContinuousOn Q (uIcc a t)) :
      impulseVec I.h a t (fun u=>F u+Q u)=impulseVec I.h a t F+impulseVec I.h a t Q := by
    unfold impulseVec
    have he : (fun u=>((t-u)/I.h) • (F u+Q u))=fun u=>((t-u)/I.h) • F u+((t-u)/I.h) • Q u := by funext u; rw [smul_add]
    rw [he,intervalIntegral.integral_add,intervalIntegral.integral_add]
    · rfl
    · exact hF.intervalIntegrable
    · exact hQ.intervalIntegrable
    · exact ((show Continuous (fun u : ℝ=>(t-u)/I.h) by fun_prop).continuousOn.smul hF).intervalIntegrable
    · exact ((show Continuous (fun u : ℝ=>(t-u)/I.h) by fun_prop).continuousOn.smul hQ).intervalIntegrable
  have hPs : ContinuousOn (fun u=>∑ k∈L,P k u) (uIcc a t) := (continuousOn_finsetSum _ fun k _=>hPc k).mono hsub
  have hQs : ContinuousOn (fun u=>∑ k∈L,Q k u) (uIcc a t) := (continuousOn_finsetSum _ fun k _=>hQc k).mono hsub
  rw [pointwise_impulse_sub _ _ _ (fun u=>A u+(∑ k∈L,P k u)+G u+(∑ k∈L,Q k u)) M
    ((((hAc.mono hsub).add hPs).add (hGc.mono hsub)).add hQs) (hMc.mono hsub),
    hadd (fun u=>A u+(∑ k∈L,P k u)+G u) (fun u=>∑ k∈L,Q k u) (((hAc.mono hsub).add hPs).add (hGc.mono hsub)) hQs,
    hadd (fun u=>A u+(∑ k∈L,P k u)) G ((hAc.mono hsub).add hPs) (hGc.mono hsub),
    hadd A (fun u=>∑ k∈L,P k u) (hAc.mono hsub) hPs,pointwise_impulse_sum L I.h a t P (fun k _=>(hPc k).mono hsub),
    pointwise_impulse_sum L I.h a t Q (fun k _=>(hQc k).mono hsub)] at hdev
  have hext : impulseVec I.h a t G=I.extImp E χ I.d back (Z a) L t i := rfl
  have hpos := congrArg (fun p : Phase => I.h • p.1) hdev
  change I.h • (I.h⁻¹ • ((Z t i).1-(I.ref E Z back t i).1))=_ at hpos
  rw [smul_smul,mul_inv_cancel₀ hh.ne',one_smul] at hpos
  simp only [Prod.fst_add,Prod.fst_sub,Prod.fst_sum,smul_add,smul_sub,smul_sum] at hpos
  -- retain the reference exterior impulse as a full phase vector
  rw [hext] at hpos
  simp only [fdiff_posInt_eq I hh back t]
  exact hpos
end ChaosF.Proofs
