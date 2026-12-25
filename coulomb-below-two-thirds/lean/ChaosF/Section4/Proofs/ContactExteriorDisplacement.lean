module
public import ChaosF.Section4.Proofs.SquarePointwise

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Finset Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000 in
theorem contact_exterior_displacement {N : ℕ} (I : Step N) (E : Env) {pad Cf cf : ℝ}
    (hE : E.Good pad Cf cf) (ht : I.InTime E.T) (hN : 2≤N) (hh : 0<I.h)
    (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (hd : 0<I.d) (he : 0<E.ε N)
    (Z : ℝ → Config N) (hZ : E.Solution Z) (back : Bool) (t : ℝ) (ht₁ : t∈Icc I.a I.b) (i : Fin N) :
    ‖∫ u in (I.from' back)..t,(t-u)•((∑ k∈univ.erase i,charge N • outForce χ E.ζ (E.ε N) I.d ((Z u i).1-(Z u k).1))-
      ChaosF.E E.f u (I.ref E Z back u i).1)‖≤
      (‖impulseVec I.h (I.from' back) t (fun u=>outRow (outForce χ E.ζ (E.ε N) I.d) E.f u (I.ref E Z back u) univ i)‖+
      ∑ k∈univ.erase i,I.fdiff E Z (outForce χ E.ζ (E.ε N) I.d) back i k)*I.h := by
  classical
  let a := I.from' back
  let Kout := outForce χ E.ζ (E.ε N) I.d
  let G := fun u => outRow Kout E.f u (I.ref E Z back u) univ i
  let R := fun k u => charge N • (Kout ((Z u i).1-(Z u k).1)-Kout ((I.ref E Z back u i).1-(I.ref E Z back u k).1))
  let L := univ.erase i
  have hst : uIcc a (I.to' back)=Icc I.a I.b := (price_step_ends ht back).2.2.1
  have hsub : uIcc a t⊆Icc I.a I.b := by rw [←hst]; exact uIcc_subset_uIcc left_mem_uIcc (hst.symm ▸ ht₁)
  have hKout : Continuous Kout := miss_out_cont χ E.ζ hχ hE.cut _ _ he hd
  have hphys (j : Fin N) : ContinuousOn (fun u=>Z u j) (Icc I.a I.b) := by
    intro u hu
    exact ((ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Fin N=>Phase) j).hasFDerivAt.comp_hasDerivAt u (hZ.2 u)).continuousAt.continuousWithinAt
  have href (j : Fin N) : ContinuousOn (fun u=>I.ref E Z back u j) (Icc I.a I.b) := by
    have hw (u : ℝ) (hu : u∈Icc I.a I.b) : u∈paddedWindow E.T pad :=
      ⟨by linarith [ht.start,hu.1,hE.data.pad_pos],by linarith [ht.stop,hu.2,hE.data.pad_pos]⟩
    have ha : a∈Icc I.a I.b := by rw [←hst]; exact left_mem_uIcc
    exact fun u hu=>(hE.flow.deriv a (hw _ ha) u (hw _ hu) (Z a j)).continuousAt.continuousWithinAt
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
  have heq (u : ℝ) : (∑ k∈univ.erase i,charge N • Kout ((Z u i).1-(Z u k).1))-
      ChaosF.E E.f u (I.ref E Z back u i).1=G u+(∑ k∈L,R k u) := by
    unfold G R outRow L
    simp_rw [smul_sub,sum_sub_distrib]
    have hsum' : (∑ k∈univ.erase i,((N:ℝ)-1)⁻¹ • ChaosF.E E.f u (I.ref E Z back u i).1)=ChaosF.E E.f u (I.ref E Z back u i).1 := hsum u
    rw [hsum']; abel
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
  have hImp : ‖impulseVec I.h a t (fun u=>G u+(∑ k∈L,R k u))‖≤‖impulseVec I.h a t G‖+∑ k∈L,I.fdiff E Z Kout back i k := by
    rw [hadd G (fun u=>∑ k∈L,R k u) (hg.mono hsub) hr',
      pointwise_impulse_sum L I.h a t R (fun k _=>(hr k).mono hsub)]
    refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
    refine (norm_sum_le _ _).trans ?_
    apply sum_le_sum; intro k _
    refine (square_impulse_prefix_norm I ht hh back t ht₁ _ (hr k)).trans_eq ?_
    unfold Step.fdiff
    apply intervalIntegral.integral_congr
    intro u _
    change ‖charge N • (Kout ((Z u i).1-(Z u k).1)-Kout ((I.ref E Z back u i).1-(I.ref E Z back u k).1))‖ = _
    rw [norm_smul,Real.norm_of_nonneg (by unfold charge; positivity)]
  have hfst := norm_fst_le (impulseVec I.h a t (fun u=>G u+∑ k∈L,R k u))
  have hfirst : (impulseVec I.h a t (fun u=>G u+∑ k∈L,R k u)).1 =
    I.h⁻¹ • (∫ u in a..t,(t-u)•(G u+∑ k∈L,R k u)) := by
    unfold impulseVec
    rw [←intervalIntegral.integral_smul]
    apply intervalIntegral.integral_congr
    intro u hu
    dsimp only
    rw [smul_smul,div_eq_mul_inv,mul_comm]
  rw [hfirst,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hh.le)] at hfst
  change ‖∫ u in a..t,(t-u)•((∑ k∈univ.erase i,charge N • Kout ((Z u i).1-(Z u k).1))-ChaosF.E E.f u (I.ref E Z back u i).1)‖≤_
  simp_rw [heq]
  apply (div_le_iff₀ hh).mp
  rw [div_eq_inv_mul]
  exact hfst.trans hImp

end ChaosF.Proofs
