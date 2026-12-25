module
public import ChaosF.Section4.Proofs.ContactListDet
public import ChaosF.Section4.Proofs.ContactDBallTests
public import ChaosF.Section4.Proofs.ContactUniformAssembly
public import ChaosF.Section4.Proofs.RegularComponents

@[expose] public section
namespace ChaosF.Proofs
open Set Classical MeasureTheory S4
set_option backward.isDefEq.respectTransparency false

set_option maxHeartbeats 700000 in
/-- Combine the deterministic list refinement with the canonical inner
step, its block's fixed set, and all the launch tests. -/
theorem contact_list_step (T pad Cf cf : ℝ) (hT : 0<T) (hCf : 0<Cf) (r : RunConst) (hr : r.Pos)
    (Cr Cs Ct Cd Cseed : ℝ) (hCr : 0<Cr) (hCs : 0<Cs) (hCt : 0<Ct) (hCd : 0<Cd) (hCseed : 0<Cseed)
    (mr mt md ms m₁ mtest : ℕ) :
    ∃ C : ℝ,0<C ∧ Cr≤C ∧ ∃ m N₀ : ℕ,mr ≤ m ∧ ∀ E : Env,E.Good pad Cf cf → E.T=T →∀ N≥N₀,2≤N →
      ∀ (Z : ℝ → Config N) (te : ℝ) (R : Run N),te∈Icc 0 T → E.Solution Z → R.Valid E Z te pad Cf cf r →
      ∀ j<nSteps (innerLen T N) te,let I := R.inner E Z te j
      (∀ i,i∉I.J→∀ u∈Icc I.a I.b,∀ back,‖(Z u i).1-(I.ref E Z back u i).1‖≤Step.regErr Cr N ∧
        ‖(Z u i).1-((Z (I.from' back) i).1+(u-I.from' back)•(Z (I.from' back) i).2)‖≤Step.regErr Cr N) →
      (∃ Ex : Finset (Fin N),(Ex.card:ℝ) ≤ Cr*logScale N^mr*likelihoodScale N ∧
         ∀ i,i∉I.J→i∉Ex→(I.regComp Z i).card ≤ m₁ ∧ ∀ u∈Icc I.a I.b,‖(Z u i).2‖≤2*logScale N^2) →
      ((contactSeeds I Z).card:ℝ)≤Cseed*logScale N^ms*pPlus (scH N) N →
      (∀ back,RegularTests (Z (I.from' back)) Cs Ct mt mtest) →
      ContactDBallTest (Z I.a) Cd md →
      (∀ u∈Icc 0 te,∑ i∈Finset.univ.filter (fun i=>logScale N^2/2≤‖(Z u i).2‖),(1+‖(Z u i).2‖)≤Cs*likelihoodScale N) →
      ((I.touched Z).card:ℝ)≤C*logScale N^m*pPlus (scH N) N ∧
      ∃ S : Finset (Fin N),I.IsContactList E Z (Step.regErr C N) (C*logScale N^m) m₁ S := by
  obtain ⟨n₁,hpart⟩ := partition_lengths_proof T hT
  obtain ⟨n₂,hsmall⟩ := fdiff_reg_small Cr hCr.le 0
  obtain ⟨n₃,hCfsmall⟩ := fdiff_reg_small Cf hCf.le 0
  obtain ⟨n₄,hsc⟩ := regular_flight_scales
  obtain ⟨Cp,hCp,hPack⟩ := packing_row_proof
  let A := 1+Cr+Cs+Ct+Cd
  let K₀ := 5*(2+3*(m₁:ℝ))
  let K₁ := (1+3*(m₁:ℝ))*(K₀+8*(m₁:ℝ)*(2*K₀+1))
  let C₀ := 3*(2*K₁+1)+4*Cp+2
  let Kt := r.CR+(1+(m₁:ℝ))*Cr+(m₁:ℝ)*Cseed
  let C := Cr+Kt+C₀*A^2+1
  let M := mr+mt+md+ms
  have hA : 1 ≤ A := by unfold A; linarith
  have hKt : 0<Kt := by unfold Kt; positivity [show 0<r.CR by linarith [hr.1]]
  have hC₀ : 0<C₀ := by unfold C₀ K₁ K₀; positivity
  refine ⟨C,by unfold C; positivity,by unfold C; nlinarith [mul_nonneg hC₀.le (sq_nonneg A)],2*M+4,n₁+n₂+n₃+n₄+8,by unfold M; omega,?_⟩
  intro E hE hET N hN hN2 Z te R hte hZ hRun j hj I hpos hEx hSeed hTests hDB hFast
  have hpart' := hpart N (by omega)
  have hlen := hpart'.2.2.2.2.2.1
  have hblock := hpart'.2.2.2.1
  have hH : 0<scH N := by unfold scH powScale; positivity
  have hD : 0<scd N := by unfold scd powScale; positivity
  have hl : 0 < innerLen T N := (by positivity : 0<scH N/2).trans_le hlen.1
  have hB : 0<blockLen T N := (by unfold scBigH powScale; positivity : 0<scBigH N/2).trans_le hblock.1
  have hparts : blockLen T N=(↑(nOuter T N*nInner T N):ℝ)*innerLen T N := by
    calc
      _ = (nOuter T N:ℝ)*outerLen T N := hpart'.2.2.2.2.2.2.2.1
      _ = (nOuter T N:ℝ)*((nInner T N:ℝ)*innerLen T N) := by rw [←hpart'.2.2.2.2.2.2.2.2]
      _ = _ := by push_cast; ring
  have ht : I.InTime E.T := by
    have hc := fdiff_canon_time T hl hlen.2 te hte j hj
    constructor
    · simpa only [I,Run.inner,Run.bare,fdiffCanon,hET] using hc.start
    · simpa only [I,Run.inner,Run.bare,fdiffCanon,hET] using hc.order
    · simpa only [I,Run.inner,Run.bare,fdiffCanon,hET] using hc.stop
    · simpa only [I,Run.inner,Run.bare,fdiffCanon,hET] using hc.length
  have hI : I.Inner := ⟨rfl,rfl⟩
  obtain ⟨hh,hh1,hd,hdh,hdD⟩ := miss_step_scales I hN2 (Or.inl hI)
  have hD1 : scD N≤1 := by unfold scD; exact Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast (show 1≤N by omega)) (by norm_num)
  have hL := mid_logScale_one_le N hN2
  have hp : 0≤likelihoodScale N := by unfold likelihoodScale; positivity
  have hmu : 1 ≤ muPlus (scH N) N := by unfold muPlus; exact le_add_of_nonneg_right (by unfold hc scD scH scW powScale; positivity)
  have hpp := le_mul_of_one_le_right hp hmu
  change likelihoodScale N ≤ pPlus (scH N) N at hpp
  obtain ⟨Ex,hExcard,hGood⟩ := hEx
  let l := ⌊startOf (innerLen E.T N) j/blockLen E.T N⌋₊
  have hslot := regular_block_slot E.T N te j (by rwa [hET]) (by rwa [hET]) (by rwa [hET]) (by simpa [hET] using hj)
  have hU : (I.J.card:ℝ)≤r.CR*likelihoodScale N := (hRun l hslot.1).2.2.1.trans (hRun l hslot.1).1.k_up
  have hTouch := contact_touched_bound I Z Ex m₁ (fun i hi hiEx=>(hGood i hi hiEx).1)
  have hTouch' : (I.touched Z).card≤Kt*logScale N^M*pPlus (scH N) N := by
    have hE : (Ex.card:ℝ) ≤ Cr*logScale N^M*pPlus (scH N) N :=
      hExcard.trans (mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL (by unfold M; omega)) hCr.le) hpp hp (by positivity))
    have hS : ((contactSeeds I Z).card:ℝ)≤Cseed*logScale N^M*pPlus (scH N) N :=
      hSeed.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL (by unfold M; omega)) hCseed.le) (hp.trans hpp))
    have hU' : (I.J.card:ℝ)≤r.CR*logScale N^M*pPlus (scH N) N := hU.trans
      (mul_le_mul (le_mul_of_one_le_right (by linarith [hr.1] : 0≤r.CR) (one_le_pow₀ hL)) hpp hp (mul_nonneg (by linarith [hr.1]) (pow_nonneg (by linarith [hL]) _)))
    exact (by exact_mod_cast hTouch : (I.touched Z).card≤(I.J.card:ℝ)+Ex.card+(m₁:ℝ)*((Ex.card:ℝ)+(contactSeeds I Z).card)).trans
      ((add_le_add (add_le_add hU' hE) (mul_le_mul_of_nonneg_left (add_le_add hE hS) (by positivity))).trans_eq (by unfold Kt; ring))
  let Λ := A*logScale N^M
  have hΛ : 1 ≤ Λ := one_le_mul_of_one_le_of_one_le hA (one_le_pow₀ hL)
  have hm (k : ℕ) (hk : k≤M) (D : ℝ) (hD : 0≤D) (hDA : D ≤ A) : D*logScale N^k ≤ Λ :=
    mul_le_mul hDA (pow_le_pow_right₀ hL hk) (by positivity) (by unfold A; positivity)
  have hδ : Step.regErr Cr N≤I.d/8 := by rw [hI.2]; simpa using (hsmall N (by omega) hN2).1
  have hCsmall : Cf*I.h^2≤I.d := by
    have h := (hCfsmall N (by omega) hN2).1
    simp only [pow_zero,mul_one,Step.regErr] at h
    rw [hI.1,hI.2]
    nlinarith [mul_nonneg hCf.le (mul_nonneg hH.le (show 0 ≤ scds N by unfold scds powScale; positivity))]
  have hNarrow : (N:ℝ)*I.h*I.d^2≤1 := by rw [hI.1,hI.2]; exact (hsc N (by omega) hN2).2.2
  have hTubeData (back : Bool) := (hTests back).2.2.2
  choose Del hDel hTube using hTubeData
  obtain ⟨DD,hDD,hTubeD⟩ := hDB
  have hDel' (back : Bool) : ((Del back).card:ℝ) ≤ Λ*likelihoodScale N := (hDel back).trans
    (mul_le_mul_of_nonneg_right (hm mt (by unfold M; omega) Ct hCt.le (by unfold A; linarith)) hp)
  have hDD' : (DD.card:ℝ) ≤ Λ*likelihoodScale N := hDD.trans
    (mul_le_mul_of_nonneg_right (hm md (by unfold M; omega) Cd hCd.le (by unfold A; linarith)) hp)
  have hBox (back : Bool) := (hTests back).1
  have hFast' (u : ℝ) (hu : u∈Icc I.a I.b) :
      (∑ i∈Finset.univ.filter (fun i=>logScale N^2/2≤‖(Z u i).2‖),(1+‖(Z u i).2‖)) ≤ Λ*likelihoodScale N := by
    have ht' : I.b≤te := min_le_right _ _
    refine (hFast u ⟨ht.start.trans hu.1,hu.2.trans ht'⟩).trans ?_
    exact mul_le_mul_of_nonneg_right (by unfold Λ; exact (show Cs ≤ A by unfold A; linarith).trans (le_mul_of_one_le_right (by unfold A; positivity) (one_le_pow₀ hL))) hp
  have hEx' : (Ex.card:ℝ) ≤ Λ*likelihoodScale N :=
    hExcard.trans (mul_le_mul_of_nonneg_right (hm mr (by unfold M; omega) Cr hCr.le (by unfold A; linarith)) hp)
  have hTube' (back : Bool) (x v : Pos) (hx : ‖x‖≤2*(N:ℝ)^3) (hv : ‖v‖≤2*(N:ℝ)^3)
      (u₀ : ℝ) (hu₀ : u₀∈Icc (-1:ℝ) 1) (len : ℝ) (hlen : len∈Icc 0 (10*I.h*logScale N^2/(logScale N^2+‖v‖))) :
      (((Del back)ᶜ.filter fun i=>‖(Z (I.from' back) i).2‖≤logScale N^2 ∧
        ∃ u∈Icc u₀ (u₀+len),‖x+(u-u₀)•v-((Z (I.from' back) i).1+u•(Z (I.from' back) i).2)‖≤20*I.d).card:ℝ)≤
        Λ*(1+(N:ℝ)*I.h*I.d^2) := by
    rw [hI.1] at hlen
    rw [hI.1,hI.2]
    exact (hTube back x v hx hv u₀ hu₀ len hlen).trans
      (mul_le_mul_of_nonneg_right (hm mt (by unfold M; omega) Ct hCt.le (by unfold A; linarith)) (by positivity))
  have hTubeD' (x v : Pos) (hx : ‖x‖≤2*(N:ℝ)^3) (hv : ‖v‖≤2*(N:ℝ)^3)
      (u₀ : ℝ) (hu₀ : u₀∈Icc (-1:ℝ) 1) (len : ℝ) (hlen : len∈Icc 0 (10*scD N*logScale N^2/(logScale N^2+‖v‖))) :
      ((DDᶜ.filter fun i=>‖(Z I.a i).2‖≤logScale N^2 ∧
        ∃ u∈Icc u₀ (u₀+len),‖x+(u-u₀)•v-((Z I.a i).1+u•(Z I.a i).2)‖≤20*scD N).card:ℝ)≤2*Λ :=
    (hTubeD x v hx hv u₀ hu₀ len hlen).trans ((by ring_nf : 2*Cd*logScale N^md=2*(Cd*logScale N^md)).le.trans (mul_le_mul_of_nonneg_left (hm md (by unfold M; omega) Cd hCd.le (by unfold A; linarith)) (by norm_num : (0:ℝ)≤2)))
  obtain ⟨S,hS⟩ := contact_list_det (by omega : 8≤N) I E Z hE hZ ht hh hh1 hd hdD hD1 hNarrow hCsmall Λ (Step.regErr Cr N) Cp hΛ hδ hCp m₁
    (hPack N (by omega)) rfl Ex hEx' hGood hpos hFast' Del DD hDel' hDD' hBox hTube' hTubeD'
  change I.IsContactList E Z (Step.regErr Cr N) (C₀*Λ^2*logScale N^4) m₁ S at hS
  have hCA : C₀*A^2≤C := by unfold C; linarith
  have hCK : Kt≤C := by unfold C; nlinarith only [hCr,hC₀,mul_nonneg hC₀.le (sq_nonneg A)]
  have hCCr : Cr≤C := by unfold C; nlinarith only [hKt,mul_nonneg hC₀.le (sq_nonneg A)]
  have hCΛ : C₀*Λ^2*logScale N^4≤C*logScale N^(2*M+4) := by
    have hpwr : logScale N^(2*M+4)=(logScale N^M)^2*logScale N^4 := by
      calc
        _ = logScale N^(M*2+4) := by congr 1; omega
        _ = logScale N^(M*2)*logScale N^4 := pow_add _ _ _
        _ = _ := congrArg (fun x : ℝ=>x*logScale N^4) (pow_mul (logScale N) M 2)
    calc
      _ = (C₀*A^2)*logScale N^(2*M+4) := by rw [hpwr]; unfold Λ; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hCA (by positivity)
  have hTouch'' : (I.touched Z).card ≤ C*logScale N^(2*M+4)*pPlus (scH N) N :=
    hTouch'.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul hCK (pow_le_pow_right₀ hL (by omega : M ≤ 2*M+4)) (by positivity) (by unfold C; positivity)) (hp.trans hpp))
  have hδ' : Step.regErr Cr N≤Step.regErr C N := by
    unfold Step.regErr
    exact mul_le_mul_of_nonneg_right hCCr (by unfold scH scds powScale; positivity)

  refine ⟨hTouch'',S,?_⟩
  refine ⟨⟨hS.list.closed,hS.list.avoid,hS.list.bounded,hS.list.speed,hS.list.missing.trans (mul_le_mul_of_nonneg_right hCΛ (by change 0≤likelihoodScale N+(I.touched Z).card; positivity))⟩,
    fun i hi u hu back=>(hS.error i hi u hu back).trans hδ',hS.visit,?_,?_,?_,?_⟩
  · intro u hu x; exact ⟨(hS.ball u hu x).1.trans hCΛ,fun back=>(hS.ball u hu x).2 back |>.trans hCΛ⟩
  · intro u hu x; exact ⟨(hS.small_ball u hu x).1.trans hCΛ,fun back=>(hS.small_ball u hu x).2 back |>.trans hCΛ⟩
  · intro i hi
    have hq : 0≤charge N := by unfold RepulsiveChaos.charge; positivity
    have h := mul_le_mul_of_nonneg_right hCΛ (show 0≤I.h*charge N/I.d^3 by positivity)
    exact ⟨(hS.rows i hi).1.trans h,fun back=>((hS.rows i hi).2 back).trans h⟩
  · exact hS.omitted.trans (mul_le_mul_of_nonneg_right hCΛ (by change 0≤likelihoodScale N+(I.touched Z).card; positivity))
end ChaosF.Proofs
