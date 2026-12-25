module

public import ChaosF.Section7.Proofs.HatPropNearTree
public import ChaosF.Section7.Proofs.HatPropNearTriple
public import ChaosF.Section7.Proofs.HatPropNearTuple
public import ChaosF.Section7.Proofs.W1NearEventAll

/-! # Common translated event for the propagation-near classes -/

@[expose] public section
namespace ChaosF.Proofs
open Set Finset MeasureTheory ChaosF.S6 ChaosF.S7 Classical
open scoped ENNReal

set_option maxHeartbeats 750000 in
/-- A single event, one set of omitted labels, all the tests simultaneously.
No choice of retained receiver list enters this event. -/
theorem w2_hat_near_event_all (P : Prof) (hP : P.Ok) (Bs : ℕ→ℝ) (T pad Cf cf κ a : ℝ)
    (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (hκ : 1≤κ) (ha : 0<a) :
    ∃ C : ℝ,0<C ∧ ∃ m N₀ : ℕ,∀ (F : Pred) (N : ℕ) (L : Restart N) (K : ℕ) (s : ℝ),
      N₀≤N→F.Setup L.I.a P Bs T pad Cf cf N→(K:ℝ)≤5*Real.log N+2→
      (∃ R, OutRestart P F L R)→
      F.α≤s→s+L.I.h≤F.α+scTau N→0<L.I.h→0<dPlus L.I.h N→0<F.E.ε N→
      F.OffGood N L.I.a a fun Zh ξ =>
        let Z := shift Zh ξ
        ∃ O : Finset (Fin N),(O.card:ℝ)≤C*logScale N^m*likelihoodScale N ∧
          W2NearEvent F L false Z (arr_hat_y F L χ Zh Z) K s κ (C*logScale N^m) O := by
  obtain ⟨Cc,hCc,Nc,hcat⟩ := w1_near_cat_grid P hP Bs T pad Cf cf (2*(a+1+1)) (by linarith)
  obtain ⟨Ct,hCt,mt,Nt,htree⟩ := w2_hat_near_tree_class P hP Bs T pad Cf cf κ (a+1+1) χ hχ hκ (by linarith) 9 8192 4
  obtain ⟨Cp,hCp,mp,Np,htriple⟩ := w2_hat_near_triple_class P hP Bs T pad Cf cf κ (a+1+1) χ hχ hκ (by linarith) 9 8192 4
  let C := 8192*Cc+Ct+Cp
  let m := 7+mt+mp
  refine ⟨C,by unfold C; positivity,m,Nc+Nt+Np+200,?_⟩
  intro F N L K s hN hF hK hout hs hsend hh hdp hε
  have hn : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hn1 : (1:ℝ)≤N := by exact_mod_cast (show 1≤N by omega)
  have hR : 0<scRf N := Real.rpow_pos_of_pos hn _
  have hτ : 0<scTau N := Real.rpow_pos_of_pos hn _
  have hR2 : scRf N≤2 := (Real.rpow_le_one_of_one_le_of_nonpos hn1 (by norm_num [eta])).trans (by norm_num)
  have hcard := w1_near_grid_card N K (by omega) hK
  have hp : 1≤likelihoodScale N := Real.one_le_rpow hn1 (by norm_num [eta])
  have hLog : 1≤logScale N := RepulsiveChaos.StepRest.step_logScale_one_le hF.two
  let t₁ := fun _ : W1NearGrid K=>s
  let t₂ := fun _ : W1NearGrid K=>s+L.I.h
  let y := fun e : W1NearGrid K=>w1NearY N K e.2.1
  let u := fun e : W1NearGrid K=>w1NearU N K e.2.1
  let v := fun e : W1NearGrid K=>w1NearV F L K e.2.2
  let w := fun e : W1NearGrid K=>w1NearW F L K e.2.2
  let c := fun e : W1NearGrid K=>(if e.1 then 2 else 0 : Fin 4)
  have hc (e : W1NearGrid K) : c e=0∨c e=2 := by unfold c; split <;> simp
  have htr (e : W1NearGrid K) : F.α≤t₁ e ∧ t₁ e≤t₂ e ∧ t₂ e≤F.α+scTau N ∧
      0<v e ∧ 0<w e ∧ v e≤(t₂ e-t₁ e)*w e := by
    obtain ⟨hv,hw,_,hvw⟩ := w1_near_vw_valid F L e.2.2 hε hh hdp
    exact ⟨hs,by unfold t₁ t₂; linarith,hsend,hv,hw,by
      unfold t₁ t₂; rw [show s+L.I.h-s=L.I.h by ring]; exact hvw⟩
  have htreepar (e : W1NearGrid K) : F.α≤t₁ e ∧ t₁ e≤t₂ e ∧ t₂ e≤F.α+scTau N ∧
      0<y e ∧ 0<u e ∧ y e≤scTau N*u e ∧ 0<v e ∧ 0<w e ∧ v e≤(t₂ e-t₁ e)*w e := by
    obtain ⟨hy,_,hu,hyu,_⟩ := w1_near_yu_valid e.2.1 hR hR2 hτ
    obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := htr e
    exact ⟨h₁,h₂,h₃,hR.trans_le hy,hu,hyu,h₄,h₅,h₆⟩
  obtain ⟨Gc,hGc,hc'⟩ := hcat F N L false K s (by omega) hF hK hs hsend hh hdp hε
  have ht' := htree F N L (by omega) hF hout (W1NearGrid K)
    hcard.1 hcard.2 c t₁ t₂ y u v w hc htreepar
  have hp' := htriple F N L (by omega) hF hout (W1NearGrid K)
    hcard.1 hcard.2 t₁ t₂ v w htr
  have hco := arr_hat_lift (a := a+1+1) hP hF hGc
  refine arr_hat_mono (arr_hat_inter (a:=a) hp (arr_hat_inter (a:=a+1) hp hco ht')
    (arr_hat_inter (a:=a+1) hp hp' hp')) ?_
  intro Zh ξ HH
  dsimp only
  let Z := shift Zh ξ
  obtain ⟨Oc,hOc,hcZ⟩ := hc' Z HH.1.1
  obtain ⟨Ot,hOt,htZ⟩ := HH.1.2
  obtain ⟨Op,hOp,hpZ⟩ := HH.2.1
  let O := (Oc∪Ot)∪Op
  have hOcO : Oc⊆O := fun i hi=>mem_union_left _ (mem_union_left _ hi)
  have hOtO : Ot⊆O := fun i hi=>mem_union_left _ (mem_union_right _ hi)
  have hOpO : Op⊆O := fun i hi=>mem_union_right _ hi
  have hmono (k : ℕ) (hk : k≤m) : logScale N^k≤logScale N^m := pow_le_pow_right₀ hLog hk
  have hcardO : (O.card:ℝ)≤(Oc.card:ℝ)+Ot.card+Op.card := by
    have h₁ : ((Oc∪Ot).card:ℝ)≤(Oc.card:ℝ)+Ot.card := by exact_mod_cast card_union_le Oc Ot
    exact (by exact_mod_cast card_union_le (Oc∪Ot) Op : (O.card:ℝ)≤(Oc∪Ot).card+Op.card).trans (add_le_add h₁ le_rfl)
  have hm7 : 7≤m := by unfold m; omega
  have hmt : mt≤m := by unfold m; omega
  have hmp : mp≤m := by unfold m; omega
  have hm3 : 3≤m := by omega
  have hm2 : 2≤m := by omega
  have hA₁ : Cc*logScale N^3≤C*logScale N^m := by
    exact mul_le_mul (by unfold C; linarith) (hmono 3 hm3) (by positivity) (by unfold C; positivity)
  have hA₂ : Ct*logScale N^2≤C*logScale N^m := by
    exact mul_le_mul (by unfold C; linarith) (hmono 2 hm2) (by positivity) (by unfold C; positivity)
  have hA₃ : Cp*logScale N^2≤C*logScale N^m := by
    exact mul_le_mul (by unfold C; linarith) (hmono 2 hm2) (by positivity) (by unfold C; positivity)
  have hO : (O.card:ℝ)≤C*logScale N^m*likelihoodScale N := by
    refine hcardO.trans ((add_le_add (add_le_add hOc hOt) hOp).trans ?_)
    calc
      _ ≤ 8192*Cc*logScale N^m*likelihoodScale N+Ct*logScale N^m*likelihoodScale N+Cp*logScale N^m*likelihoodScale N := by
        gcongr <;> first | exact hmono _ hm7 | exact hmono _ hmt | exact hmono _ hmp | unfold likelihoodScale; positivity
      _ = _ := by unfold C; ring
  refine ⟨O,hO,⟨?_ ,?_ ,?_⟩⟩
  · intro e f W hW
    obtain ⟨hrow,hpair⟩ := w1_near_cat_mono F L false Z K s _ e f Oc O hOcO (hcZ e f) W hW
    have hvol : 0≤arr_tube_vol N (y (false,e,f)) (u (false,e,f)) :=
      arr_tube_vol_nonneg (hR.le.trans (w1_near_yu_valid e hR hR2 hτ).1) _
    have hV : 0<w1NearV F L K f := (w1_near_vw_valid F L f hε hh hdp).1
    have hW' : 0<w1NearW F L K f := (w1_near_vw_valid F L f hε hh hdp).2.1
    exact ⟨hrow.trans (mul_le_mul_of_nonneg_right hA₁ (by change 0≤1+N*arr_tube_vol N (y (false,e,f)) (u (false,e,f)); positivity)),
      fun k M hM hhM=>(hpair k M hM hhM).trans (mul_le_mul_of_nonneg_right hA₁ (by
        change 0≤1+(N:ℝ)^2*arr_tube_vol N (y (false,e,f)) (u (false,e,f))*L.I.h*(_^2)*(w1NearW F L K f*min 1 (w1NearW F L K f^3))
        positivity))⟩
  · intro e f j hj z hz S hS hQ D hD
    let k : W1NearGrid K := (j=2,e,f)
    have hck : c k=j := by
      rcases hj with rfl|rfl <;> simp [c,k]
    have h := htZ k z hz S (fun x hx i hi=>hS x hx i (hOtO hi)) (by
      intro x hx
      rw [hck]
      simpa [Step.from', t₁,t₂,y,u,v,w,k] using hQ x hx) D hD
    have htEq : t₂ k-t₁ k=L.I.h := by unfold t₁ t₂; ring
    rw [htEq] at h
    refine h.trans ?_
    have hy0 : 0<w1NearY N K e := hR.trans_le (w1_near_yu_valid e hR hR2 hτ).1
    have hu0 : 0<w1NearU N K e := (w1_near_yu_valid e hR hR2 hτ).2.2.1
    have hv0 := (w1_near_vw_valid F L f hε hh hdp).1
    have hw0 := (w1_near_vw_valid F L f hε hh hdp).2.1
    dsimp [y,u,v,w,k] at *
    gcongr
  · intro f z hz S hS hQ D hD
    let k : W1NearGrid K := (false,f,f)
    have h := hpZ k z hz S (fun x hx i hi=>hS x hx i (hOpO hi)) hQ D hD
    have htEq : t₂ k-t₁ k=L.I.h := by unfold t₁ t₂; ring
    rw [htEq] at h
    refine h.trans ?_
    have hv0 := (w1_near_vw_valid F L f hε hh hdp).1
    have hw0 := (w1_near_vw_valid F L f hε hh hdp).2.1
    dsimp [v,w,k] at *
    gcongr


end ChaosF.Proofs
