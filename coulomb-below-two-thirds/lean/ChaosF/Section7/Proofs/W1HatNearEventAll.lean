module
public import ChaosF.Section7.Proofs.W1NearEventGrid
public import ChaosF.Section7.Proofs.W1HatNearEvent
public import ChaosF.Section7.Proofs.W1HatNearTreeClass
public import ChaosF.Section7.Proofs.W1HatNearTripleClass
public import ChaosF.Section7.Proofs.W1HatEncEvent
public import ChaosF.Section7.Proofs.CurShiftDensityBounds
public import ChaosF.Section7.Proofs.HatTestsPullback
public import ChaosF.Section6.Proofs.CurrentOffGoodAnd
public import ChaosF.Section6.Proofs.CurrentProbabilityCore

@[expose] public section
namespace ChaosF.Proofs
open Set Finset MeasureTheory ChaosF.S6 ChaosF.S7 Classical

set_option maxHeartbeats 750000 in
/-- A single event, one set of omitted labels, all the tests simultaneously.
No choice of retained receiver list enters this event. -/
theorem w1_hat_near_event_all (P : Prof) (hP : P.Ok) (Bs : ℕ→ℝ) (T pad Cf cf κ a : ℝ)
    (hκ : 1≤κ) (ha : 0<a) (χ : ℝ→ℝ) (hχ : RadialCutoff χ) :
    ∃ C : ℝ,0<C ∧ ∃ m N₀ : ℕ,∀ (F : Pred) (N : ℕ) (L : Restart N) (K : ℕ) (s : ℝ),
      N₀≤N→F.Setup L.I.a P Bs T pad Cf cf N→∀ {Λ : ℝ},OutRestart P F L Λ→(K:ℝ)≤5*Real.log N+2→
      F.α≤s→s+L.I.h≤F.α+scTau N→0<L.I.h→0<dPlus L.I.h N→0<F.E.ε N→
      F.OffGood N L.I.a a fun Zh ξ=>let Z:=shift Zh ξ; let Y:=w1HatY F L χ Zh Z
        ∃ O : Finset (Fin N),(O.card:ℝ)≤C*logScale N^m*likelihoodScale N∧
          W1HatNearEvent F L false Z Y K s κ (C*logScale N^m) O∧
          (∀ z∈Icc (F.E.ε N) (scRho N),∀ i j,i∉O→j∉O→Fine F L false Z Y κ z (Icc L.I.b L.T') i j→
            ∃ t∈Icc F.α F.θ,‖(F.rel L.I.a Z i j t).1‖≤20*scRf N) := by
  obtain ⟨Cc,hCc,Nc,hcat⟩ := w1_near_cat_grid P hP Bs T pad Cf cf (2*(a+1+1)) (by linarith)
  obtain ⟨Ct,hCt,mt,Nt,htree⟩ := w1_hat_near_tree_class P hP Bs T pad Cf cf κ (a+1+1) hκ (by linarith) 9 8192 4 χ hχ
  obtain ⟨Cp,hCp,mp,Np,htriple⟩ := w1_hat_near_triple_class P hP Bs T pad Cf cf κ (a+1+1) hκ (by linarith) 9 8192 4 χ hχ
  obtain ⟨Cg,hCg,mg,Ng,hgeom⟩ := w1_hat_enc_event P hP Bs T pad Cf cf κ χ hχ hκ (a+1+1) (by linarith)
  obtain ⟨_,_,_,_,Nd,hden⟩ := cur_shift_density_bounds P hP Bs T pad Cf cf
  let C := 8192*Cc+Ct+Cp+Cg
  let m := 7+mt+mp+mg
  refine ⟨C,by unfold C; positivity,m,Nc+Nt+Np+Ng+Nd+200,?_⟩
  intro F N L K s hN hF Λ hOut hK hs hsend hh hdp hε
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
  have htree := htree F N L (by omega) hF ⟨_,hOut⟩ (W1NearGrid K)
    hcard.1 hcard.2 c t₁ t₂ y u v w hc htreepar
  have htriple := htriple F N L (by omega) hF ⟨_,hOut⟩ (W1NearGrid K)
    hcard.1 hcard.2 t₁ t₂ v w htr
  obtain ⟨hhat,hprob,hpos,_,_,_,_⟩ := hden F N L.I.a (by omega) hF
  have hcatOff := hat_tests_pullback L.I.a (a+1+1) P hP Bs T pad Cf cf hF hhat hprob hpos Gc hGc _ hc'
  have hgeom := hgeom F N L (by omega) hF ⟨_,hOut⟩
  have ht := current_offgood_and (a:=a+1) hp hcatOff htree
  have hq := current_offgood_and (a:=a+1) hp htriple hgeom
  obtain ⟨G,hG,hgood,Gh,hGh,hGhprob,hconf⟩ := current_offgood_and hp ht hq
  refine ⟨G,hG,?_,Gh,hGh,hGhprob,hconf⟩
  intro p hp'
  let Z := shift p.1 p.2
  have hY : w1HatY F L χ p.1 (shift p.1 p.2) = arr_hat_y F L χ p.1 (shift p.1 p.2) := by
    funext i j t
    rfl
  obtain ⟨⟨⟨Oc,hOc,hcZ⟩,Ot,hOt,htZ⟩,⟨Op,hOp,hpZ⟩,Og,hOg,hgZ⟩ := hgood p hp'
  let O := ((Oc∪Ot)∪Op)∪Og
  have hOcO : Oc⊆O := fun i hi=>mem_union_left _ (mem_union_left _ (mem_union_left _ hi))
  have hOtO : Ot⊆O := fun i hi=>mem_union_left _ (mem_union_left _ (mem_union_right _ hi))
  have hOpO : Op⊆O := fun i hi=>mem_union_left _ (mem_union_right _ hi)
  have hOgO : Og⊆O := fun i hi=>mem_union_right _ hi
  have hmono (k : ℕ) (hk : k≤m) : logScale N^k≤logScale N^m := pow_le_pow_right₀ hLog hk
  have hcardO : (O.card:ℝ)≤(Oc.card:ℝ)+Ot.card+Op.card+Og.card := by
    have h₁ : ((Oc∪Ot).card:ℝ)≤(Oc.card:ℝ)+Ot.card := by exact_mod_cast card_union_le Oc Ot
    have h₂ : (((Oc∪Ot)∪Op).card:ℝ)≤((Oc∪Ot).card:ℝ)+Op.card := by exact_mod_cast card_union_le (Oc∪Ot) Op
    have h₃ : (O.card:ℝ)≤(((Oc∪Ot)∪Op).card:ℝ)+Og.card := by exact_mod_cast card_union_le ((Oc∪Ot)∪Op) Og
    linarith
  have hm7 : 7≤m := by unfold m; omega
  have hmt : mt≤m := by unfold m; omega
  have hmp : mp≤m := by unfold m; omega
  have hmg : mg≤m := by unfold m; omega
  have hm3 : 3≤m := by omega
  have hm2 : 2≤m := by omega
  have hA₁ : Cc*logScale N^3≤C*logScale N^m := by
    exact mul_le_mul (by unfold C; linarith) (hmono 3 hm3) (by positivity) (by unfold C; positivity)
  have hA₂ : Ct*logScale N^2≤C*logScale N^m := by
    exact mul_le_mul (by unfold C; linarith) (hmono 2 hm2) (by positivity) (by unfold C; positivity)
  have hA₃ : Cp*logScale N^2≤C*logScale N^m := by
    exact mul_le_mul (by unfold C; linarith) (hmono 2 hm2) (by positivity) (by unfold C; positivity)
  have hO : (O.card:ℝ)≤C*logScale N^m*likelihoodScale N := by
    refine hcardO.trans ((add_le_add (add_le_add (add_le_add hOc hOt) hOp) hOg).trans ?_)
    calc
      _ ≤ 8192*Cc*logScale N^m*likelihoodScale N+Ct*logScale N^m*likelihoodScale N+Cp*logScale N^m*likelihoodScale N+Cg*logScale N^m*likelihoodScale N := by
        gcongr <;> first | exact hmono _ hm7 | exact hmono _ hmt | exact hmono _ hmp | exact hmono _ hmg | unfold likelihoodScale; positivity
      _ = _ := by unfold C; ring
  refine ⟨O,hO,⟨?_ ,?_ ,?_⟩,?_⟩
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
      obtain ⟨hi,hf,hq⟩ := hQ x hx
      refine ⟨hi, ?_, ?_⟩
      · rw [← hY]
        exact hf
      · simpa [Step.from',t₁,t₂,y,u,v,w,k] using hq) D hD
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
    have h := hpZ k z hz S (fun x hx i hi=>hS x hx i (hOpO hi)) (by
      intro x hx
      obtain ⟨hi,hf,hq⟩ := hQ x hx
      refine ⟨hi, ?_, ?_⟩
      · rw [← hY]
        exact hf
      · simpa [Step.from',t₁,t₂,v,w,k] using hq) D hD
    have htEq : t₂ k-t₁ k=L.I.h := by unfold t₁ t₂; ring
    rw [htEq] at h
    refine h.trans ?_
    have hv0 := (w1_near_vw_valid F L f hε hh hdp).1
    have hw0 := (w1_near_vw_valid F L f hε hh hdp).2.1
    dsimp [v,w,k] at *
    gcongr

  · intro z hz i j hi hj hf
    exact hgZ z hz i (fun h=>hi (hOgO h)) j (fun h=>hj (hOgO h)) hf

end ChaosF.Proofs
