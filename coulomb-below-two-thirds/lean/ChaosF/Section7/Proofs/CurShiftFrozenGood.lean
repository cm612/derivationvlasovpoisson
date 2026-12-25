module
public import ChaosF.Section7.Proofs.CurShiftVisitMeas

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory S6 S7
set_option backward.isDefEq.respectTransparency false

set_option maxHeartbeats 650000 in
theorem cur_shift_frozen_deriv_eq {F : Pred} {N : ℕ} (L : Restart N) (P : Prof) (χ : ℝ→ℝ)
    (hχ : RadialCutoff χ) (Bs : ℕ→ℝ) (T pad Cf cf Λ : ℝ)
    (hF : F.Setup L.I.a P Bs T pad Cf cf N) (hL : L.Ok F Λ) (Z : Config N) (i j : Fin N) :
    ∀ t∈Icc L.I.a L.I.b,deriv (Tcur F L χ Z i j) t=
      ∫ u in L.I.a..t,curFrozenAcc F L χ Z i j u := by
  have hε : 0<F.E.ε N := Real.rpow_pos_of_pos (by exact_mod_cast (show 0<N from by have := hF.two; omega)) _
  let q := charge N
  let r := rCur L
  let l := -pad/2
  let u := F.E.T+pad/2
  let W := Ioo l u
  have hW : W⊆paddedWindow F.E.T pad := fun v hv=>⟨by dsimp [W,l] at hv; linarith [hv.1,hF.env.data.pad_pos],by dsimp [W,u] at hv; linarith [hv.2,hF.env.data.pad_pos]⟩
  have hI : Icc L.I.a L.I.b⊆W := fun v hv=>⟨by dsimp [W,l]; linarith [hv.1,hF.ok.start,hL.start,hF.env.data.pad_pos],by dsimp [W,u]; linarith [hv.2,hF.ok.stop,hL.suffix,hL.stop,hF.env.data.pad_pos]⟩
  have haW := hW (hI ⟨le_rfl,hL.order⟩)
  have hpath (k : Fin N) : ContinuousOn (F.path L.I.a Z k) W := fun v hv=>
    (hF.env.flow.deriv _ haW v (hW hv) _).continuousAt.continuousWithinAt
  have hKc (d : ℝ) : Continuous (outForce χ F.E.ζ (F.E.ε N) d) := by
    have he : outForce χ F.E.ζ (F.E.ε N) d=fun x=>(1-χ (‖x‖/(d/4))) • coreForce F.E.ζ (F.E.ε N) x := by funext x; exact xt_out_factor _ _ _ _ _
    rw [he]
    exact (continuous_const.sub (hχ.smooth.continuous.comp (continuous_norm.div_const _))).smul (pi_core_continuous hF.env.cut hε)
  let K := fun k v=>outForce χ F.E.ζ (F.E.ε N) r (F.rel L.I.a Z i k v).1
  let E := fun v=>ChaosF.E F.E.f v (F.path L.I.a Z i v).1
  let clamp := fun v : ℝ=>min u (max l v)
  have hlu : l≤u := by dsimp [l,u]; linarith [hF.ok.start,hF.ok.stop,hF.ok.order,hF.env.data.pad_pos]
  have hclamp (v : ℝ) : clamp v∈paddedWindow F.E.T pad := by
    have hlow : l≤clamp v := le_min hlu (le_max_left _ _)
    have hhigh : clamp v≤u := min_le_left _ _
    dsimp [l] at hlow
    dsimp [u] at hhigh
    exact ⟨by linarith [hF.env.data.pad_pos],by linarith [hF.env.data.pad_pos]⟩
  have hEc := RepulsiveChaos.reference_clamped_field hF.env.data.toRepulsive clamp
    (continuous_const.min (continuous_const.max continuous_id)) hclamp
  have hE : ContinuousOn E W := by
    apply (hEc.continuousOn.comp (continuousOn_id.prodMk (hpath i).fst) (fun _ _=>mem_univ _)).congr
    intro v hv
    have hEq : clamp v=v := by unfold clamp; rw [max_eq_right hv.1.le,min_eq_right hv.2.le]
    simp [E,hEq]
  have hKW (k : Fin N) : ContinuousOn (K k) W := (hKc r).comp_continuousOn ((hpath i).sub (hpath k)).fst
  let FF := fun v=>q • ∑ k∈(Finset.univ.erase i).erase j,K k v-E v
  have hsum : ContinuousOn (fun v=>∑ k∈(Finset.univ.erase i).erase j,K k v) W :=
    continuousOn_finsetSum _ fun k _=>hKW k
  have hsumq : ContinuousOn (fun v=>q • ∑ k∈(Finset.univ.erase i).erase j,K k v) W :=
    (show ContinuousOn (fun _ : ℝ=>q) W from continuousOn_const).smul hsum
  have hFF : ContinuousOn FF W := hsumq.sub hE
  obtain ⟨hD,hC⟩ := cur_shift_primitive_deriv hFF hL.order hI
  intro t ht
  exact (hD t ht).deriv

theorem cur_frozen_deriv_meas {F : Pred} {N : ℕ} (L : Restart N) (P : Prof) (Bs : ℕ→ℝ)
    (T pad Cf cf Λ : ℝ) (hF : F.Setup L.I.a P Bs T pad Cf cf N) (hL : L.Ok F Λ)
    (χ : ℝ→ℝ) (hχ : RadialCutoff χ) (hε : 0<F.E.ε N) (i j : Fin N) (t : ℝ)
    (ht : t∈Icc L.I.a L.I.b) : Measurable (fun Zh : Config N=>deriv (Tcur F L χ Zh i j) t) := by
  let k := RepulsiveChaos.tpClamp F.E.T
  have hwin (t : ℝ) (ht : t∈Icc 0 F.E.T) : t∈paddedWindow F.E.T pad :=
    ⟨by linarith [ht.1,hF.env.data.pad_pos],by linarith [ht.2,hF.env.data.pad_pos]⟩
  let path := fun p : Config N×ℝ=>fun i=>xvPath (F:=F) L.I.a i p
  have hp (i : Fin N) : Measurable (fun p : Config N×ℝ=>path p i) :=
    xv_path_meas L.I.a i P Bs T pad Cf cf hF
  let K := outForce χ F.E.ζ (F.E.ε N) (rCur L)
  have hKc : Continuous K := by
    unfold K
    have he : outForce χ F.E.ζ (F.E.ε N) (rCur L) = fun x=>(1-χ (‖x‖/(rCur L/4))) • coreForce F.E.ζ (F.E.ε N) x :=
      funext fun x=>xt_out_factor _ _ _ _ _
    rw [he]
    exact (continuous_const.sub (hχ.smooth.continuous.comp (continuous_norm.div_const _))).smul (pi_core_continuous hF.env.cut hε)
  have hE := RepulsiveChaos.reference_clamped_field hF.env.data.toRepulsive k
    (RepulsiveChaos.tpClamp_continuous _) (fun u=>hwin _ (RepulsiveChaos.tpClamp_mem hF.env.data.T_pos.le u))
  let g := fun p : Config N×ℝ=>charge N • ∑ l∈(Finset.univ.erase i).erase j,K ((path p i).1-(path p l).1) -
    ChaosF.E F.E.f (k p.2) (path p i).1
  have hg : Measurable g :=
    ((show Measurable (fun _ : Config N×ℝ=>charge N) from measurable_const).smul
      (Finset.measurable_sum _ fun l _=>hKc.measurable.comp ((hp i).fst.sub (hp l).fst))).sub
      (hE.measurable.comp (measurable_snd.prodMk (hp i).fst))
  have H := xv_integral_meas g hg L.I.a (fun _ : Config N=>t) measurable_const (fun _=>ht.1)
  have he : (fun Zh : Config N=>∫ u in L.I.a..t,g (Zh,u))=fun Zh=>deriv (Tcur F L χ Zh i j) t := by
    funext Zh
    rw [cur_shift_frozen_deriv_eq L P χ hχ Bs T pad Cf cf Λ hF hL Zh i j t ht]
    unfold curFrozenAcc
    apply intervalIntegral.integral_congr
    intro u hu
    rw [uIcc_of_le ht.1] at hu
    have hu' : u∈Icc 0 F.E.T :=
      ⟨hF.ok.start.trans (hL.start.trans hu.1),hu.2.trans (ht.2.trans (hL.suffix.trans (hL.stop.trans hF.ok.stop)))⟩
    simp only [g,path,xv_path_eq L.I.a _ (Zh,u) hu',k,RepulsiveChaos.tpClamp_of_mem hu',K,Pred.rel,Prod.fst_sub]
  rwa [he] at H

/-- Receiver displacement and derivative tests are genuine measurable
conditions on the hats, so the frozen probe can be restricted to
those pairs without hidden measurability assumptions. -/
theorem cur_frozen_good_meas {F : Pred} {N : ℕ} (L : Restart N) (P : Prof) (Bs : ℕ→ℝ)
    (T pad Cf cf Λ : ℝ) (hF : F.Setup L.I.a P Bs T pad Cf cf N) (hL : L.Ok F Λ)
    (χ : ℝ→ℝ) (hχ : RadialCutoff χ) (hε : 0<F.E.ε N) (i j : Fin N) (B : ℝ) :
    MeasurableSet {Zh : Config N | ∀ t∈Icc L.I.a L.I.b,
      ‖Tcur F L χ Zh i j t‖+L.I.h*‖deriv (Tcur F L χ Zh i j) t‖≤B} := by
  let J := Icc L.I.a L.I.b
  let f := fun (Zh : Config N) t=>‖Tcur F L χ Zh i j t‖+L.I.h*‖deriv (Tcur F L χ Zh i j) t‖
  have hm (t : ℝ) (ht : t∈J) : Measurable (fun Zh=>f Zh t) :=
    (cur_frozen_meas L P Bs T pad Cf cf Λ hF hL χ hχ hε i j t ht).norm.add
      (measurable_const.mul (cur_frozen_deriv_meas L P Bs T pad Cf cf Λ hF hL χ hχ hε i j t ht).norm)
  have hc (Zh : Config N) : ContinuousOn (f Zh) J := by
    obtain ⟨hd,hc⟩ := cur_shift_frozen_deriv L P χ hχ Bs T pad Cf cf Λ hF hL Zh i j
    exact ((show ContinuousOn (Tcur F L χ Zh i j) J from
      fun t ht=>(hd t ht).continuousAt.continuousWithinAt).norm).add (continuousOn_const.mul hc.norm)
  have hs := xv_sup_meas hL.order f hm hc
  have he : {Zh | ∀ t∈J,f Zh t≤B}={Zh | sSup (f Zh '' J)≤B} := by
    ext Zh
    have hne : J.Nonempty := ⟨L.I.a,le_rfl,hL.order⟩
    have hb := (isCompact_Icc.image_of_continuousOn (hc Zh)).bddAbove
    constructor
    · intro H
      exact csSup_le (Set.image_nonempty.mpr hne) (by rintro x ⟨t,ht,rfl⟩; exact H t ht)
    · intro H t ht
      exact (le_csSup hb ⟨t,ht,rfl⟩).trans H
  change MeasurableSet {Zh | ∀ t∈J,f Zh t≤B}
  rw [he]
  exact measurableSet_le hs measurable_const

end ChaosF.Proofs
