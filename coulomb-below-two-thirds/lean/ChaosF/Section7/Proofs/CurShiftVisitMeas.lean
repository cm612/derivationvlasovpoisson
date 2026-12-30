module
public import ChaosF.Gen.DensBasicE
public import ChaosF.Section7.Proofs.CurShiftFrozenDeriv
public import ChaosF.Section6.Proofs.XvalMeas
public import ChaosF.Section7.Proofs.ArrProbeFineMeas

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory S6 S7
set_option backward.isDefEq.respectTransparency false

/-- The frozen prefix displacement is measurable in all coarse marks
at each time of the current interval. -/
theorem cur_frozen_meas {F : Pred} {N : ℕ} (L : Restart N) (P : Prof) (Bs : ℕ→ℝ)
    (T pad Cf cf Λ : ℝ) (hF : F.Setup L.I.a P Bs T pad Cf cf N) (hL : L.Ok F Λ)
    (χ : ℝ→ℝ) (hχ : RadialCutoff χ) (hε : 0<F.E.ε N) (i j : Fin N) (t : ℝ)
    (ht : t∈Icc L.I.a L.I.b) : Measurable (fun Zh : Config N=>Tcur F L χ Zh i j t) := by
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
  have hE := dns_reference_clamped_field hF.env.data k
    (RepulsiveChaos.tpClamp_continuous _) (fun u=>hwin _ (RepulsiveChaos.tpClamp_mem hF.env.data.T_pos.le u))
  let g := fun p : Config N×ℝ=>(t-p.2) • (charge N • ∑ l∈(Finset.univ.erase i).erase j,K ((path p i).1-(path p l).1) -
    ChaosF.E F.E.f (k p.2) (path p i).1)
  have hg : Measurable g := (measurable_const.sub measurable_snd).smul
    (((show Measurable (fun _ : Config N×ℝ=>charge N) from measurable_const).smul
      (Finset.measurable_sum _ fun l _=>hKc.measurable.comp ((hp i).fst.sub (hp l).fst))).sub
      (hE.measurable.comp (measurable_snd.prodMk (hp i).fst)))
  have H := xv_integral_meas g hg L.I.a (fun _ : Config N=>t) measurable_const (fun _=>ht.1)
  have he : (fun Zh : Config N=>∫ u in L.I.a..t,g (Zh,u))=fun Zh=>Tcur F L χ Zh i j t := by
    funext Zh
    unfold Tcur
    apply intervalIntegral.integral_congr
    intro u hu
    rw [uIcc_of_le ht.1] at hu
    have hu' : u∈Icc 0 F.E.T :=
      ⟨hF.ok.start.trans (hL.start.trans hu.1),hu.2.trans (ht.2.trans (hL.suffix.trans (hL.stop.trans hF.ok.stop)))⟩
    simp only [g,path,xv_path_eq L.I.a _ (Zh,u) hu',k,RepulsiveChaos.tpClamp_of_mem hu',K,Pred.rel,Prod.fst_sub]
  rwa [he] at H

/-- Joint measurable fast-visit predicate for the frozen comparison,
including the true predictor case. The compact interval is essential
for the non-strict radius inequality. -/
theorem cur_frozen_visit_meas {F : Pred} {N : ℕ} (L : Restart N) (P : Prof) (Bs : ℕ→ℝ)
    (T pad Cf cf Λ : ℝ) (hF : F.Setup L.I.a P Bs T pad Cf cf N) (hL : L.Ok F Λ)
    (χ : ℝ→ℝ) (hχ : RadialCutoff χ) (hε : 0<F.E.ε N) (i j : Fin N) (r : ℝ) :
    MeasurableSet {p : Config N×(Fin N→Pos) | scBf N<‖(F.rel L.I.a (shift p.1 p.2) i j F.α).2‖ ∧
      ∃ t∈Icc L.I.a L.I.b,‖ycur F L χ p.1 (shift p.1 p.2) i j t‖≤r} := by
  let Z := fun p : Config N×(Fin N→Pos)=>shift p.1 p.2
  have hZ : Measurable Z := by unfold Z shift; fun_prop
  have hfast : MeasurableSet {p : Config N×(Fin N→Pos) | scBf N<‖(F.rel L.I.a (Z p) i j F.α).2‖} :=
    measurableSet_lt measurable_const (((xv_speed_meas L.I.a i j P Bs T pad Cf cf hF).comp hZ).norm)
  let J := Icc L.I.a L.I.b
  let f := fun (p : Config N×(Fin N→Pos)) t=> -‖ycur F L χ p.1 (Z p) i j t‖
  have hf (t : ℝ) (ht : t∈J) : Measurable (fun p=>f p t) := by
    have ht' : t∈Icc 0 F.E.T :=
      ⟨hF.ok.start.trans (hL.start.trans ht.1),ht.2.trans (hL.suffix.trans (hL.stop.trans hF.ok.stop))⟩
    have hp : Measurable (fun p : Config N×(Fin N→Pos)=>(F.rel L.I.a (Z p) i j t).1) := by
      have H := (xv_rel_meas L.I.a i j P Bs T pad Cf cf hF).comp (hZ.prodMk (measurable_const (a:=t)))
      have he : (fun p : Config N×(Fin N→Pos)=>xvRel (F:=F) L.I.a i j (Z p,t))=fun p=>F.rel L.I.a (Z p) i j t :=
        funext fun p=>xv_rel_eq L.I.a i j (Z p,t) ht'
      change Measurable (fun p : Config N×(Fin N→Pos)=>xvRel (F:=F) L.I.a i j (Z p,t)) at H
      rw [he] at H
      exact H.fst
    exact (((hp.add ((cur_frozen_meas L P Bs T pad Cf cf Λ hF hL χ hχ hε i j t ht).comp measurable_fst)).sub
      ((cur_frozen_meas L P Bs T pad Cf cf Λ hF hL χ hχ hε j i t ht).comp measurable_fst)).norm).neg
  have hfc (p : Config N×(Fin N→Pos)) : ContinuousOn (f p) J := by
    have hwin (t : ℝ) (ht : t∈J) : t∈paddedWindow F.E.T pad :=
      ⟨by linarith [hF.ok.start,hL.start,ht.1,hF.env.data.pad_pos],by linarith [hF.ok.stop,hL.suffix,hL.stop,ht.2,hF.env.data.pad_pos]⟩
    have ha := hwin L.I.a ⟨le_rfl,hL.order⟩
    have hpath (i : Fin N) : ContinuousOn (F.path L.I.a (Z p) i) J :=
      fun t ht=>(hF.env.flow.deriv _ ha t (hwin t ht) _).continuousAt.continuousWithinAt
    obtain ⟨hi,_⟩ := cur_shift_frozen_deriv L P χ hχ Bs T pad Cf cf Λ hF hL p.1 i j
    obtain ⟨hj,_⟩ := cur_shift_frozen_deriv L P χ hχ Bs T pad Cf cf Λ hF hL p.1 j i
    exact ((((hpath i).sub (hpath j)).fst.add (fun t ht=>(hi t ht).continuousAt.continuousWithinAt)).sub
      (fun t ht=>(hj t ht).continuousAt.continuousWithinAt)).norm.neg
  have hs := xv_sup_meas hL.order f hf hfc
  have he : {p | ∃ t∈J,‖ycur F L χ p.1 (Z p) i j t‖≤r}={p | -r≤sSup ((f p) '' J)} := by
    ext p
    obtain ⟨t,ht,hm⟩ := isCompact_Icc.exists_isMaxOn ⟨L.I.a,le_rfl,hL.order⟩ (hfc p)
    have hb := (isCompact_Icc.image_of_continuousOn (hfc p)).bddAbove
    have hmax : sSup ((f p) '' J)=f p t := le_antisymm
      (csSup_le (Set.image_nonempty.mpr ⟨t,ht⟩) (by rintro v ⟨u,hu,rfl⟩; exact hm hu))
      (le_csSup hb ⟨t,ht,rfl⟩)
    rw [show (p∈{p | -r≤sSup ((f p) '' J)}) ↔ -r≤sSup ((f p) '' J) from Iff.rfl,hmax]
    constructor
    · rintro ⟨u,hu,hv⟩
      have H := hm hu
      change -‖ycur F L χ p.1 (Z p) i j u‖≤f p t at H
      linarith
    · intro h
      exact ⟨t,ht,by change -‖ycur F L χ p.1 (Z p) i j t‖≥ -r at h; linarith⟩
  change MeasurableSet ({p | scBf N<‖(F.rel L.I.a (Z p) i j F.α).2‖}∩{p | ∃ t∈J,‖ycur F L χ p.1 (Z p) i j t‖≤r})
  rw [he]
  exact hfast.inter (measurableSet_le measurable_const hs)

end ChaosF.Proofs
