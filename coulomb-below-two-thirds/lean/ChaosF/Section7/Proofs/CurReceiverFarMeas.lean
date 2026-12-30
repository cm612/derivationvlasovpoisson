module
public import ChaosF.Gen.DensBasicE
public import ChaosF.Section7.Proofs.CurReceiverFarInstant
public import ChaosF.Section7.Proofs.CurReceiverBadTime
public import ChaosF.Section7.Proofs.CurReceiverBadPrefix
public import ChaosF.Section7.Proofs.CurReceiverConfidence
public import ChaosF.Section7.Proofs.CurCapScale
public import ChaosF.Section6.Proofs.CoarseLawTransport
public import ChaosF.Section7.Proofs.OutFarRow
public import ChaosF.Section6.Proofs.PiAdd

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory S6 S7 Filter
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false

noncomputable def curFarRow (F : Pred) {N : ℕ} (L : Restart N) (χ : ℝ→ℝ) (p : ℝ×Config N) (i : Fin N) : Pos :=
  let R := scD N*likelihoodScale N^(1/3:ℝ)
  let t := min L.I.b (max L.I.a p.1)
  (∑ j∈Finset.univ.erase i,charge N • outForce χ F.E.ζ (F.E.ε N) R ((F.E.φ t L.I.a (p.2 i)).1-(F.E.φ t L.I.a (p.2 j)).1)) -
    ChaosF.E F.E.f t (F.E.φ t L.I.a (p.2 i)).1

set_option maxHeartbeats 500000 in
theorem cur_far_row_meas {F : Pred} {N : ℕ} (L : Restart N) (P : Prof) (Bs : ℕ→ℝ)
    (T pad Cf cf Λ : ℝ) (hF : F.Setup L.I.a P Bs T pad Cf cf N) (hL : L.Ok F Λ)
    (χ : ℝ→ℝ) (hχ : RadialCutoff χ) (hε : 0<F.E.ε N) (i : Fin N) :
    Measurable (fun p=>curFarRow F L χ p i) := by
  let R := scD N*likelihoodScale N^(1/3:ℝ)
  let q := charge N
  let K := outForce χ F.E.ζ (F.E.ε N) R
  let k := fun t : ℝ=>min L.I.b (max L.I.a t)
  have hk (t : ℝ) : k t∈Icc L.I.a L.I.b := ⟨le_min hL.order (le_max_left _ _),min_le_left _ _⟩
  have hk' (t : ℝ) (ht : t∈Icc L.I.a L.I.b) : k t=t := by simp [k,max_eq_right ht.1,min_eq_right ht.2]
  have hwin (t : ℝ) (ht : t∈Icc L.I.a L.I.b) : t∈paddedWindow F.E.T pad :=
    ⟨by linarith [hF.ok.start,hL.start,ht.1,hF.env.data.pad_pos],by linarith [hF.ok.stop,hL.suffix,hL.stop,ht.2,hF.env.data.pad_pos]⟩
  have haW := hwin L.I.a ⟨le_rfl,hL.order⟩
  let path := fun p : ℝ×Config N=>fun i=>F.E.φ (k p.1) L.I.a (p.2 i)
  have hpc (i : Fin N) : Continuous (fun p : ℝ×Config N=>path p i) := by
    let Q := fun p : ℝ×Config N=>(k p.1,L.I.a,p.2 i)
    have hQ : Continuous Q := (continuous_const.min (continuous_const.max continuous_fst)).prodMk
      (continuous_const.prodMk ((continuous_apply i).comp continuous_snd))
    have hQc := hF.env.flow.joint_continuous.comp (hQ.continuousOn (s:=Set.univ))
      (fun p _=>show Q p∈_ from ⟨hwin _ (hk _),haW,mem_univ _⟩)
    exact continuousOn_univ.mp hQc
  let Y := fun p : ℝ×Config N=>fun i=>
    (∑ j∈Finset.univ.erase i,q • K ((path p i).1-(path p j).1))-ChaosF.E F.E.f (k p.1) (path p i).1
  have hKc : Continuous K := by
    unfold K
    -- exterior force = smooth radial multiplier times continuous core.
    have he : outForce χ F.E.ζ (F.E.ε N) R =
      fun x=> (1-χ (‖x‖/(R/4))) • coreForce F.E.ζ (F.E.ε N) x := by
      funext x; exact xt_out_factor _ _ _ _ _
    rw [he]
    exact (continuous_const.sub (hχ.smooth.continuous.comp (continuous_norm.div_const _))).smul (pi_core_continuous hF.env.cut hε)
  have hfield := dns_reference_clamped_field hF.env.data k
    (continuous_const.min (continuous_const.max continuous_id)) (fun t=>hwin _ (hk t))
  have hpair (j : Fin N) : Measurable (fun p : ℝ×Config N=>q • K ((path p i).1-(path p j).1)) := by
    have hpos : Measurable (fun p : ℝ×Config N=>(path p i).1-(path p j).1) :=
      (hpc i).measurable.fst.sub (hpc j).measurable.fst
    have hm := hKc.measurable.comp hpos
    exact (show Measurable (fun _ : ℝ×Config N=>q) from measurable_const).smul hm
  have hsum : Measurable (fun p : ℝ×Config N=>∑ j∈Finset.univ.erase i,q • K ((path p i).1-(path p j).1)) :=
    Finset.measurable_sum _ fun j _=>hpair j
  have he : Measurable (fun p : ℝ×Config N=>ChaosF.E F.E.f (k p.1) (path p i).1) := by
    have hm : Measurable (fun p : ℝ×Config N=>(p.1,(path p i).1)) := measurable_fst.prodMk (hpc i).measurable.fst
    have H := hfield.measurable.comp hm
    exact H
  have hYm : Measurable (fun p=>Y p i) := hsum.sub he
  exact hYm

end ChaosF.Proofs
