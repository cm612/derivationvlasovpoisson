module
public import ChaosF.Gen.DensBasicE
public import ChaosF.Section7.Proofs.CurReceiverDisplacement
public import ChaosF.Section7.Proofs.CurShiftAcceleration

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Filter S6 S7
open scoped Topology
set_option backward.isDefEq.respectTransparency false

/-- A continuous force on an open interval has a continuously
differentiable twice-integrated displacement there. -/
theorem cur_shift_primitive_deriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [SecondCountableTopology E] {f : ℝ→E} {l r a b : ℝ}
    (hf : ContinuousOn f (Ioo l r)) (hab : a≤b) (hwin : Icc a b⊆Ioo l r) :
    (∀ t∈Icc a b,HasDerivAt (fun q=>∫ u in a..q,(q-u) • f u) (∫ u in a..t,f u) t) ∧
    ContinuousOn (fun t=>deriv (fun q=>∫ u in a..q,(q-u) • f u) t) (Icc a b) := by
  let g := fun u : ℝ=>u • f u
  let X := fun t : ℝ=>∫ u in a..t,(t-u) • f u
  let V := fun t : ℝ=>∫ u in a..t,f u
  have hg : ContinuousOn g (Ioo l r) := continuousOn_id.smul hf
  have hd (t : ℝ) (ht : t∈Ioo l r) : HasDerivAt X (V t) t := by
    have ha : a∈Ioo l r := hwin ⟨le_rfl,hab⟩
    have hsub {q : ℝ} (hq : q∈Ioo l r) : uIcc a q⊆Ioo l r := by
      intro z hz
      rw [mem_uIcc] at hz
      rcases hz with ⟨h₁,h₂⟩|⟨h₁,h₂⟩ <;> exact ⟨by linarith [ha.1,hq.1],by linarith [ha.2,hq.2]⟩
    have he : X =ᶠ[𝓝 t] fun q=>q • V q-∫ u in a..q,g u := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with q hq
      unfold X V
      simp_rw [sub_smul]
      change (∫ u in a..q,q • f u-g u)=_
      have hqI : IntervalIntegrable (fun u=>q • f u) volume a q :=
        (((continuousOn_const.smul hf).mono (hsub hq)).intervalIntegrable)
      rw [intervalIntegral.integral_sub hqI ((hg.mono (hsub hq)).intervalIntegrable),intervalIntegral.integral_smul]
    have h₁ : HasDerivAt V (f t) t := intervalIntegral.integral_hasDerivAt_right
      ((hf.mono (hsub ht)).intervalIntegrable) (hf.stronglyMeasurableAtFilter isOpen_Ioo t ht)
      (hf.continuousAt (isOpen_Ioo.mem_nhds ht))
    have h₂ := intervalIntegral.integral_hasDerivAt_right ((hg.mono (hsub ht)).intervalIntegrable)
      (hg.stronglyMeasurableAtFilter isOpen_Ioo t ht) (hg.continuousAt (isOpen_Ioo.mem_nhds ht))
    have hD := ((hasDerivAt_id t).smul h₁).sub h₂
    change HasDerivAt (fun q=>q • V q-∫ u in a..q,g u) (t • f t+(1:ℝ) • V t-g t) t at hD
    have hD' : HasDerivAt (fun q=>q • V q-∫ u in a..q,g u) (V t) t := by
      simpa only [g,id_eq,one_smul,add_sub_cancel_left] using hD
    exact hD'.congr_of_eventuallyEq he
  refine ⟨fun t ht=>hd t (hwin ht),?_⟩
  have hV (t : ℝ) (ht : t∈Icc a b) : ContinuousWithinAt V (Icc a b) t := by
    have ha : a∈Ioo l r := hwin ⟨le_rfl,hab⟩
    have hsub : uIcc a t⊆Ioo l r := by
      rw [uIcc_of_le ht.1]
      exact fun u hu=>hwin ⟨hu.1,hu.2.trans ht.2⟩
    exact (intervalIntegral.integral_hasDerivAt_right ((hf.mono hsub).intervalIntegrable)
      (hf.stronglyMeasurableAtFilter isOpen_Ioo t (hwin ht))
      (hf.continuousAt (isOpen_Ioo.mem_nhds (hwin ht)))).continuousAt.continuousWithinAt
  exact (show ContinuousOn V (Icc a b) from hV).congr (fun t ht=>(hd t (hwin ht)).deriv)

set_option maxHeartbeats 650000 in
theorem cur_shift_frozen_deriv {F : Pred} {N : ℕ} (L : Restart N) (P : Prof) (χ : ℝ→ℝ)
    (hχ : RadialCutoff χ) (Bs : ℕ→ℝ) (T pad Cf cf Λ : ℝ)
    (hF : F.Setup L.I.a P Bs T pad Cf cf N) (hL : L.Ok F Λ) (Z : Config N) (i j : Fin N) :
    (∀ t∈Icc L.I.a L.I.b,HasDerivAt (Tcur F L χ Z i j) (deriv (Tcur F L χ Z i j) t) t) ∧
      ContinuousOn (deriv (Tcur F L χ Z i j)) (Icc L.I.a L.I.b) := by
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
  have hEc := dns_reference_clamped_field hF.env.data clamp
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
  refine ⟨?_,hC⟩
  intro t ht
  have H := hD t ht
  change HasDerivAt (Tcur F L χ Z i j) (∫ u in L.I.a..t,FF u) t at H
  rw [H.deriv]
  exact H

end ChaosF.Proofs
