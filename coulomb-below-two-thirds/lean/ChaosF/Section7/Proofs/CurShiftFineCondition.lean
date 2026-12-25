module
public import ChaosF.Section7.Proofs.CurShiftFineEvent
public import ChaosF.Section7.Proofs.CurShiftPredFamily
public import ChaosF.Section7.Proofs.CurShiftFrozenFamily
public import ChaosF.Section7.Proofs.CurShiftConditionalVolume
public import ChaosF.Section7.Proofs.CurShiftJointLaw

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory S6 S7 Classical
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false

/-- Conditional fine-product estimate for either actual array.
Disjoint pairs are not presumed independent in the predictor case;
the joint near-identity bound is used on that entire family. -/
theorem cur_fine_conditional_product {F : Pred} {N k : ℕ} (L : Restart N) (P : Prof)
    (Bs : ℕ→ℝ) (T pad Cf cf Λ : ℝ) (hF : F.Setup L.I.a P Bs T pad Cf cf N)
    (hL : L.Ok F Λ) (hP : P.Ok) (χ : ℝ→ℝ) (hχ : RadialCutoff χ) (hε : 0<F.E.ε N)
    (hexp : Real.exp (max 1 Cf*scTau N)≤2)
    (hsmall : 4*scTau N+2*((8748*max 0 (Bs 1)+364)/gz 1 N+6*Cf*scTau N^2)≤1/4)
    (hτ : 2*scTau N≤1/2) (hsv : 2*Cf*scTau N≤scBf N/8)
    (hs : 2*Cf*scTau N+2*(scRf N/scTau N)≤scBf N/2)
    (hrspace : 16*scRf N≤scBf N) (hρ : 2*scRho N≤scRf N)
    (B r : ℝ) (hr : 0<r) (hrρ : r≤scRho N)
    (hh : 0<L.I.h) (hB : 2*B≤scRf N) (hBv : 2*B≤L.I.h*scBf N/8)
    (M : Fin k→Fin N×Fin N) (hM : IsMatching M) (j : Fin k↪Fin N) (hj : ∀ e,j e=(M e).1)
    (frozen : Bool) (Zh : Config N) (u : {i : Fin N // i∉Set.range j}→Pos)
    (D : ℝ) (hD : 0≤D)
    (hprob : ∀ z,IsProbabilityMeasure (F.offLaw N L.I.a z))
    (hdens : ∀ z ξ,ENNReal.ofReal (F.offDens N L.I.a z ξ)≤ENNReal.ofReal D)
    (hunit : ∀ z ξ,1<‖ξ‖ → ENNReal.ofReal (F.offDens N L.I.a z ξ)=0) :
    let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin N=>Pos) (fun i=>i∈Set.range j)
    let V := {x : {i : Fin N // i∈Set.range j}→Pos | ∀ d : Fin k,curShiftFine F L χ B r frozen
      (Zh,e.symm (x,u)) (M d).1 (M d).2}
    (Measure.pi fun i : {i : Fin N // i∈Set.range j}=>F.offLaw N L.I.a (Zh i)) V≤
      ENNReal.ofReal ((D*(202*(1+4*Real.pi/3)*24^3)*(r/scRf N)^2)^k) := by
  classical
  intro e V
  have hR : 0<scRf N := Real.rpow_pos_of_pos (by exact_mod_cast (show 0<N from by have := hF.two; omega)) _
  let C := 202*(1+4*Real.pi/3)*24^3*(r/scRf N)^2
  have hC : 0≤C := by unfold C; positivity [Real.pi_pos]
  have hVm : MeasurableSet V := by
    have he : V=⋂ d : Fin k,{x | curShiftFine F L χ B r frozen (Zh,e.symm (x,u)) (M d).1 (M d).2} := by
      ext x; simp [V]
    rw [he]
    exact MeasurableSet.iInter fun d=>
      (cur_shift_fine_meas L P Bs T pad Cf cf Λ hF hL χ hχ hε B r frozen (M d).1 (M d).2).preimage
      (measurable_const.prodMk (e.symm.measurable.comp (measurable_id.prodMk measurable_const)))
  let Z := curProbeBase Zh j u
  let Zx := fun x : Fin k→Pos=>shift Z (Function.extend j x 0)
  have hsplit (x : {i : Fin N // i∈Set.range j}→Pos) :
      shift Zh (e.symm (x,u))=Zx (fun d=>x ⟨j d,⟨d,rfl⟩⟩) :=
    cur_probe_base_split Zh j x u
  let A := {x : Fin k→Pos | (∀ d,‖x d‖≤1) ∧ ∀ d,
      scBf N<‖(F.rel L.I.a (Zx x) (M d).1 (M d).2 F.α).2‖ ∧
      (if frozen then ∃ t∈Icc L.I.a L.I.b,‖ycur F L χ Zh (Zx x) (M d).1 (M d).2 t‖≤2*r
      else ∃ t∈Icc L.I.a L.I.b,‖(F.dz L.I.a (Zx x) (M d).1 (M d).2 t).1‖≤2*r)}
  by_cases hV : V.Nonempty
  swap
  · rw [Set.not_nonempty_iff_eq_empty.mp hV,measure_empty]; exact bot_le
  obtain ⟨x₀,hx₀⟩ := hV
  have hb : L.I.b≤F.θ := hL.suffix.trans hL.stop
  have hA : volume A≤ENNReal.ofReal (C^k) := by
    cases frozen
    · have H := cur_pred_family_volume L.I.a L.I.b P Bs T pad Cf cf hF hb hexp hsmall hsv hs hrspace hρ r hr hrρ Z M hM j hj
      change volume {x : Fin k→Pos | _}≤_ at H
      have hC' : 202*24^3*(r/scRf N)^2≤C := by unfold C; gcongr; linarith [Real.pi_pos]
      exact H.trans (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by positivity) hC' _))
    · let y := fun d t=>Tcur F L χ Zh (M d).1 (M d).2 t-Tcur F L χ Zh (M d).2 (M d).1 t
      have hdy (d : Fin k) (t : ℝ) (ht : t∈Icc L.I.a L.I.b) :
          HasDerivAt (y d) (deriv (y d) t) t := by
        have H : HasDerivAt (y d) (deriv (Tcur F L χ Zh (M d).1 (M d).2) t-deriv (Tcur F L χ Zh (M d).2 (M d).1) t) t :=
          ((cur_shift_frozen_deriv L P χ hχ Bs T pad Cf cf Λ hF hL Zh (M d).1 (M d).2).1 t ht).sub
          ((cur_shift_frozen_deriv L P χ hχ Bs T pad Cf cf Λ hF hL Zh (M d).2 (M d).1).1 t ht)
        rw [H.deriv]; exact H
      have hyb (d : Fin k) (t : ℝ) (ht : t∈Icc L.I.a L.I.b) :
          ‖y d t‖≤scRf N ∧ ‖deriv (y d) t‖≤scBf N/8 := by
        obtain ⟨_,hi,hj,_⟩ := hx₀ d
        have h₁ := hi t ht
        have h₂ := hj t ht
        simp only [Prod.fst] at h₁ h₂
        have H := norm_sub_le (Tcur F L χ Zh (M d).1 (M d).2 t) (Tcur F L χ Zh (M d).2 (M d).1 t)
        have H₁ := mul_nonneg hh.le (norm_nonneg (deriv (Tcur F L χ Zh (M d).1 (M d).2) t))
        have H₂ := mul_nonneg hh.le (norm_nonneg (deriv (Tcur F L χ Zh (M d).2 (M d).1) t))
        have he : deriv (y d) t=deriv (Tcur F L χ Zh (M d).1 (M d).2) t-deriv (Tcur F L χ Zh (M d).2 (M d).1) t :=
          (((cur_shift_frozen_deriv L P χ hχ Bs T pad Cf cf Λ hF hL Zh (M d).1 (M d).2).1 t ht).sub
          ((cur_shift_frozen_deriv L P χ hχ Bs T pad Cf cf Λ hF hL Zh (M d).2 (M d).1).1 t ht)).deriv
        refine ⟨by change ‖Tcur F L χ Zh (M d).1 (M d).2 t-Tcur F L χ Zh (M d).2 (M d).1 t‖≤_; linarith,?_⟩
        rw [he]
        apply le_of_mul_le_mul_left _ hh
        exact (mul_le_mul_of_nonneg_left (norm_sub_le _ _) hh.le).trans (by nlinarith [h₁,h₂,hBv,norm_nonneg (Tcur F L χ Zh (M d).1 (M d).2 t),norm_nonneg (Tcur F L χ Zh (M d).2 (M d).1 t)])
      have H := cur_frozen_family_volume L.I.a L.I.b P Bs T pad Cf cf hF hL.order hb hexp hτ hsv hrspace hρ r hr hrρ Z M hM j hj y hdy hyb
      have he (x : Fin k→Pos) (d : Fin k) (t : ℝ) :
        (F.rel L.I.a (Zx x) (M d).1 (M d).2 t).1+y d t=ycur F L χ Zh (Zx x) (M d).1 (M d).2 t := by unfold ycur y; abel
      have hC' : (202*(4*Real.pi/3)*24^3)*(r/scRf N)^2≤C := by unfold C; gcongr; linarith [Real.pi_pos]
      refine (measure_mono ?_).trans (H.trans (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by positivity) hC' _)))
      rintro x ⟨hx,hvis⟩
      refine ⟨hx,?_⟩
      intro d
      obtain ⟨hfast,t,ht,hvis⟩ := hvis d
      exact ⟨hfast,t,ht,by rwa [he]⟩
  have hsub (x : {i : Fin N // i∈Set.range j}→Pos) (hx : x∈V) (hu : ∀ i,‖x i‖≤1) :
      (fun d : Fin k=>x ⟨j d,⟨d,rfl⟩⟩)∈A := by
    refine ⟨fun d=>hu _,?_⟩
    intro d
    have H := hx d
    cases frozen
    · obtain ⟨hf,t,ht,hv⟩ := H
      exact ⟨by rwa [←hsplit],t,ht,by rwa [←hsplit]⟩
    · obtain ⟨hf,_,_,t,ht,hv⟩ := H
      exact ⟨by rwa [←hsplit],t,ht,by rwa [←hsplit]⟩
  have h := cur_conditional_volume j (fun i ξ=>ENNReal.ofReal (F.offDens N L.I.a (Zh i) ξ))
    (fun i=>(cur_offdens_meas L.I.a P hP Bs T pad Cf cf hF).comp (measurable_const.prodMk measurable_id))
    (fun i=>hprob _) (ENNReal.ofReal D) (fun i ξ=>hdens _ _) (fun i ξ hξ=>hunit _ _ hξ) V hVm A _ hA hsub
  exact h.trans_eq (by rw [←ENNReal.ofReal_pow hD,←ENNReal.ofReal_mul (pow_nonneg hD _),←mul_pow]; congr 1; unfold C; ring)

end ChaosF.Proofs
