module
public import ChaosF.Section7.Proofs.CurShiftFineCondition
public import ChaosF.Section7.Proofs.CurShiftMomentProduct
public import ChaosF.Section7.Proofs.CurShiftLocalMean

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory S6 S7 Classical
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false

/-- Coarse envelope times a local third-source kernel. The third
kernel may depend on both the coarse and actual marks, but it never
uses the varying fine endpoint. -/
noncomputable def curShiftLocalW (F : Pred) {N : ℕ} (L : Restart N) (U Cf : ℝ)
    (K : (Phase×Pos)→(Phase×Pos)→ℝ≥0∞) (p : Config N×(Fin N→Pos)) (i j k : Fin N) : ℝ≥0∞ :=
  (if curCoarseVisit F L (7*scRf N) U Cf (p.1 i) (p.1 j) then 1 else 0)*
    K (p.1 i,p.2 i) (p.1 k,p.2 k)

set_option maxHeartbeats 800000 in
/-- Products of the three-label weighted coarse envelopes and actual
fine indicators, for disjoint triples. Conditional probing varies
only the fine endpoint j while the third-source factor is frozen.
The mean is the product of the local coarse-visit and source masses. -/
theorem cur_shift_weight_moment {F : Pred} {N n : ℕ} (L : Restart N) (P : Prof)
    (Bs : ℕ→ℝ) (T pad Cf cf Λ : ℝ) (hF : F.Setup L.I.a P Bs T pad Cf cf N)
    (hL : L.Ok F Λ) (hP : P.Ok) (χ : ℝ→ℝ) (hχ : RadialCutoff χ) (hε : 0<F.E.ε N)
    (hexp : Real.exp (max 1 Cf*scTau N)≤2)
    (hsmall : 4*scTau N+2*((8748*max 0 (Bs 1)+364)/gz 1 N+6*Cf*scTau N^2)≤1/4)
    (hτ : 2*scTau N≤1/2) (hsv : 2*Cf*scTau N≤scBf N/8)
    (hs : 2*Cf*scTau N+2*(scRf N/scTau N)≤scBf N/2)
    (hrspace : 16*scRf N≤scBf N) (hρ : 2*scRho N≤scRf N)
    (B r U : ℝ) (hr : 0<r) (hrρ : r≤scRho N)
    (hh : 0<L.I.h) (hB : 2*B≤scRf N) (hBv : 2*B≤L.I.h*scBf N/8)
    (D Dh : ℝ) (hD : 0≤D) (hDh : 0≤Dh) (hU : 0<U)
    (hhat : IsProbabilityMeasure (F.hatLaw N L.I.a))
    (hprob : ∀ z,IsProbabilityMeasure (F.offLaw N L.I.a z))
    (hμ : F.hatLaw N L.I.a≤ENNReal.ofReal Dh • markLaw F.E.f L.I.a)
    (hdens : ∀ z ξ,ENNReal.ofReal (F.offDens N L.I.a z ξ)≤ENNReal.ofReal D)
    (hunit : ∀ z ξ,1<‖ξ‖ → ENNReal.ofReal (F.offDens N L.I.a z ξ)=0)
    (K : (Phase×Pos)→(Phase×Pos)→ℝ≥0∞) (hKm : Measurable (Function.uncurry K))
    (mK : ℝ≥0∞) (hKmean : ∀ z,∫⁻ z',K z z' ∂curJointMarkLaw F N L.I.a≤mK)
    (M : Fin n→Fin 3→Fin N) (hM : Function.Injective (Function.uncurry M))
    (frozen : Bool) :
    let C := ENNReal.ofReal (D*(202*(1+4*Real.pi/3)*24^3)*(r/scRf N)^2)
    let R := 7*scRf N
    let mV := ENNReal.ofReal (16*Dh*coarseMassK Cf cf*(R^3+L.I.h*R^2*(U+Cf*L.I.h)))
    ∫⁻ p,∏ e : Fin n,(if curShiftFine F L χ B r frozen p (M e 0) (M e 1) then 1 else 0)*
      curShiftLocalW F L U Cf K p (M e 0) (M e 1) (M e 2) ∂curJointLaw F N L.I.a≤(C*mV*mK)^n := by
  classical
  intro C R mV
  let s := L.I.a
  let μ := curJointMarkLaw F N s
  letI := cur_joint_mark_prob s P hP Bs T pad Cf cf hF hhat hprob
  letI := hhat
  let A := fun (e : Fin n) p=>if curShiftFine F L χ B r frozen p (M e 0) (M e 1) then (1:ℝ≥0∞) else 0
  let W := fun (e : Fin n) p=>curShiftLocalW F L U Cf K p (M e 0) (M e 1) (M e 2)
  let S := fun e : Fin n=>Finset.univ.image (M e)
  let j : Fin n↪Fin N := ⟨fun e=>M e 1,fun e d he=>congrArg Prod.fst (hM (show (Function.uncurry M) (e,1)=(Function.uncurry M) (d,1) from he))⟩
  let p := fun i : Fin N=>i∈Set.range j
  have hS (e d : Fin n) (hne : e≠d) : Disjoint (S e) (S d) := by
    rw [Finset.disjoint_left]
    intro i hi hd
    obtain ⟨a,_,ha⟩ := Finset.mem_image.mp hi
    obtain ⟨b,_,hb⟩ := Finset.mem_image.mp hd
    exact hne (congrArg Prod.fst (hM (show (Function.uncurry M) (e,a)=(Function.uncurry M) (d,b) from ha.trans hb.symm)))
  have hAm (e : Fin n) : Measurable (A e) := Measurable.ite
    (cur_shift_fine_meas L P Bs T pad Cf cf Λ hF hL χ hχ hε B r frozen _ _) measurable_const measurable_const
  let V := fun z z' : Phase×Pos=>if curCoarseVisit F L R U Cf z.1 z'.1 then (1:ℝ≥0∞) else 0
  have hpair : Measurable (fun p : (Phase×Pos)×(Phase×Pos)=>(p.1.1,p.2.1)) := measurable_fst.fst.prodMk measurable_snd.fst
  have hVm : Measurable (Function.uncurry V) := by
    change Measurable (fun p : (Phase×Pos)×(Phase×Pos)=>if p∈(fun p : (Phase×Pos)×(Phase×Pos)=>(p.1.1,p.2.1)) ⁻¹' {p : Phase×Phase | curCoarseVisit F L R U Cf p.1 p.2} then (1:ℝ≥0∞) else 0)
    exact Measurable.ite ((cur_coarse_visit_meas L P Bs T pad Cf cf Λ hF hL R U).preimage hpair) measurable_const measurable_const
  have hWm (e : Fin n) : Measurable (W e) := by
    let X := fun (p : Config N×(Fin N→Pos)) (i : Fin N)=>(p.1 i,p.2 i)
    have hX (i : Fin N) : Measurable (fun p : Config N×(Fin N→Pos)=>X p i) :=
      ((measurable_pi_apply i).comp measurable_fst).prodMk ((measurable_pi_apply i).comp measurable_snd)
    change Measurable (fun p : Config N×(Fin N→Pos)=>(Function.uncurry V ∘ (fun p=>(X p (M e 0),X p (M e 1)))) p * (Function.uncurry K ∘ (fun p=>(X p (M e 0),X p (M e 2)))) p)
    exact (hVm.comp ((hX (M e 0)).prodMk (hX (M e 1)))).mul (hKm.comp ((hX (M e 0)).prodMk (hX (M e 2))))
  have hWdep (e : Fin n) (X Y : Fin N→Phase×Pos) (h : ∀ i∈S e,X i=Y i) :
      W e (fun i=>(X i).1,fun i=>(X i).2)=W e (fun i=>(Y i).1,fun i=>(Y i).2) := by
    unfold W curShiftLocalW
    simp only
    have h0 := h (M e 0) (Finset.mem_image_of_mem _ (Finset.mem_univ 0))
    have h1 := h (M e 1) (Finset.mem_image_of_mem _ (Finset.mem_univ 1))
    have h2 := h (M e 2) (Finset.mem_image_of_mem _ (Finset.mem_univ 2))
    simp only [h0,h1,h2]
  have hfreeze (e : Fin n) (Zh : Config N) (x y : Fin N→Pos) (h : ∀ i,¬p i→x i=y i) :
      W e (Zh,x)=W e (Zh,y) := by
    have h0 : ¬p (M e 0) := by
      rintro ⟨d,hd⟩
      have H := congrArg Prod.snd (hM (show (Function.uncurry M) (d,1)=(Function.uncurry M) (e,0) from hd))
      norm_num at H
    have h2 : ¬p (M e 2) := by
      rintro ⟨d,hd⟩
      have H := congrArg Prod.snd (hM (show (Function.uncurry M) (d,1)=(Function.uncurry M) (e,2) from hd))
      norm_num at H
    unfold W curShiftLocalW
    simp only [h _ h0,h _ h2]
  have hVmean (z : Phase×Pos) : ∫⁻ z',V z z' ∂μ≤mV := by
    let E := {z' : Phase | curCoarseVisit F L R U Cf z.1 z'}
    have hpair' : Measurable (fun y : Phase=>(z.1,y)) := measurable_const.prodMk measurable_id
    have hE : MeasurableSet E := by
      change MeasurableSet ((fun y : Phase=>(z.1,y)) ⁻¹' {p : Phase×Phase | curCoarseVisit F L R U Cf p.1 p.2})
      exact (cur_coarse_visit_meas L P Bs T pad Cf cf Λ hF hL R U).preimage hpair'
    have hmap := cur_joint_mark_hat s P hP Bs T pad Cf cf hF hhat hprob
    have H := lintegral_map (measurable_one.indicator hE) (measurable_fst : Measurable (Prod.fst : Phase×Pos→Phase)) (μ:=μ)
    change (∫⁻ y,E.indicator (1 : Phase→ℝ≥0∞) y ∂μ.map Prod.fst)=∫⁻ y,V z y ∂μ at H
    rw [←H,hmap,lintegral_indicator_one hE]
    exact cur_coarse_visit_prob L P Bs T pad Cf cf Λ hF hL hh R U (by unfold R; exact mul_pos (by norm_num) (Real.rpow_pos_of_pos (by exact_mod_cast (show 0<N by have := hF.two; omega)) _)) hU _ Dh hDh hμ z.1
  have hmean (e : Fin n) : ∫⁻ X,W e X ∂curJointLaw F N s≤mV*mK := by
    rw [cur_joint_product_lintegral s P hP Bs T pad Cf cf hF hhat hprob _ (hWm e)]
    have hne (a b : Fin 3) (h : a≠b) : M e a≠M e b := fun he=>h (congrArg Prod.snd (hM (show (Function.uncurry M) (e,a)=(Function.uncurry M) (e,b) from he)))
    change (∫⁻ X : Fin N→Phase×Pos,V (X (M e 0)) (X (M e 1))*K (X (M e 0)) (X (M e 2))
      ∂(Measure.pi fun _ : Fin N=>μ))≤_
    exact cur_shift_two_leaf_mean μ V K hVm hKm mV mK hVmean hKmean (M e 0) (M e 1) (M e 2)
      (hne 0 1 (by decide)) (hne 0 2 (by decide)) (hne 1 2 (by decide))
  have hcond (Zh : Config N) (u : {i : Fin N // ¬p i}→Pos) :
      ∫⁻ v : {i : Fin N // p i}→Pos,∏ e,A e (Zh,(MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin N=>Pos) p).symm (v,u))
      ∂(Measure.pi fun i : {i : Fin N // p i}=>F.offLaw N s (Zh i))≤∏ _e : Fin n,C := by
    let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin N=>Pos) p
    let X := fun d : Fin n=>(M d 1,M d 0)
    have hX : IsMatching X := arr_probe_matching M hM
    let V := fun d : Fin n=>{v : {i : Fin N // p i}→Pos |
      curShiftFine F L χ B r frozen (Zh,e.symm (v,u)) (M d 0) (M d 1)}
    have hVm (d : Fin n) : MeasurableSet (V d) :=
      (cur_shift_fine_meas L P Bs T pad Cf cf Λ hF hL χ hχ hε B r frozen _ _).preimage
        (measurable_const.prodMk (e.symm.measurable.comp (measurable_id.prodMk measurable_const)))
    have heq : (fun v : {i : Fin N // p i}→Pos=>∏ d,A d (Zh,e.symm (v,u)))=
      fun v=>∏ d,(V d).indicator (1 : ({i : Fin N // p i}→Pos)→ℝ≥0∞) v := by
      funext v
      exact Finset.prod_congr rfl (fun d _=>by unfold A V; rw [Set.indicator_apply]; rfl)
    rw [heq,cur_indicator_product _ _ hVm,Finset.prod_const,Finset.card_univ,Fintype.card_fin,←ENNReal.ofReal_pow (by positivity [Real.pi_pos])]
    have H := cur_fine_conditional_product L P Bs T pad Cf cf Λ hF hL hP χ hχ hε hexp hsmall hτ hsv hs hrspace hρ
      B r hr hrρ hh hB hBv X hX j (fun _=>rfl) frozen Zh u D hD hprob hdens hunit
    refine (measure_mono ?_).trans H
    intro v hv
    have hv' (d : Fin n) := Set.mem_iInter.mp hv d
    exact fun d=>(cur_shift_fine_symm L χ B r frozen (Zh,e.symm (v,u)) (M d 0) (M d 1)).mp (hv' d)
  have H := cur_shift_moment_product s P hP Bs T pad Cf cf hF hhat hprob S hS p A W hAm hWm hWdep hfreeze
    (fun _=>C) (fun _=>mV*mK) (fun Zh u=>by
      have H := hcond Zh u
      convert H using 1 <;> congr 1 <;> congr 1 <;> try exact Subsingleton.elim _ _) hmean
  refine H.trans_eq ?_
  rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin,mul_assoc]

end ChaosF.Proofs
