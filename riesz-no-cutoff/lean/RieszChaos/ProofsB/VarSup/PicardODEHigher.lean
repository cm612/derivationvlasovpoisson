module

public import RieszChaos.ProofsB.VarSup.PicardODEFirst
public import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-! # Control the highest derivatives by a linear integral estimate

Adapted from the InfoData estimates for PerturbActualTopJet, PerturbSignedTopJet, PerturbFlowProjectionJet, PerturbFlowProjectionWindow, PerturbWeightedTopComp, PerturbJointTransportQuant.
-/

@[expose] public section
namespace RieszChaos.ProofsB.VarSupPicard

section
open Set MeasureTheory
open scoped ContDiff Interval

theorem actual_top_jet {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] [CompleteSpace X] (U : Set X) (hU : IsOpen U)
    {t D : ℝ} (ht : 0≤t) (hD : 1≤D) (k : ℕ) (hk : 2≤k)
    (F Ψ : ℝ→X→X) (a : ℝ→ℝ)
    (ha : ContinuousOn a (Icc 0 t)) (han : ∀ r∈Icc 0 t,0≤a r)
    (hmap : ∀ r∈Icc 0 t,MapsTo (Ψ r) U U)
    (hF : ∀ r∈Icc 0 t,ContDiffOn ℝ k (F r) U)
    (hΨ : ∀ r∈Icc 0 t,ContDiffOn ℝ k (Ψ r) U)
    (hFc : ∀ j≤k,ContinuousOn (fun q : ℝ×X=>iteratedFDeriv ℝ j (F q.1) q.2) (Icc 0 t×ˢ U))
    (hΨc : ∀ j≤k,ContinuousOn (fun q : ℝ×X=>iteratedFDeriv ℝ j (Ψ q.1) q.2) (Icc 0 t×ˢ U))
    (hself : ∀ x∈U,Ψ t x=x)
    (hderiv : ∀ x∈U,∀ r∈Icc 0 t,HasDerivAt (fun u=>Ψ u x) (F r (Ψ r x)) r)
    (hlo : ∀ r∈Icc 0 t,∀ x∈U,∀ j : ℕ,1≤j→j<k→
      ‖iteratedFDeriv ℝ j (Ψ r) x‖≤D ∧ ‖iteratedFDeriv ℝ j (F r) x‖≤D)
    (hb : ∀ r∈Icc 0 t,∀ x∈U,‖iteratedFDeriv ℝ k (F r) x‖≤a r) :
    let K := (Fintype.card (OrderedFinpartition k):ℝ)*D^(k+1)
    ∀ r∈Icc 0 t,∀ x∈U,‖iteratedFDeriv ℝ k (Ψ r) x‖≤
      (∫ u in 0..t,K*(1+a u))*Real.exp (K*(t-r)) := by
  dsimp only
  have hzero (x : X) : iteratedFDeriv ℝ k (id : X→X) x=0 := by
    obtain ⟨k',hk'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k≠0)
    subst k
    rw [iteratedFDeriv_succ_eq_comp_right,show fderiv ℝ (id : X→X)=fun _=>ContinuousLinearMap.id ℝ X from funext fun _=>fderiv_id]
    simp only [Function.comp_apply,iteratedFDeriv_const_of_ne (by omega : k'≠0),Pi.zero_apply,map_zero]
  have H := backward_flow_integral ht k U U hU hU id Ψ Ψ F contDiff_id.contDiffOn
    hself hderiv hmap hΨ hF hΨc hFc
  intro r hr x hx
  have hcont : ContinuousOn (fun u=>‖iteratedFDeriv ℝ k (Ψ u) x‖) (Icc 0 t) := by
    have hc : ContinuousOn (fun u=>iteratedFDeriv ℝ k (Ψ u) x) (Icc 0 t) :=
      (hΨc k le_rfl).comp (continuous_id.prodMk continuous_const).continuousOn
        (fun u hu=>⟨hu,hx⟩)
    exact hc.norm
  exact backward_top_jet_bound k hk ht hD F Ψ x a ha han
    (fun u hu=>⟨(hΨ u hu).contDiffAt (hU.mem_nhds hx),(hF u hu).contDiffAt (hU.mem_nhds (hmap u hu hx))⟩)
    (fun u hu j hj hjk=>⟨(hlo u hu x hx j hj hjk).1,(hlo u hu (Ψ u x) (hmap u hu hx) j hj hjk).2⟩)
    (fun u hu=>hb u hu _ (hmap u hu hx)) hcont
    (fun u hu=>by simpa only [hzero,norm_zero,zero_add] using H u hu k le_rfl x hx) r hr

end

section
open Set MeasureTheory
open scoped ContDiff Interval

theorem signed_actual_top_jet {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] [CompleteSpace X] (U : Set X) (hU : IsOpen U)
    {t D : ℝ} (ht : 0≤t) (hD : 1≤D) (k : ℕ) (hk : 2≤k)
    (F Ψ : ℝ→X→X) (a : ℝ→ℝ) (σ : ℝ) (hσ : |σ|=1)
    (ha : ContinuousOn a (Icc 0 t)) (han : ∀ r∈Icc 0 t,0≤a r)
    (hmap : ∀ r∈Icc (-t) t,MapsTo (Ψ r) U U)
    (hF : ∀ r∈Icc (-t) t,ContDiffOn ℝ k (F r) U)
    (hΨ : ∀ r∈Icc (-t) t,ContDiffOn ℝ k (Ψ r) U)
    (hFc : ∀ j≤k,ContinuousOn (fun q : ℝ×X=>iteratedFDeriv ℝ j (F q.1) q.2) (Icc (-t) t×ˢ U))
    (hΨc : ∀ j≤k,ContinuousOn (fun q : ℝ×X=>iteratedFDeriv ℝ j (Ψ q.1) q.2) (Icc (-t) t×ˢ U))
    (hself : ∀ x∈U,Ψ (σ*t) x=x)
    (hderiv : ∀ x∈U,∀ r∈Icc (-t) t,HasDerivAt (fun u=>Ψ u x) (F r (Ψ r x)) r)
    (hlo : ∀ r∈Icc 0 t,∀ x∈U,∀ j : ℕ,1≤j→j<k→
      ‖iteratedFDeriv ℝ j (Ψ (σ*r)) x‖≤D ∧ ‖iteratedFDeriv ℝ j (F (σ*r)) x‖≤D)
    (hb : ∀ r∈Icc 0 t,∀ x∈U,‖iteratedFDeriv ℝ k (F (σ*r)) x‖≤a r) :
    let K := (Fintype.card (OrderedFinpartition k):ℝ)*D^(k+1)
    ∀ r∈Icc 0 t,∀ x∈U,‖iteratedFDeriv ℝ k (Ψ (σ*r)) x‖≤
      (∫ u in 0..t,K*(1+a u))*Real.exp (K*(t-r)) := by
  dsimp only
  have hsmap (r : ℝ) (hr : r∈Icc 0 t) : σ*r∈Icc (-t) t := by
    apply abs_le.mp
    rw [abs_mul,hσ,one_mul,abs_of_nonneg hr.1]
    exact hr.2
  obtain ⟨hF',hFc',hFnorm⟩ := reflect_timed_jets k U hU ht F hF hFc σ hσ
  obtain ⟨hΨc',hderiv'⟩ := reverse_clock k U ht Ψ Ψ F hΨc hderiv σ hσ
  exact actual_top_jet U hU ht hD k hk (fun r x=>σ • F (σ*r) x) (fun r=>Ψ (σ*r)) a
    ha han (fun r hr=>hmap _ (hsmap r hr)) hF' (fun r hr=>hΨ _ (hsmap r hr))
    hFc' hΨc' hself hderiv'
    (fun r hr x hx j hj hjk=>⟨(hlo r hr x hx j hj hjk).1,
      (hFnorm j hjk.le r hr x hx).trans_le (hlo r hr x hx j hj hjk).2⟩)
    (fun r hr x hx=>(hFnorm k le_rfl r hr x hx).trans_le (hb r hr x hx))

end

section
open Set
open scoped ContDiff

theorem flow_projection_jet {I P X : Type} [TopologicalSpace I]
    [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup X] [NormedSpace ℝ X]
    (r : ℕ) (s : Set P) (hs : IsOpen s)
    (ψ : I→P×X→X)
    (hreg : ∀ t,ContDiffOn ℝ r (fun q : P×X=>(q.1,ψ t q)) (s×ˢ univ))
    (hc : ∀ j≤r,ContinuousOn (fun q : I×(P×X)=>iteratedFDeriv ℝ j
      (fun p : P×X=>(p.1,ψ q.1 p)) q.2) (univ×ˢ (s×ˢ univ))) :
    (∀ t,ContDiffOn ℝ r (ψ t) (s×ˢ univ)) ∧
    (∀ j≤r,ContinuousOn (fun q : I×(P×X)=>iteratedFDeriv ℝ j (ψ q.1) q.2) (univ×ˢ (s×ˢ univ))) ∧
    ∀ t (q : P×X),1≤r→q.1∈s→‖iteratedFDeriv ℝ 1 (fun p : P×X=>(p.1,ψ t p)) q‖≤
      max 1 ‖fderiv ℝ (ψ t) q‖ := by
  let V := P×X
  let U := s×ˢ (univ : Set X)
  let g := fun t (q : V)=>(q.1,ψ t q)
  let L : V→L[ℝ] V := ContinuousLinearMap.id ℝ V
  let M : V→L[ℝ] X := ContinuousLinearMap.snd ℝ P X
  have hL : ‖L‖≤1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro q; change ‖q‖≤1*‖q‖; rw [one_mul]
  have hM : ‖M‖≤1 := ContinuousLinearMap.norm_snd_le _ _ _
  have H := timed_linear_jets r U (hs.prod isOpen_univ) g hreg hc L M hL hM
  dsimp only at H
  have he : L ⁻¹' U=U := rfl
  rw [he] at H
  refine ⟨H.1,H.2.1,?_⟩
  intro t q hr hq
  have hψ : ContDiffAt ℝ r (ψ t) q := (H.1 t).contDiffAt ((hs.prod isOpen_univ).mem_nhds ⟨hq,mem_univ _⟩)
  rw [iteratedFDeriv_prodMk contDiff_fst.contDiffAt hψ (by exact_mod_cast hr)]
  apply (multilinear_prod_bound _ _).trans
  rw [norm_iteratedFDeriv_one,norm_iteratedFDeriv_one,
    show (Prod.fst : V→P)=⇑(ContinuousLinearMap.fst ℝ P X) from rfl,ContinuousLinearMap.fderiv]
  exact max_le_max (ContinuousLinearMap.norm_fst_le _ _ _) le_rfl

end

section
open Set
open scoped ContDiff

theorem flow_projection_window {I P X : Type} [TopologicalSpace I]
    [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup X] [NormedSpace ℝ X]
    (r : ℕ) (J : Set I) (s : Set P) (hs : IsOpen s)
    (ψ : I→P×X→X)
    (hreg : ∀ t∈J,ContDiffOn ℝ r (fun q : P×X=>(q.1,ψ t q)) (s×ˢ univ))
    (hc : ∀ j≤r,ContinuousOn (fun q : I×(P×X)=>iteratedFDeriv ℝ j
      (fun p : P×X=>(p.1,ψ q.1 p)) q.2) (J×ˢ (s×ˢ univ))) :
    (∀ t∈J,ContDiffOn ℝ r (ψ t) (s×ˢ univ)) ∧
    (∀ j≤r,ContinuousOn (fun q : I×(P×X)=>iteratedFDeriv ℝ j (ψ q.1) q.2) (J×ˢ (s×ˢ univ))) ∧
    ∀ t∈J,∀ q : P×X,1≤r→q.1∈s→‖iteratedFDeriv ℝ 1 (fun p : P×X=>(p.1,ψ t p)) q‖≤
      max 1 ‖fderiv ℝ (ψ t) q‖ := by
  let V := P×X
  let U := s×ˢ (univ : Set X)
  let f := fun (t : J)=>ψ t
  have H := flow_projection_jet r s hs f (fun t=>hreg t t.property)
    (fun j hj=>(hc j hj).comp (continuous_subtypeVal.prodMap continuous_id).continuousOn
      (fun q hq=>⟨q.1.property,hq.2⟩))
  refine ⟨fun t ht=>H.1 ⟨t,ht⟩,?_,fun t ht=>H.2.2 ⟨t,ht⟩⟩
  intro j hj
  rw [continuousOn_iff_continuous_domRestrict]
  let L : (J×ˢ U : Set (I×V))→(univ×ˢ U : Set (J×V)) :=
    fun q=>⟨(⟨q.1.1,q.2.1⟩,q.1.2),mem_univ _,q.2.2⟩
  have hL : Continuous L := ((continuous_fst.comp continuous_subtypeVal).subtype_mk
      (fun q=>q.2.1) |>.prodMk (continuous_snd.comp continuous_subtypeVal)).subtype_mk _
  exact ((continuousOn_iff_continuous_domRestrict.mp (H.2.1 j hj)).comp hL)

end

section
open Set Finset
open scoped ContDiff

theorem weighted_comp_linear_top {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {k : ℕ} (hk : 2≤k) {φ : E→F} {f : F→G} (x : E)
    (hφ : ContDiffAt ℝ k φ x) (hf : ContDiffAt ℝ k f (φ x))
    (W D A : ℝ) (hW : 0<W) (hD : 1≤D) (_hA : 0≤A) (hAD : A≤D)
    (hφb : ∀ j : ℕ,1≤j→j<k→‖iteratedFDeriv ℝ j φ x‖≤D)
    (hfb : ∀ j : ℕ,1≤j→j≤k→W*‖iteratedFDeriv ℝ j f (φ x)‖≤A) :
    W*‖iteratedFDeriv ℝ k (f ∘ φ) x‖≤
      (Fintype.card (OrderedFinpartition k):ℝ)*D^(k+1)*(1+‖iteratedFDeriv ℝ k φ x‖+A) := by
  let g := fun y=>W • f y
  have hg : ContDiffAt ℝ k g (φ x) := contDiffAt_const.smul hf
  have hnorm (j : ℕ) (hj : j≤k) :
      ‖iteratedFDeriv ℝ j g (φ x)‖=W*‖iteratedFDeriv ℝ j f (φ x)‖ := by
    unfold g
    rw [iteratedFDeriv_const_smul_apply' (hf.of_le (by exact_mod_cast hj)),norm_smul,Real.norm_eq_abs,abs_of_pos hW]
  have H := comp_linear_top hk x hφ hg hD hφb (fun j hj hjk=>by
    rw [hnorm j hjk.le]
    exact (hfb j hj hjk.le).trans hAD)
  have he : (g ∘ φ)=fun y=>W • (f ∘ φ) y := rfl
  rw [he,iteratedFDeriv_const_smul_apply' (hf.comp x hφ),norm_smul,Real.norm_eq_abs,abs_of_pos hW,hnorm k le_rfl] at H
  exact H.trans (mul_le_mul_of_nonneg_left (add_le_add_right (hfb k (by omega) le_rfl) _) (by positivity))

theorem weighted_comp_first {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {φ : E→F} {f : F→G} (x : E)
    (hφ : DifferentiableAt ℝ φ x) (hf : DifferentiableAt ℝ f (φ x))
    (W A : ℝ) (hW : 0≤W) (hfb : W*‖fderiv ℝ f (φ x)‖≤A) :
    W*‖fderiv ℝ (f ∘ φ) x‖≤A*‖fderiv ℝ φ x‖ := by
  rw [fderiv_comp x hf hφ]
  exact (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) hW).trans
    (by rw [←mul_assoc]; exact mul_le_mul_of_nonneg_right hfb (norm_nonneg _))

end

section
open Set Finset
open scoped ContDiff

theorem joint_transport_top {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (k : ℕ) (hk : 2≤k) (s : Set P) (hs : IsOpen s)
    (f : P×Phase→ℝ) (Ψ : P×Phase→P×Phase)
    (hf : ContDiffOn ℝ k f (s×ˢ univ))
    (hΨ : ContDiffOn ℝ k Ψ (s×ˢ univ))
    (hmap : MapsTo Ψ (s×ˢ univ) (s×ˢ univ))
    {A D B : ℝ} (hA : 0≤A) (hD : 1≤D) (hAD : A≤D) (_hB : 0≤B)
    (hinit : ∀ j≤k,∀ q : P×Phase,q.1∈s→japaneseBracket q.2^10*‖iteratedFDeriv ℝ j f q‖≤A)
    (hlo : ∀ q : P×Phase,q.1∈s→∀ j : ℕ,1≤j→j<k→‖iteratedFDeriv ℝ j Ψ q‖≤D)
    (hcomp : ∀ q : P×Phase,q.1∈s→japaneseBracket q.2≤B*japaneseBracket (Ψ q).2) :
    ∀ q : P×Phase,q.1∈s→japaneseBracket q.2^10*‖iteratedFDeriv ℝ k (f∘Ψ) q‖≤
      B^10*((Fintype.card (OrderedFinpartition k):ℝ)*D^(k+1))*
        (1+‖iteratedFDeriv ℝ k Ψ q‖+A) := by
  intro q hq
  let U := s×ˢ (univ : Set Phase)
  have hU : IsOpen U := hs.prod isOpen_univ
  have hq' : q∈U := ⟨hq,mem_univ _⟩
  have hΨq : Ψ q∈U := hmap hq'
  have H := weighted_comp_linear_top hk q (hΨ.contDiffAt (hU.mem_nhds hq'))
    (hf.contDiffAt (hU.mem_nhds hΨq)) (japaneseBracket (Ψ q).2^10) D A
    (pow_pos (japaneseBracket_pos _) _) hD hA hAD (hlo q hq)
    (fun j hj hjk=>hinit j hjk _ hΨq.1)
  have hweight : japaneseBracket q.2^10≤B^10*japaneseBracket (Ψ q).2^10 := by
    rw [←mul_pow]
    exact pow_le_pow_left₀ (japaneseBracket_pos q.2).le (hcomp q hq) _
  calc
    _ ≤ (B^10*japaneseBracket (Ψ q).2^10)*‖iteratedFDeriv ℝ k (f∘Ψ) q‖ :=
      mul_le_mul_of_nonneg_right hweight (norm_nonneg _)
    _ = B^10*(japaneseBracket (Ψ q).2^10*‖iteratedFDeriv ℝ k (f∘Ψ) q‖) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left H (by positivity)).trans_eq (by ring)

theorem joint_transport_first {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (s : Set P) (hs : IsOpen s) (f : P×Phase→ℝ) (Ψ : P×Phase→P×Phase)
    (hf : ContDiffOn ℝ 1 f (s×ˢ univ))
    (hΨ : ContDiffOn ℝ 1 Ψ (s×ˢ univ))
    (hmap : MapsTo Ψ (s×ˢ univ) (s×ˢ univ))
    {A B : ℝ} (_hA : 0≤A) (hB : 0≤B)
    (hinit : ∀ q : P×Phase,q.1∈s→japaneseBracket q.2^10*‖iteratedFDeriv ℝ 1 f q‖≤A)
    (hcomp : ∀ q : P×Phase,q.1∈s→japaneseBracket q.2≤B*japaneseBracket (Ψ q).2) :
    ∀ q : P×Phase,q.1∈s→japaneseBracket q.2^10*‖iteratedFDeriv ℝ 1 (f∘Ψ) q‖≤
      B^10*A*‖iteratedFDeriv ℝ 1 Ψ q‖ := by
  intro q hq
  let U := s×ˢ (univ : Set Phase)
  have hU : IsOpen U := hs.prod isOpen_univ
  have hq' : q∈U := ⟨hq,mem_univ _⟩
  have hΨq : Ψ q∈U := hmap hq'
  have hweight : japaneseBracket q.2^10≤B^10*japaneseBracket (Ψ q).2^10 := by
    rw [←mul_pow]
    exact pow_le_pow_left₀ (japaneseBracket_pos q.2).le (hcomp q hq) _
  have H := weighted_comp_first q
    ((hΨ.contDiffAt (hU.mem_nhds hq')).differentiableAt (by norm_num))
    ((hf.contDiffAt (hU.mem_nhds hΨq)).differentiableAt (by norm_num))
    (japaneseBracket (Ψ q).2^10) A (by positivity)
    (by simpa only [norm_iteratedFDeriv_one] using hinit (Ψ q) hΨq.1)
  simp only [norm_iteratedFDeriv_one]
  calc
    _ ≤ (B^10*japaneseBracket (Ψ q).2^10)*‖fderiv ℝ (f∘Ψ) q‖ :=
      mul_le_mul_of_nonneg_right hweight (norm_nonneg _)
    _ = B^10*(japaneseBracket (Ψ q).2^10*‖fderiv ℝ (f∘Ψ) q‖) := by ring
    _ ≤ B^10*(A*‖fderiv ℝ Ψ q‖) := mul_le_mul_of_nonneg_left H (pow_nonneg hB 10)
    _ = _ := by ring

end

end RieszChaos.ProofsB.VarSupPicard
