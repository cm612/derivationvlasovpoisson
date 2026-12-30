module

public import RieszChaos.ProofsB.VarSup.PicardODE
public import RieszChaos.ProofsB.VarSup.PicardRecursion
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Normed.Operator.Prod
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! # First derivatives on both sides of the time origin

Adapted from the InfoData estimates for PerturbParamFlowFirst, PerturbBackwardTopJet, PerturbActualFirstJet, PerturbTimeReflection, PerturbReverseClock, PerturbSignedFirstJet.
-/

@[expose] public section
namespace RieszChaos.ProofsB.VarSupPicard

section
open Set
open scoped ContDiff

theorem fixed_parameter_first_comp {P X Y : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (F : P×X→Y) (ψ : P×X→X) (p : P×X)
    (hF : DifferentiableAt ℝ F (p.1,ψ p)) (hψ : DifferentiableAt ℝ ψ p) :
    ‖fderiv ℝ (fun q=>F (q.1,ψ q)) p‖≤
      ‖fderiv ℝ F (p.1,ψ p)‖+
      ‖(fderiv ℝ F (p.1,ψ p)).comp (ContinuousLinearMap.inr ℝ P X)‖*‖fderiv ℝ ψ p‖ := by
  let T := fderiv ℝ F (p.1,ψ p)
  let D := fderiv ℝ ψ p
  let J := (ContinuousLinearMap.fst ℝ P X).prod D
  have hJ : HasFDerivAt (fun q : P×X=>(q.1,ψ q)) J p :=
    (ContinuousLinearMap.fst ℝ P X).hasFDerivAt.prodMk hψ.hasFDerivAt
  have hd := (hF.hasFDerivAt.comp p hJ).fderiv
  have he : T.comp J=T.comp ((ContinuousLinearMap.inl ℝ P X).comp (ContinuousLinearMap.fst ℝ P X))+
      (T.comp (ContinuousLinearMap.inr ℝ P X)).comp D := by
    apply ContinuousLinearMap.ext
    intro q
    simp [J]
    have h : (q.1,D q)=((q.1,0):P×X)+(0,D q) := by simp
    rw [h,map_add]
  change ‖fderiv ℝ (F ∘ fun q : P×X=>(q.1,ψ q)) p‖≤_
  rw [hd]
  change ‖T.comp J‖≤‖T‖+‖T.comp (ContinuousLinearMap.inr ℝ P X)‖*‖D‖
  rw [he]
  refine (norm_add_le _ _).trans ?_
  apply add_le_add
  · refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    apply mul_le_of_le_one_right (norm_nonneg _)
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_mul_of_nonneg_right (ContinuousLinearMap.norm_inl_le_one _ _ _) (norm_nonneg _)).trans (by rw [one_mul]; exact ContinuousLinearMap.norm_fst_le _ _ _))
  · exact ContinuousLinearMap.opNorm_comp_le _ _

theorem fixed_parameter_partial_deriv {P X Y : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (F : P×X→Y) (p : P) (x : X) (hF : DifferentiableAt ℝ F (p,x)) :
    (fderiv ℝ F (p,x)).comp (ContinuousLinearMap.inr ℝ P X)=fderiv ℝ (fun y=>F (p,y)) x := by
  exact (hF.hasFDerivAt.comp x (hasFDerivAt_prodMk_right p x)).fderiv.symm

end

section
open Set MeasureTheory Filter
open scoped Interval ContDiff

theorem backward_top_jet_bound {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (k : ℕ) (hk : 2≤k)
    {t D : ℝ} (ht : 0≤t) (hD : 1≤D)
    (F Ψ : ℝ→E→E) (x : E) (a : ℝ→ℝ)
    (ha : ContinuousOn a (Icc 0 t)) (han : ∀ r∈Icc 0 t,0≤a r)
    (hreg : ∀ r∈Icc 0 t,ContDiffAt ℝ k (Ψ r) x ∧ ContDiffAt ℝ k (F r) (Ψ r x))
    (hlo : ∀ r∈Icc 0 t,∀ j : ℕ,1≤j→j<k→
      ‖iteratedFDeriv ℝ j (Ψ r) x‖≤D ∧ ‖iteratedFDeriv ℝ j (F r) (Ψ r x)‖≤D)
    (hfield : ∀ r∈Icc 0 t,‖iteratedFDeriv ℝ k (F r) (Ψ r x)‖≤a r)
    (hcont : ContinuousOn (fun r=>‖iteratedFDeriv ℝ k (Ψ r) x‖) (Icc 0 t))
    (hEq : ∀ s∈Icc 0 t,‖iteratedFDeriv ℝ k (Ψ s) x‖≤
      ∫ r in s..t,‖iteratedFDeriv ℝ k (F r ∘ Ψ r) x‖) :
    let K := (Fintype.card (OrderedFinpartition k):ℝ)*D^(k+1)
    ∀ s∈Icc 0 t,‖iteratedFDeriv ℝ k (Ψ s) x‖≤
      (∫ r in 0..t,K*(1+a r))*Real.exp (K*(t-s)) := by
  dsimp only
  let K := (Fintype.card (OrderedFinpartition k):ℝ)*D^(k+1)
  have hK : 0≤K := by unfold K; positivity
  let u := fun r=>‖iteratedFDeriv ℝ k (Ψ r) x‖
  let a' := fun r=>K*(1+a r)
  have ha' : ContinuousOn a' (Icc 0 t) := continuousOn_const.mul (continuousOn_const.add ha)
  have ha'n (r : ℝ) (hr : r∈Icc 0 t) : 0≤a' r := mul_nonneg hK (by linarith [han r hr])
  have hb (r : ℝ) (hr : r∈Icc 0 t) : ‖iteratedFDeriv ℝ k (F r ∘ Ψ r) x‖≤a' r+K*u r := by
    refine (comp_linear_top hk x (hreg r hr).1 (hreg r hr).2 hD
      (fun j hj hjk=>(hlo r hr j hj hjk).1) (fun j hj hjk=>(hlo r hr j hj hjk).2)).trans ?_
    change K*(1+u r+‖iteratedFDeriv ℝ k (F r) (Ψ r x)‖)≤_
    unfold a'
    nlinarith [mul_le_mul_of_nonneg_left (hfield r hr) hK]
  have hback (s : ℝ) (hs : s∈Icc 0 t) : u s≤0+∫ r in s..t,(a' r+K*u r) := by
    rw [zero_add]
    refine (hEq s hs).trans ?_
    rw [intervalIntegral.integral_of_le hs.2,intervalIntegral.integral_of_le hs.2]
    refine integral_mono_of_nonneg (ae_of_all _ fun _=>norm_nonneg _)
      (((ha'.add (continuousOn_const.mul hcont)).mono (Icc_subset_Icc hs.1 le_rfl)).intervalIntegrable_of_Icc hs.2).1
      (ae_restrict_of_forall_mem measurableSet_Ioc fun r hr=>hb r ⟨hs.1.trans hr.1.le,hr.2⟩)
  intro s hs
  simpa [K,a',u] using backward_integral_gronwall ht (show (0:ℝ)≤0 by norm_num)
    hK u a' hcont ha' (fun _ _=>norm_nonneg _) ha'n hback s hs

theorem backward_first_jet_bound {P X : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    {t K : ℝ} (ht : 0≤t) (hK : 0≤K)
    (F Ψ : ℝ→P×X→X) (x : P×X) (a : ℝ→ℝ)
    (ha : ContinuousOn a (Icc 0 t)) (han : ∀ r∈Icc 0 t,0≤a r)
    (hreg : ∀ r∈Icc 0 t,DifferentiableAt ℝ (Ψ r) x ∧ DifferentiableAt ℝ (F r) (x.1,Ψ r x))
    (hfield : ∀ r∈Icc 0 t,‖fderiv ℝ (F r) (x.1,Ψ r x)‖≤a r)
    (hspatial : ∀ r∈Icc 0 t,‖fderiv ℝ (fun y=>F r (x.1,y)) (Ψ r x)‖≤K)
    (hcont : ContinuousOn (fun r=>‖fderiv ℝ (Ψ r) x‖) (Icc 0 t))
    (hEq : ∀ s∈Icc 0 t,‖fderiv ℝ (Ψ s) x‖≤
      1+∫ r in s..t,‖fderiv ℝ (fun q=>F r (q.1,Ψ r q)) x‖) :
    ∀ s∈Icc 0 t,‖fderiv ℝ (Ψ s) x‖≤(1+∫ r in 0..t,a r)*Real.exp (K*(t-s)) := by
  let u := fun r=>‖fderiv ℝ (Ψ r) x‖
  have hb (r : ℝ) (hr : r∈Icc 0 t) : ‖fderiv ℝ (fun q=>F r (q.1,Ψ r q)) x‖≤a r+K*u r := by
    refine (fixed_parameter_first_comp (F r) (Ψ r) x (hreg r hr).2 (hreg r hr).1).trans ?_
    rw [fixed_parameter_partial_deriv (F r) x.1 (Ψ r x) (hreg r hr).2]
    exact add_le_add (hfield r hr) (mul_le_mul_of_nonneg_right (hspatial r hr) (norm_nonneg _))
  have hback (s : ℝ) (hs : s∈Icc 0 t) : u s≤1+∫ r in s..t,(a r+K*u r) := by
    refine (hEq s hs).trans (add_le_add_right ?_ _)
    rw [intervalIntegral.integral_of_le hs.2,intervalIntegral.integral_of_le hs.2]
    refine integral_mono_of_nonneg (ae_of_all _ fun _=>norm_nonneg _)
      (((ha.add (continuousOn_const.mul hcont)).mono (Icc_subset_Icc hs.1 le_rfl)).intervalIntegrable_of_Icc hs.2).1
      (ae_restrict_of_forall_mem measurableSet_Ioc fun r hr=>hb r ⟨hs.1.trans hr.1.le,hr.2⟩)
  exact backward_integral_gronwall ht zero_le_one hK u a hcont ha (fun _ _=>norm_nonneg _) han hback

end

section
open Set MeasureTheory
open scoped ContDiff Interval

theorem actual_first_jet {P X : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [FiniteDimensional ℝ P] [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] [CompleteSpace X]
    (s : Set P) (hs : IsOpen s) {t K : ℝ} (ht : 0≤t) (hK : 0≤K)
    (F ψ : ℝ→P×X→X) (a : ℝ→ℝ)
    (ha : ContinuousOn a (Icc 0 t)) (han : ∀ r∈Icc 0 t,0≤a r)
    (hF : ∀ r∈Icc 0 t,ContDiffOn ℝ 1 (F r) (s×ˢ univ))
    (hFc : ∀ j≤1,ContinuousOn (fun q : ℝ×(P×X)=>iteratedFDeriv ℝ j (F q.1) q.2) (Icc 0 t×ˢ (s×ˢ univ)))
    (hψ : ∀ r∈Icc 0 t,ContDiffOn ℝ 1 (ψ r) (s×ˢ univ))
    (hψc : ∀ j≤1,ContinuousOn (fun q : ℝ×(P×X)=>iteratedFDeriv ℝ j (ψ q.1) q.2) (Icc 0 t×ˢ (s×ˢ univ)))
    (hself : ∀ x : P×X,x.1∈s→ψ t x=x.2)
    (hderiv : ∀ x : P×X,x.1∈s→∀ r∈Icc 0 t,HasDerivAt (fun u=>ψ u x) (F r (x.1,ψ r x)) r)
    (hfield : ∀ r∈Icc 0 t,∀ x : P×X,x.1∈s→‖fderiv ℝ (F r) x‖≤a r)
    (hspatial : ∀ r∈Icc 0 t,∀ x : P×X,x.1∈s→‖fderiv ℝ (fun y=>F r (x.1,y)) x.2‖≤K) :
    ∀ r∈Icc 0 t,∀ x : P×X,x.1∈s→‖fderiv ℝ (ψ r) x‖≤(1+∫ u in 0..t,a u)*Real.exp (K*(t-r)) := by
  let U := s×ˢ (univ : Set X)
  have hU : IsOpen U := hs.prod isOpen_univ
  let Ψ := fun r (q : P×X)=>(q.1,ψ r q)
  have hΨ (r : ℝ) (hr : r∈Icc 0 t) : ContDiffOn ℝ 1 (Ψ r) U :=
    contDiff_fst.contDiffOn.prodMk (hψ r hr)
  have hΨc (j : ℕ) (hj : j≤1) : ContinuousOn
      (fun q : ℝ×(P×X)=>iteratedFDeriv ℝ j (Ψ q.1) q.2) (Icc 0 t×ˢ U) := by
    have ha' : Continuous (fun q : ℝ×(P×X)=>iteratedFDeriv ℝ j (Prod.fst : P×X→P) q.2) :=
      (contDiff_fst.continuous_iteratedFDeriv (show (j:ℕ∞ω)≤∞ by simp)).comp continuous_snd
    have hb' := hψc j hj
    have hc' := (ContinuousMultilinearMap.prodL ℝ (fun _ : Fin j=>P×X) P X).continuous.comp_continuousOn
      (ha'.continuousOn.prodMk hb')
    refine hc'.congr ?_
    intro q hq
    exact iteratedFDeriv_prodMk contDiff_fst.contDiffAt
      ((hψ q.1 hq.1).contDiffAt (hU.mem_nhds hq.2)) (by exact_mod_cast hj)
  have hEq (r : ℝ) (hr : r∈Icc 0 t) (x : P×X) (hx : x.1∈s) :
      ‖fderiv ℝ (ψ r) x‖≤1+∫ u in r..t,‖fderiv ℝ (fun q=>F u (q.1,ψ u q)) x‖ := by
    have H := backward_flow_integral ht 1 U U hU hU (Prod.snd : P×X→X)
      ψ Ψ F contDiff_snd.contDiffOn (fun q hq=>hself q hq.1)
      (fun q hq u hu=>hderiv q hq.1 u hu) (fun u hu q hq=>⟨hq.1,mem_univ _⟩)
      hΨ hF hΨc hFc r hr 1 le_rfl x ⟨hx,mem_univ _⟩
    simp only [norm_iteratedFDeriv_one] at H
    have hI : ‖fderiv ℝ (Prod.snd : P×X→X) x‖≤1 := by
      rw [show (Prod.snd : P×X→X)=⇑(ContinuousLinearMap.snd ℝ P X) from rfl,ContinuousLinearMap.fderiv]
      exact ContinuousLinearMap.norm_snd_le _ _ _
    exact H.trans (add_le_add hI le_rfl)
  intro r hr x hx
  have hcont : ContinuousOn (fun u=>‖fderiv ℝ (ψ u) x‖) (Icc 0 t) := by
    have H : ContinuousOn (fun u=>iteratedFDeriv ℝ 1 (ψ u) x) (Icc 0 t) :=
      (hψc 1 le_rfl).comp (continuous_id.prodMk continuous_const).continuousOn
        (fun u hu=>⟨hu,hx,mem_univ _⟩)
    simpa only [norm_iteratedFDeriv_one] using H.norm
  exact backward_first_jet_bound ht hK F ψ x a ha han
    (fun u hu=>⟨((hψ u hu).contDiffAt (hU.mem_nhds ⟨hx,mem_univ _⟩)).differentiableAt (by norm_num),
      ((hF u hu).contDiffAt (hU.mem_nhds (show (x.1,ψ u x)∈U from ⟨hx,mem_univ _⟩))).differentiableAt (by norm_num)⟩)
    (fun u hu=>hfield u hu (x.1,ψ u x) hx)
    (fun u hu=>hspatial u hu (x.1,ψ u x) hx) hcont (fun u hu=>hEq u hu x hx) r hr

end

section
open Set MeasureTheory
open scoped ContDiff Interval

theorem reflect_timed_jets {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (k : ℕ) (U : Set E) (hU : IsOpen U)
    {T : ℝ} (_ht : 0≤T) (G : ℝ→E→F)
    (hG : ∀ t∈Icc (-T) T,ContDiffOn ℝ k (G t) U)
    (hGc : ∀ j≤k,ContinuousOn (fun q : ℝ×E=>iteratedFDeriv ℝ j (G q.1) q.2) (Icc (-T) T×ˢ U))
    (σ : ℝ) (hσ : |σ|=1) :
    let G' := fun t x=>σ • G (σ*t) x
    (∀ t∈Icc 0 T,ContDiffOn ℝ k (G' t) U) ∧
    (∀ j≤k,ContinuousOn (fun q : ℝ×E=>iteratedFDeriv ℝ j (G' q.1) q.2) (Icc 0 T×ˢ U)) ∧
    ∀ j≤k,∀ t∈Icc 0 T,∀ x∈U,‖iteratedFDeriv ℝ j (G' t) x‖=‖iteratedFDeriv ℝ j (G (σ*t)) x‖ := by
  dsimp only
  have hmap (t : ℝ) (ht' : t∈Icc 0 T) : σ*t∈Icc (-T) T := by
    apply abs_le.mp
    rw [abs_mul,hσ,one_mul,abs_of_nonneg ht'.1]
    exact ht'.2
  have he (j : ℕ) (hj : j≤k) (t : ℝ) (ht' : t∈Icc 0 T) (x : E) (hx : x∈U) :
      iteratedFDeriv ℝ j (fun x=>σ • G (σ*t) x) x=σ • iteratedFDeriv ℝ j (G (σ*t)) x :=
    iteratedFDeriv_const_smul_apply' (((hG (σ*t) (hmap t ht')).of_le (by exact_mod_cast hj)).contDiffAt (hU.mem_nhds hx))
  refine ⟨fun t ht'=>contDiffOn_const.smul (hG _ (hmap t ht')),?_,?_⟩
  · intro j hj
    have H : ContinuousOn (fun q : ℝ×E=>iteratedFDeriv ℝ j (G (σ*q.1)) q.2) (Icc 0 T×ˢ U) :=
      (hGc j hj).comp ((continuous_const.mul continuous_fst).prodMk continuous_snd).continuousOn
        (fun q hq=>⟨hmap q.1 hq.1,hq.2⟩)
    have H' : ContinuousOn (fun q : ℝ×E=>σ • iteratedFDeriv ℝ j (G (σ*q.1)) q.2) (Icc 0 T×ˢ U) := (continuous_const_smul σ).comp_continuousOn H
    exact H'.congr (fun q hq=>he j hj q.1 hq.1 q.2 hq.2)
  · intro j hj t ht' x hx
    rw [he j hj t ht' x hx,norm_smul,Real.norm_eq_abs,hσ,one_mul]

end

section
open Set
open scoped ContDiff

theorem reverse_clock {E V F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (k : ℕ) (U : Set E) {T : ℝ} (_hT : 0≤T)
    (Φ : ℝ→E→F) (Ψ : ℝ→E→V) (G : ℝ→V→F)
    (hc : ∀ j≤k,ContinuousOn (fun q : ℝ×E=>iteratedFDeriv ℝ j (Φ q.1) q.2) (Icc (-T) T×ˢ U))
    (hderiv : ∀ x∈U,∀ t∈Icc (-T) T,HasDerivAt (fun r=>Φ r x) (G t (Ψ t x)) t)
    (σ : ℝ) (hσ : |σ|=1) :
    (∀ j≤k,ContinuousOn (fun q : ℝ×E=>iteratedFDeriv ℝ j (Φ (σ*q.1)) q.2) (Icc 0 T×ˢ U)) ∧
    ∀ x∈U,∀ t∈Icc 0 T,HasDerivAt (fun r=>Φ (σ*r) x) (σ • G (σ*t) (Ψ (σ*t) x)) t := by
  have hmap (t : ℝ) (ht : t∈Icc 0 T) : σ*t∈Icc (-T) T := by
    apply abs_le.mp
    rw [abs_mul,hσ,one_mul,abs_of_nonneg ht.1]
    exact ht.2
  refine ⟨?_,?_⟩
  · intro j hj
    exact (hc j hj).comp ((continuous_const.mul continuous_fst).prodMk continuous_snd).continuousOn
      (fun q hq=>⟨hmap q.1 hq.1,hq.2⟩)
  · intro x hx t ht
    have hlin : HasDerivAt (fun r : ℝ=>σ*r) σ t := by
      simpa using (hasDerivAt_id t).const_mul σ
    exact (hderiv x hx (σ*t) (hmap t ht)).scomp t hlin

end

section
open Set MeasureTheory
open scoped ContDiff Interval

theorem signed_actual_first_jet {P X : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [FiniteDimensional ℝ P] [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] [CompleteSpace X]
    (s : Set P) (hs : IsOpen s) {t K : ℝ} (ht : 0≤t) (hK : 0≤K)
    (F ψ : ℝ→P×X→X) (a : ℝ→ℝ) (σ : ℝ) (hσ : |σ|=1)
    (ha : ContinuousOn a (Icc 0 t)) (han : ∀ r∈Icc 0 t,0≤a r)
    (hF : ∀ r∈Icc (-t) t,ContDiffOn ℝ 1 (F r) (s×ˢ univ))
    (hFc : ∀ j≤1,ContinuousOn (fun q : ℝ×(P×X)=>iteratedFDeriv ℝ j (F q.1) q.2) (Icc (-t) t×ˢ (s×ˢ univ)))
    (hψ : ∀ r∈Icc (-t) t,ContDiffOn ℝ 1 (ψ r) (s×ˢ univ))
    (hψc : ∀ j≤1,ContinuousOn (fun q : ℝ×(P×X)=>iteratedFDeriv ℝ j (ψ q.1) q.2) (Icc (-t) t×ˢ (s×ˢ univ)))
    (hself : ∀ x : P×X,x.1∈s→ψ (σ*t) x=x.2)
    (hderiv : ∀ x : P×X,x.1∈s→∀ r∈Icc (-t) t,HasDerivAt (fun u=>ψ u x) (F r (x.1,ψ r x)) r)
    (hfield : ∀ r∈Icc 0 t,∀ x : P×X,x.1∈s→‖fderiv ℝ (F (σ*r)) x‖≤a r)
    (hspatial : ∀ r∈Icc 0 t,∀ x : P×X,x.1∈s→‖fderiv ℝ (fun y=>F (σ*r) (x.1,y)) x.2‖≤K) :
    ∀ r∈Icc 0 t,∀ x : P×X,x.1∈s→‖fderiv ℝ (ψ (σ*r)) x‖≤(1+∫ u in 0..t,a u)*Real.exp (K*(t-r)) := by
  let U := s×ˢ (univ : Set X)
  have hU : IsOpen U := hs.prod isOpen_univ
  have hsmap (r : ℝ) (hr : r∈Icc 0 t) : σ*r∈Icc (-t) t := by
    apply abs_le.mp
    rw [abs_mul,hσ,one_mul,abs_of_nonneg hr.1]
    exact hr.2
  obtain ⟨hF',hFc',hFnorm⟩ := reflect_timed_jets 1 U hU ht F hF hFc σ hσ
  obtain ⟨hψc',hderiv'⟩ := reverse_clock 1 U ht ψ (fun r x=>(x.1,ψ r x)) F hψc
    (fun x hx r hr=>hderiv x hx.1 r hr) σ hσ
  exact actual_first_jet s hs ht hK (fun r x=>σ • F (σ*r) x) (fun r=>ψ (σ*r)) a
    ha han hF' hFc' (fun r hr=>hψ _ (hsmap r hr)) hψc' hself
    (fun x hx r hr=>hderiv' x ⟨hx,mem_univ _⟩ r hr)
    (fun r hr x hx=>by
      have H := hFnorm 1 le_rfl r hr x ⟨hx,mem_univ _⟩
      simp only [norm_iteratedFDeriv_one] at H
      exact H.trans_le (hfield r hr x hx))
    (fun r hr x hx=>by
      have hdiff : DifferentiableAt ℝ (fun y=>F (σ*r) (x.1,y)) x.2 :=
        (((hF _ (hsmap r hr)).contDiffAt (hU.mem_nhds ⟨hx,mem_univ _⟩)).differentiableAt (by norm_num)).comp _
          ((contDiff_const.prodMk contDiff_id : ContDiff ℝ 1 (fun y : X=>(x.1,y))).differentiable (by norm_num) x.2)
      change ‖fderiv ℝ (σ • (fun y=>F (σ*r) (x.1,y))) x.2‖≤K
      rw [fderiv_const_smul hdiff,norm_smul,Real.norm_eq_abs,hσ,one_mul]
      exact hspatial r hr x hx)

end

end RieszChaos.ProofsB.VarSupPicard
