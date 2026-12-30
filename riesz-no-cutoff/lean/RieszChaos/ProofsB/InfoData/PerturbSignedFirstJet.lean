module
public import RieszChaos.ProofsB.InfoData.PerturbActualFirstJet
public import RieszChaos.ProofsB.InfoData.PerturbReverseClock

@[expose] public section
namespace RieszChaos.ProofsB
open Set MeasureTheory
open scoped ContDiff Interval

/-- First variational estimate on either sign of the actual time
window. The physical derivative is unaffected by clock reflection. -/
theorem w1_signed_actual_first_jet {P X : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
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
  obtain ⟨hF',hFc',hFnorm⟩ := w1_reflect_timed_jets 1 U hU ht F hF hFc σ hσ
  obtain ⟨hψc',hderiv'⟩ := w1_reverse_clock 1 U ht ψ (fun r x=>(x.1,ψ r x)) F hψc
    (fun x hx r hr=>hderiv x hx.1 r hr) σ hσ
  exact w1_actual_first_jet s hs ht hK (fun r x=>σ • F (σ*r) x) (fun r=>ψ (σ*r)) a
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

end RieszChaos.ProofsB
