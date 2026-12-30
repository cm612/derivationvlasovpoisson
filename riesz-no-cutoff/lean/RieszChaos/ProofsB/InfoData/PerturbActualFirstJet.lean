module
public import RieszChaos.ProofsB.InfoData.PerturbBackwardFlowIntegral
public import RieszChaos.ProofsB.InfoData.PerturbBackwardTopJet
public import RieszChaos.ProofsB.InfoData.PerturbSaturationEmbed

@[expose] public section
namespace RieszChaos.ProofsB
open Set MeasureTheory
open scoped ContDiff Interval

/-- Actual first variational estimate for a frozen parameter. Unlike
a bound on the full joint Jacobian of the vector field, only the
physical phase derivative of F multiplies the unknown first jet. -/
theorem w1_actual_first_jet {P X : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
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
    have H := w1_backward_flow_integral ht 1 U U hU hU (Prod.snd : P×X→X)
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
  exact w1_backward_first_jet_bound ht hK F ψ x a ha han
    (fun u hu=>⟨((hψ u hu).contDiffAt (hU.mem_nhds ⟨hx,mem_univ _⟩)).differentiableAt (by norm_num),
      ((hF u hu).contDiffAt (hU.mem_nhds (show (x.1,ψ u x)∈U from ⟨hx,mem_univ _⟩))).differentiableAt (by norm_num)⟩)
    (fun u hu=>hfield u hu (x.1,ψ u x) hx)
    (fun u hu=>hspatial u hu (x.1,ψ u x) hx) hcont (fun u hu=>hEq u hu x hx) r hr

end RieszChaos.ProofsB
