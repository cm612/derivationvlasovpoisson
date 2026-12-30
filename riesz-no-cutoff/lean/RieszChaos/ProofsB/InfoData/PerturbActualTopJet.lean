module
public import RieszChaos.ProofsB.InfoData.PerturbBackwardFlowIntegral
public import RieszChaos.ProofsB.InfoData.PerturbBackwardTopJet

@[expose] public section
namespace RieszChaos.ProofsB
open Set MeasureTheory
open scoped ContDiff Interval

/-- A high-order derivative of an actual characteristic with fixed
terminal state, controlled by a field source of the exact same order.
The top-order derivative of the previous iterate is not squared. -/
theorem w1_actual_top_jet {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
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
  have H := w1_backward_flow_integral ht k U U hU hU id Ψ Ψ F contDiff_id.contDiffOn
    hself hderiv hmap hΨ hF hΨc hFc
  intro r hr x hx
  have hcont : ContinuousOn (fun u=>‖iteratedFDeriv ℝ k (Ψ u) x‖) (Icc 0 t) := by
    have hc : ContinuousOn (fun u=>iteratedFDeriv ℝ k (Ψ u) x) (Icc 0 t) :=
      (hΨc k le_rfl).comp (continuous_id.prodMk continuous_const).continuousOn
        (fun u hu=>⟨hu,hx⟩)
    exact hc.norm
  exact w1_backward_top_jet_bound k hk ht hD F Ψ x a ha han
    (fun u hu=>⟨(hΨ u hu).contDiffAt (hU.mem_nhds hx),(hF u hu).contDiffAt (hU.mem_nhds (hmap u hu hx))⟩)
    (fun u hu j hj hjk=>⟨(hlo u hu x hx j hj hjk).1,(hlo u hu (Ψ u x) (hmap u hu hx) j hj hjk).2⟩)
    (fun u hu=>hb u hu _ (hmap u hu hx)) hcont
    (fun u hu=>by simpa only [hzero,norm_zero,zero_add] using H u hu k le_rfl x hx) r hr

end RieszChaos.ProofsB
