module
public import RieszChaos.ProofsB.InfoData.PerturbActualTopJet
public import RieszChaos.ProofsB.InfoData.PerturbReverseClock

@[expose] public section
namespace RieszChaos.ProofsB
open Set MeasureTheory
open scoped ContDiff Interval

/-- The top-jet estimate on either half of the symmetric time window.
The majorant is indexed by the nonnegative distance from time zero. -/
theorem w1_signed_actual_top_jet {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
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
  obtain ⟨hF',hFc',hFnorm⟩ := w1_reflect_timed_jets k U hU ht F hF hFc σ hσ
  obtain ⟨hΨc',hderiv'⟩ := w1_reverse_clock k U ht Ψ Ψ F hΨc hderiv σ hσ
  exact w1_actual_top_jet U hU ht hD k hk (fun r x=>σ • F (σ*r) x) (fun r=>Ψ (σ*r)) a
    ha han (fun r hr=>hmap _ (hsmap r hr)) hF' (fun r hr=>hΨ _ (hsmap r hr))
    hFc' hΨc' hself hderiv'
    (fun r hr x hx j hj hjk=>⟨(hlo r hr x hx j hj hjk).1,
      (hFnorm j hjk.le r hr x hx).trans_le (hlo r hr x hx j hj hjk).2⟩)
    (fun r hr x hx=>(hFnorm k le_rfl r hr x hx).trans_le (hb r hr x hx))

end RieszChaos.ProofsB
