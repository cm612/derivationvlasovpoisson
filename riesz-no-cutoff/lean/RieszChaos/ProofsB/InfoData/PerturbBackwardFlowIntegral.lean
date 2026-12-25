module
public import RieszChaos.ProofsB.InfoData.PerturbBackwardJetActual
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section
namespace RieszChaos.ProofsB
open Set MeasureTheory Filter
open scoped ContDiff Topology Interval

/-- The integrated variational estimate for an actual backward path,
in any finite-dimensional space. Its source may be a composition with
a larger state (e.g. the fixed parameter and phase), to preserve the
inhomogeneous first-order structure. -/
theorem w1_backward_flow_integral {E V F : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {t : ℝ} (ht : 0≤t) (k : ℕ) (U : Set E) (W : Set V) (hU : IsOpen U) (hW : IsOpen W)
    (I : E→F) (Φ : ℝ→E→F) (Ψ : ℝ→E→V) (G : ℝ→V→F)
    (hI : ContDiffOn ℝ k I U)
    (hself : ∀ x∈U,Φ t x=I x)
    (hderiv : ∀ x∈U,∀ r∈Icc 0 t,HasDerivAt (fun u=>Φ u x) (G r (Ψ r x)) r)
    (hmap : ∀ r∈Icc 0 t,MapsTo (Ψ r) U W)
    (hΨ : ∀ r∈Icc 0 t,ContDiffOn ℝ k (Ψ r) U)
    (hG : ∀ r∈Icc 0 t,ContDiffOn ℝ k (G r) W)
    (hΨc : ∀ j≤k,ContinuousOn (fun q : ℝ×E=>iteratedFDeriv ℝ j (Ψ q.1) q.2) (Icc 0 t×ˢ U))
    (hGc : ∀ j≤k,ContinuousOn (fun q : ℝ×V=>iteratedFDeriv ℝ j (G q.1) q.2) (Icc 0 t×ˢ W)) :
    ∀ s∈Icc 0 t,∀ j≤k,∀ x∈U,‖iteratedFDeriv ℝ j (Φ s) x‖≤
      ‖iteratedFDeriv ℝ j I x‖+∫ r in s..t,‖iteratedFDeriv ℝ j (G r ∘ Ψ r) x‖ := by
  let J := Icc 0 t
  let g := fun (r : J)=>G r
  let ψ := fun (r : J)=>Ψ r
  have hcomp := w1_timed_comp_jet k U W hU hW ψ g
    (fun r=>hmap r r.property) (fun r=>hΨ r r.property) (fun r=>hG r r.property)
    (fun j hj=>(hΨc j hj).comp (continuous_subtype_val.prodMap continuous_id).continuousOn
      (fun q hq=>⟨q.1.property,hq.2⟩))
    (fun j hj=>(hGc j hj).comp (continuous_subtype_val.prodMap continuous_id).continuousOn
      (fun q hq=>⟨q.1.property,hq.2⟩))
  have hc (j : ℕ) (hj : j≤k) :
      ContinuousOn (fun q : ℝ×E=>iteratedFDeriv ℝ j (G q.1 ∘ Ψ q.1) q.2) (J×ˢ U) := by
    -- Transfer the continuity statement from the time subtype to the rectangle.
    rw [continuousOn_iff_continuous_restrict]
    let L : (J×ˢ U : Set (ℝ×E))→(univ×ˢ U : Set (J×E)) :=
      fun q=>⟨(⟨q.1.1,q.2.1⟩,q.1.2),mem_univ _,q.2.2⟩
    have hL : Continuous L := ((continuous_fst.comp continuous_subtype_val).subtype_mk
      (fun q=>q.2.1) |>.prodMk (continuous_snd.comp continuous_subtype_val)).subtype_mk _
    exact ((continuousOn_iff_continuous_restrict.mp (hcomp.2 j hj)).comp hL)
  intro s hs j hj x hx
  have hEq : EqOn (Φ s) (fun x=>I x-∫ r in s..t,(G r ∘ Ψ r) x) U := by
    intro y hy
    have hcy : ContinuousOn (fun r=>G r (Ψ r y)) (Icc s t) := by
      have H : ContinuousOn (fun r=>iteratedFDeriv ℝ 0 (G r ∘ Ψ r) y) (Icc s t) := (hc 0 (Nat.zero_le _)).comp (continuous_id.prodMk continuous_const).continuousOn
        (fun r hr=>⟨⟨hs.1.trans hr.1,hr.2⟩,hy⟩)
      have H' := (continuousMultilinearCurryFin0 ℝ E F).continuous.comp_continuousOn H
      exact H'.congr (fun r hr=>by simp [iteratedFDeriv_zero_eq_comp,Function.comp_apply])
    have hΦ : ContinuousOn (fun r=>Φ r y) (Icc s t) :=
      fun r hr=>(hderiv y hy r ⟨hs.1.trans hr.1,hr.2⟩).continuousAt.continuousWithinAt
    have hInt := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs.2 hΦ
      (fun r hr=>hderiv y hy r ⟨hs.1.trans hr.1.le,hr.2.le⟩)
      (hcy.intervalIntegrable_of_Icc hs.2)
    rw [hself y hy] at hInt
    dsimp only
    rw [show (fun r=>(G r ∘ Ψ r) y)=fun r=>G r (Ψ r y) by rfl,hInt]
    abel
  exact w1_backward_jet_actual k U hU hs.2 I (Φ s) (fun r=>G r ∘ Ψ r) hI hEq
    (fun r hr=>(hG r ⟨hs.1.trans hr.1,hr.2⟩).comp (hΨ r ⟨hs.1.trans hr.1,hr.2⟩)
      (hmap r ⟨hs.1.trans hr.1,hr.2⟩))
    (fun i hi=>(hc i hi).mono (fun q hq=>⟨⟨hs.1.trans hq.1.1,hq.1.2⟩,hq.2⟩)) j hj x hx

end RieszChaos.ProofsB
