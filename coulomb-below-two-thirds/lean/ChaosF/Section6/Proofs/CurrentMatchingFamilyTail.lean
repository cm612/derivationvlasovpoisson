module
public import ChaosF.Section6.Proofs.CurrentSignedMatchLaw
public import ChaosF.Section6.Proofs.CurrentSignedMatchingTail
public import ChaosF.Section6.Proofs.CurrentMatchingCover

@[expose] public section
namespace ChaosF.Proofs
open Set Finset MeasureTheory ChaosF.S6
open scoped ENNReal

/-- Independent offset concentration on a fixed protected edge list.
The matchings are chosen before seeing any offset, and the probability
cost is exactly the number of colour classes. -/
theorem current_matching_family_tail {N K : ℕ} {n : Fin K→ℕ}
    {Ω : Type*} [MeasurableSpace Ω] (μ : Fin N→Measure Ω)
    [∀ i,IsProbabilityMeasure (μ i)]
    (E : Finset (Fin N×Fin N)) (M : ∀ r,Fin (n r)→Fin N×Fin N)
    (hmatch : ∀ r,IsMatching (M r))
    (hM : ∀ r e,M r e∈E)
    (hcov : ∀ a∈E,∃! p : (r : Fin K)×Fin (n r),M p.1 p.2=a)
    (f : (Fin N×Fin N)→Ω×Ω→ℝ) (hf : ∀ a∈E,Measurable (f a))
    (b D W H t : ℝ) (hb : 0<b) (hD : 0≤D) (hW : 0≤W) (hH : 0≤H) (ht : 0≤t)
    (hcap : ∀ a∈E,∀ x,|f a x|≤b)
    (hsmall : ∀ a∈E,∀ x,|f a x|≤D)
    (d m : Fin N×Fin N→ℝ)
    (hd : ∀ a∈E,0≤d a) (hm : ∀ a∈E,0≤m a)
    (hfirst : ∀ a∈E, (∫ x,|f a x| ∂((μ a.1).prod (μ a.2)))≤d a)
    (hmean : ∀ a∈E,|∫ x,f a x ∂((μ a.1).prod (μ a.2))|≤m a)
    (hWsum : ∑ a∈E,d a≤W) (hHsum : ∑ a∈E,m a≤H) :
    Measure.pi μ {ξ | (K:ℝ)*(H+Real.sqrt (2*(D*W)*t)+(4/3)*b*t)<
      |∑ a∈E,f a (ξ a.1,ξ a.2)|}≤
      (K:ℝ≥0∞)*ENNReal.ofReal (2*Real.exp (-t)) := by
  classical
  let ν := Measure.pi μ
  let θ := H+Real.sqrt (2*(D*W)*t)+(4/3)*b*t
  let B := fun r : Fin K=>{ξ : Fin N→Ω | θ < |∑ e,f (M r e) (ξ (M r e).1,ξ (M r e).2)|}
  have hInj (r : Fin K) : Function.Injective (M r) := by
    intro e e' he
    exact Sum.inl.inj (hmatch r (show (M r e).1=(M r e').1 from congrArg Prod.fst he))
  have hsum (g : Fin N×Fin N→ℝ) (hg : ∀ a∈E,0≤g a) (r : Fin K) :
      ∑ e,g (M r e)≤∑ a∈E,g a := by
    rw [←Finset.sum_image (fun a _ b _ he=>hInj r he)]
    exact sum_le_sum_of_subset_of_nonneg (by intro a ha; obtain ⟨e,_,rfl⟩ := mem_image.mp ha; exact hM r e) (fun a ha _=>hg a ha)
  have hB (r : Fin K) : ν (B r)≤ENNReal.ofReal (2*Real.exp (-t)) := by
    let p := fun ξ : Fin N→Ω=>fun e : Fin (n r)=>(ξ (M r e).1,ξ (M r e).2)
    let μ' := fun e : Fin (n r)=>(μ (M r e).1).prod (μ (M r e).2)
    let Y := fun e=>f (M r e)
    have hY (e : Fin (n r)) : Measurable (Y e) := hf _ (hM r e)
    have htail := current_signed_matching_tail μ' Y hY b D W hb hD hW
      (fun e x=>hcap _ (hM r e) x) (fun e x=>hsmall _ (hM r e) x)
      (fun e=>d (M r e)) (fun e=>m (M r e))
      (fun e=>hfirst _ (hM r e)) (fun e=>hmean _ (hM r e))
      ((hsum d hd r).trans hWsum) t ht
    let C := {ω : Fin (n r)→Ω×Ω | θ < |∑ e,Y e (ω e)|}
    have hC : MeasurableSet C := measurableSet_lt measurable_const
      (Finset.measurable_sum _ (fun e _=>(hY e).comp (measurable_pi_apply e))).abs
    have hp := current_matching_pair_law (M r) (hmatch r) μ
    have hpre : B r=p ⁻¹' C := rfl
    rw [hpre,hp.measure_preimage hC.nullMeasurableSet]
    refine (measure_mono ?_).trans htail
    intro ω hω
    have hθ : (∑ e,m (M r e))+Real.sqrt (2*(D*W)*t)+(4/3)*b*t≤θ := by
      unfold θ
      linarith [(hsum m hm r).trans hHsum]
    exact hθ.trans (le_of_lt hω)
  refine (measure_mono (show {ξ : Fin N→Ω | (K:ℝ)*θ < |∑ a∈E,f a (ξ a.1,ξ a.2)|}⊆⋃ r,B r from ?_)).trans ?_
  · intro ξ hξ
    by_contra hn
    have hbnd (r : Fin K) : |∑ e,f (M r e) (ξ (M r e).1,ξ (M r e).2)|≤θ :=
      le_of_not_gt (fun hr=>hn (mem_iUnion.mpr ⟨r,hr⟩))
    have he := current_matching_enum_sum E M hM hcov (fun a=>f a (ξ a.1,ξ a.2))
    have hnorm : |∑ a∈E,f a (ξ a.1,ξ a.2)|≤(K:ℝ)*θ := by
      rw [he]
      calc
        _ ≤ ∑ r,|∑ e,f (M r e) (ξ (M r e).1,ξ (M r e).2)| := abs_sum_le_sum_abs _ _
        _ ≤ ∑ _r : Fin K,θ := sum_le_sum fun r _=>hbnd r
        _ = _ := by simp [nsmul_eq_mul]
    exact hξ.not_ge hnorm
  · calc
      _ ≤ ∑ r,ν (B r) := measure_iUnion_fintype_le ν _
      _ ≤ ∑ _r : Fin K,ENNReal.ofReal (2*Real.exp (-t)) := sum_le_sum fun r _=>hB r
      _ = _ := by simp [nsmul_eq_mul]

end ChaosF.Proofs
