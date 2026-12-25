module
public import ChaosF.Section6.Proofs.CurrentColourCost

@[expose] public section
namespace ChaosF.Proofs
open Set Finset MeasureTheory ChaosF.S6 ChaosF.S7 Classical
open scoped ENNReal

noncomputable def currentFullImpulseCost {F : Pred} {N : ℕ} (L : Restart N) (χ : ℝ→ℝ)
    (μ : Measure Phase) (adj hit : Phase→ Phase→ Prop) (fast : Phase→ Prop) (m : ℕ)
    (B : ℝ) (Z : Config N) : ℝ :=
  ∑ a∈currentRedEdges Z Finset.univ adj hit fast m,
    B*sSup ((fun t=>‖∑ k∈Finset.univ \ ({a.1,a.2}:Finset (Fin N)),
      currentCenteredImpulse F L χ μ (Z a.1) (Z k) t‖) '' Icc L.I.a L.I.b)

/-- The full (uncoloured) trimmed list is measurable. It is selected
solely from the hatted marks, and it contains every retained physical
canonical edge that has the current visit. -/
theorem current_full_impulse_meas {F : Pred} {N : ℕ} (L : Restart N) (χ : ℝ→ℝ) (hχ : RadialCutoff χ)
    (P : Prof) (Bs : ℕ→ℝ) (T pad Cf cf Λ : ℝ) (hF : F.Setup L.I.a P Bs T pad Cf cf N) (hL : L.Ok F Λ)
    (hr : 0< rCur L) (μ : Measure Phase) [IsProbabilityMeasure μ]
    (adj hit : Phase→ Phase→ Prop) (fast : Phase→ Prop) (m : ℕ) (B : ℝ)
    (hA : MeasurableSet {p : Phase×Phase | adj p.1 p.2})
    (hH : MeasurableSet {p : Phase×Phase | hit p.1 p.2})
    (hf : MeasurableSet {z | fast z}) :
    Measurable (currentFullImpulseCost (F:=F) L χ μ adj hit fast m B) := by
  have hd := current_centered_impulse_data L χ hχ P Bs T pad Cf cf Λ hF hL hr μ
  let C := fun (Z : Config N) (a : Fin N×Fin N)=>sSup ((fun t=>‖∑ k∈Finset.univ \ ({a.1,a.2}:Finset (Fin N)),
      currentCenteredImpulse F L χ μ (Z a.1) (Z k) t‖) '' Icc L.I.a L.I.b)
  have hC (a : Fin N×Fin N) : Measurable (fun Z=>C Z a) := by
    apply xv_sup_meas hL.order
    · intro t ht
      exact (Finset.measurable_sum _ (fun k _=>(hd.1 t ht).comp
        ((measurable_pi_apply a.1).prodMk (measurable_pi_apply k)))).norm
    · intro Z
      exact (continuousOn_finsetSum _ (fun k _=>hd.2.1 _ _)).norm
  have hEq : (fun Z : Config N=>∑ a∈currentRedEdges Z Finset.univ adj hit fast m,B*C Z a)=
      fun Z=>∑ a : Fin N×Fin N,if a∈currentRedEdges Z Finset.univ adj hit fast m then B*C Z a else 0 := by
    funext Z
    rw [←sum_filter,filter_mem_eq_inter,univ_inter]
  change Measurable (fun Z : Config N=>∑ a∈currentRedEdges Z Finset.univ adj hit fast m,B*C Z a)
  rw [hEq]
  exact Finset.measurable_sum _ (fun a _=>Measurable.ite
    (current_red_edges_meas Finset.univ adj hit fast m hA hH hf a) ((hC a).const_mul B) measurable_const)

/-- Decouple the full impulse cost, using a receiver-only red list.
No test on the opposite colour's marks is used to choose that list. -/
theorem current_full_impulse_average {F : Pred} {N : ℕ} (L : Restart N) (χ : ℝ→ℝ) (hχ : RadialCutoff χ)
    (P : Prof) (Bs : ℕ→ℝ) (T pad Cf cf Λ : ℝ) (hF : F.Setup L.I.a P Bs T pad Cf cf N) (hL : L.Ok F Λ)
    (hr : 0< rCur L) (μ : Measure Phase) [IsProbabilityMeasure μ]
    (adj hit : Phase→ Phase→ Prop) (fast : Phase→ Prop) (m : ℕ) (B : ℝ) (hB : 0≤ B)
    (Z : Config N) :
    ENNReal.ofReal (currentFullImpulseCost (F:=F) L χ μ adj hit fast m B Z)≤
      8*(∫⁻ c,ENNReal.ofReal (currentColourCost (F:=F) L χ μ adj hit fast m B Z c) ∂signedColourLaw (Fin N)) := by
  have hd := current_centered_impulse_data L χ hχ P Bs T pad Cf cf Λ hF hL hr μ
  let v := fun i k=>currentCenteredImpulse F L χ μ (Z i) (Z k)
  let A := currentRedEdges Z Finset.univ adj hit fast m
  let R := fun c=>currentRedEdges Z (currentRed c) adj hit fast m
  have hA (a : Fin N×Fin N) (ha : a∈A) : a.1≠a.2 := (mem_filter.mp ha).2.1
  have hR (c : Fin N→ Bool) (a : Fin N×Fin N) (ha : a∈A) (hi : c a.1=true) (hj : c a.2=true) : a∈R c := by
    obtain ⟨_,hij,hadj,hhit,hf,hf',hdeg,hdeg'⟩ := Finset.mem_filter.mp ha
    exact current_red_edges_cover Z (currentRed c) adj hit fast m a (by simp [currentRed,hi])
      (by simp [currentRed,hj]) hij hadj hhit hf hf' hdeg hdeg'
  have hb (c : Fin N→ Bool) (i : Fin N) : BddAbove ((fun t=>‖∑ k,if c k=false then v i k t else 0‖) '' Icc L.I.a L.I.b) := by
    apply (isCompact_Icc.image_of_continuousOn ?_).bddAbove
    apply ContinuousOn.norm
    apply continuousOn_finsetSum
    intro k _
    by_cases hk : c k=false
    · simpa only [if_pos hk] using hd.2.1 (Z i) (Z k)
    · simp only [if_neg hk]; exact continuousOn_const
  have H := current_colour_sum A hA (Icc L.I.a L.I.b) (Set.nonempty_Icc.mpr hL.order) v B hB R hR hb
  let g := currentColourCost (F:=F) L χ μ adj hit fast m B Z
  have hg (c : Fin N→ Bool) : 0≤ g c := by
    unfold g currentColourCost
    apply sum_nonneg
    intro a _
    exact mul_nonneg hB ((norm_nonneg _).trans (le_csSup (hb c a.1) ⟨L.I.a,left_mem_Icc.mpr hL.order,rfl⟩))
  haveI : IsProbabilityMeasure (signedColourLaw (Fin N)) := by unfold signedColourLaw; infer_instance
  have hgi : Integrable g (signedColourLaw (Fin N)) := Integrable.of_finite
  change ENNReal.ofReal (currentFullImpulseCost (F:=F) L χ μ adj hit fast m B Z)≤_
  have hEq : 8*(∫⁻ c,ENNReal.ofReal (g c) ∂signedColourLaw (Fin N))=
      ENNReal.ofReal (8*(∫ c,g c ∂signedColourLaw (Fin N))) := by
    rw [←ofReal_integral_eq_lintegral_ofReal hgi (ae_of_all _ hg),
      ENNReal.ofReal_mul (by norm_num : 0≤(8:ℝ))]
    norm_num
  rw [hEq]
  exact ENNReal.ofReal_le_ofReal H

end ChaosF.Proofs
