module
public import ChaosF.Section7.Proofs.SignedColourJensen

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory ChaosF.S7 Classical

/-- The full partial impulse of a directed pair is controlled by the
colour average. Both endpoints must be receiver-coloured, and the
remaining source sum is over the opposite colour. The factor is eight. -/
theorem current_colour_one_pair {N : ℕ} {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    (i j : Fin N) (hij : i≠j) (I : Set ℝ) (hI : I.Nonempty)
    (v : Fin N→ℝ→V)
    (hb : ∀ c : Fin N→Bool,BddAbove ((fun t=>‖∑ k,if c k=false then v k t else 0‖) '' I)) :
    let T : Finset (Fin N) := {i,j}
    let U := fun t => ∑ k∈Finset.univ \ T,v k t
    let W := fun c : Fin N→Bool=>sSup ((fun t=>‖∑ k,if c k=false then v k t else 0‖) '' I)
    sSup ((fun t=>‖U t‖) '' I)≤8*∫ c,if c i=true ∧ c j=true then W c else 0 ∂signedColourLaw (Fin N) := by
  intro T U W
  let μ := signedColourLaw (Fin N)
  haveI : IsProbabilityMeasure μ := by unfold μ signedColourLaw; infer_instance
  let A : Set (Fin N→Bool) := {c | ∀ k∈T,c k=true}
  have hA : MeasurableSet A := MeasurableSet.of_discrete
  have hcard : T.card=2 := by simp [T,hij]
  have hPr : (μ A).toReal=1/4 := by
    change (signedColourLaw (Fin N) {c | ∀ k∈T,c k=true}).toReal=_
    rw [signed_colour_cylinder T (fun _=>true),hcard,ENNReal.toReal_pow,ENNReal.toReal_inv]
    norm_num
  have hA' (c : Fin N→Bool) : c∈A ↔ c i=true ∧ c j=true := by simp [A,T]
  have hDis : Disjoint T (Finset.univ \ T) := Finset.disjoint_left.mpr fun k hk hk' => (Finset.mem_sdiff.mp hk').2 hk
  have hEq (c : Fin N→Bool) (hc : c∈A) (t : ℝ) :
      (∑ k∈Finset.univ \ T,if c k=false then (2:ℝ) • v k t else 0)=
        (2:ℝ) • ∑ k,if c k=false then v k t else 0 := by
    rw [Finset.smul_sum]
    have he (k : Fin N) : (2:ℝ) • (if c k=false then v k t else 0)=
        if c k=false then (2:ℝ) • v k t else 0 := by split_ifs <;> simp
    simp_rw [he]
    refine Finset.sum_subset Finset.sdiff_subset (fun k hk hk'=>?_ )
    have hkT : k∈T := by by_contra h; exact hk' (Finset.mem_sdiff.mpr ⟨hk,h⟩)
    simp [hc k hkT]
  have hmain (t : ℝ) (ht : t∈I) : ‖U t‖≤8*∫ c,if c i=true ∧ c j=true then W c else 0 ∂μ := by
    have hJ := signed_colour_jensen T (Finset.univ \ T) hDis (fun k=>v k t) (fun x=>‖x‖)
      (convexOn_norm convex_univ) continuous_norm
    change (μ A).toReal*‖U t‖≤∫ c in A,‖∑ k∈Finset.univ \ T,if c k=false then (2:ℝ) • v k t else 0‖ ∂μ at hJ
    rw [hPr,setIntegral_congr_fun hA (fun c hc=>congrArg norm (hEq c hc t))] at hJ
    have hle : (∫ c in A,‖(2:ℝ) • ∑ k,if c k=false then v k t else 0‖ ∂μ)≤∫ c in A,2*W c ∂μ := by
      apply setIntegral_mono_on Integrable.of_finite Integrable.of_finite hA
      intro c hc
      rw [norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ)≤2)]
      exact mul_le_mul_of_nonneg_left (le_csSup (hb c) ⟨t,ht,rfl⟩) (by norm_num)
    have hconv : (∫ c in A,2*W c ∂μ)=2*∫ c,if c i=true ∧ c j=true then W c else 0 ∂μ := by
      rw [integral_const_mul]
      congr 1
      rw [←integral_indicator hA]
      apply integral_congr_ae
      filter_upwards [] with c
      by_cases hc : c∈A
      · simp [hc,(hA' c).mp hc]
      · have hn : ¬(c i=true ∧ c j=true) := fun h=>hc ((hA' c).mpr h)
        simp [hc,hn]
    linarith [hJ.trans (hle.trans_eq hconv)]
  apply csSup_le (hI.image _)
  rintro _ ⟨t,ht,rfl⟩
  exact hmain t ht

end ChaosF.Proofs
