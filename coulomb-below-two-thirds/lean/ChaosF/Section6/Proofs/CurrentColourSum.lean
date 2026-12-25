module
public import ChaosF.Section6.Proofs.CurrentColourImpulse

@[expose] public section
namespace ChaosF.Proofs
open Set Finset MeasureTheory ChaosF.S7 Classical

/-- Simultaneous colour bound on the full directed-edge impulse cost.
The red selector may enlarge the target list, as long as it contains
every target edge whose endpoints are red. -/
theorem current_colour_sum {N : ℕ} {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    (A : Finset (Fin N×Fin N)) (hA : ∀ a∈A,a.1≠a.2)
    (I : Set ℝ) (hI : I.Nonempty)
    (v : Fin N→Fin N→ℝ→V) (B : ℝ) (hB : 0≤B)
    (R : (Fin N→Bool)→Finset (Fin N×Fin N))
    (hR : ∀ c a,a∈A→c a.1=true→c a.2=true→a∈R c)
    (hb : ∀ (c : Fin N→Bool) (i : Fin N),BddAbove ((fun t=>‖∑ k,if c k=false then v i k t else 0‖) '' I)) :
    let W := fun c : Fin N→Bool=>fun i=>sSup ((fun t=>‖∑ k,if c k=false then v i k t else 0‖) '' I)
    (∑ a∈A,B*sSup ((fun t=>‖∑ k∈Finset.univ \ ({a.1,a.2}:Finset (Fin N)),v a.1 k t‖) '' I))≤
      8*(∫ c, ∑ a∈R c,B*W c a.1 ∂signedColourLaw (Fin N)) := by
  intro W
  let μ := signedColourLaw (Fin N)
  haveI : IsProbabilityMeasure μ := by unfold μ signedColourLaw; infer_instance
  have hW (c : Fin N→Bool) (i : Fin N) : 0≤W c i := by
    obtain ⟨t,ht⟩ := hI
    exact (norm_nonneg _).trans (le_csSup (hb c i) ⟨t,ht,rfl⟩)
  let cost := fun (a : Fin N×Fin N) (c : Fin N→Bool)=>if c a.1=true ∧ c a.2=true then B*W c a.1 else 0
  have hbnd (a : Fin N×Fin N) (ha : a∈A) :
      B*sSup ((fun t=>‖∑ k∈Finset.univ \ ({a.1,a.2}:Finset (Fin N)),v a.1 k t‖) '' I)≤
        8*(∫ c,cost a c ∂μ) := by
    have h := current_colour_one_pair a.1 a.2 (hA a ha) I hI (v a.1) (fun c=>hb c a.1)
    have he : cost a=fun c=>B*(if c a.1=true ∧ c a.2=true then W c a.1 else 0) := by
      funext c; unfold cost; split_ifs <;> ring
    rw [he,integral_const_mul]
    exact (mul_le_mul_of_nonneg_left h hB).trans_eq (by ring)
  calc
    _ ≤ ∑ a∈A,8*(∫ c,cost a c ∂μ) := sum_le_sum hbnd
    _ = 8*(∫ c,∑ a∈A,cost a c ∂μ) := by rw [←mul_sum,integral_finsetSum A (fun _ _=>Integrable.of_finite)]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply integral_mono Integrable.of_finite Integrable.of_finite
      intro c
      let S := A.filter (fun a=>c a.1=true ∧ c a.2=true)
      have he : ∑ a∈A,cost a c=∑ a∈S,B*W c a.1 := by
        rw [show S=A.filter (fun a=>c a.1=true ∧ c a.2=true) from rfl,sum_filter]
      change (∑ a∈A,cost a c)≤∑ a∈R c,B*W c a.1
      rw [he]
      exact sum_le_sum_of_subset_of_nonneg
        (fun a ha=>hR c a (mem_filter.mp ha).1 (mem_filter.mp ha).2.1 (mem_filter.mp ha).2.2)
        (fun a _ _=>mul_nonneg hB (hW c a.1))

end ChaosF.Proofs
