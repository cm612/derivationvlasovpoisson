module
public import ChaosF.Section7.Proofs.SignedSelectedEvent

@[expose] public section
namespace ChaosF.S7
open Set MeasureTheory
open scoped ENNReal

/-- Keep every valid prescribed selection on the resulting good event.
In particular, the survivor list certified by the coarse event need
not be picked measurably: only the selected tube and weighted tests
used when conditioning have to be measurable. -/
theorem signed_every_selection {Ω ι : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (I : Finset ι) (Base : Set Ω) (hBase : MeasurableSet Base)
    (A U : ι → Set Ω) (hA : ∀ i∈I, MeasurableSet (A i)) (hU : ∀ i∈I, MeasurableSet (U i))
    (ε₀ ε : ℝ≥0∞) (hBasep : μ Baseᶜ ≤ ε₀)
    (hp : ∀ i∈I, μ (Base ∩ A i ∩ (U i)ᶜ) ≤ ε) :
    ∃ G : Set Ω, MeasurableSet G ∧ μ Gᶜ ≤ ε₀+(I.card:ℝ≥0∞)*ε ∧
      G ⊆ Base ∧ ∀ x∈G, ∀ i∈I, x∈A i → x∈U i := by
  classical
  let B := fun i => Base ∩ A i ∩ (U i)ᶜ
  let G := Base \ ⋃ i∈I, B i
  have hBm (i) (hi : i∈I) : MeasurableSet (B i) := (hBase.inter (hA i hi)).inter (hU i hi).compl
  refine ⟨G,hBase.diff (Finset.measurableSet_biUnion I hBm),?_,diff_subset,?_⟩
  · unfold G
    rw [compl_diff,union_comm]
    refine (measure_union_le _ _).trans (add_le_add hBasep ?_)
    exact (measure_biUnion_finset_le _ _).trans ((Finset.sum_le_sum hp).trans_eq (by simp [nsmul_eq_mul]))
  · intro x hx i hi ha
    by_contra hn
    exact hx.2 (mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨hi,⟨⟨hx.1,ha⟩,hn⟩⟩⟩)

end ChaosF.S7
