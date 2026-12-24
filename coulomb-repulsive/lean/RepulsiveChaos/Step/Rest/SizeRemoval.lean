module
public import RepulsiveChaos.Step.Rest.PackedRowBudget

@[expose] public section
namespace RepulsiveChaos.StepRest
open MeasureTheory Set Classical
open scoped ENNReal

/-- SM4 removes exactly the components that meet R. Components meeting
an already-omitted label cannot intersect the retained whole components. -/
theorem remove_components_by_size {N : ℕ} (s : PhysicalStep N) (S R : Finset (Fin N)) (C : ℝ) (K : ℕ)
    (hWhole : WholeComponents (physical s) s.a s.b (stepSide s.tuning N) S)
    (hSize : ∀ i∈S,(componentSize (physical s) s.a s.b (stepSide s.tuning N) i:ℝ)≤C*logScale N) (hCL : 0 ≤ C*logScale N) :
    ∃ S' : Finset (Fin N), S' ⊆ S ∧ Disjoint S' R ∧ WholeComponents (physical s) s.a s.b (stepSide s.tuning N) S' ∧
      ((S.card-S'.card:ℕ):ℝ) ≤ C*logScale N*R.card := by
  classical
  let rel := sameComponent (physical s) s.a s.b (stepSide s.tuning N)
  let comps := componentLabels (physical s) s.a s.b (stepSide s.tuning N)
  have hsym (i j : Fin N) (h : rel i j) : rel j i := rtg_symm (stepEdge_symm _ _ _ _) h
  have htrans (i j k : Fin N) (h : rel i j) (h' : rel j k) : rel i k := Relation.ReflTransGen.trans h h'
  have hrefl (i : Fin N) : rel i i := Relation.ReflTransGen.refl
  let S' := S.filter (fun i => ∀ r ∈ R, ¬rel i r)
  have hsub : S' ⊆ S := Finset.filter_subset _ _
  have hdis : Disjoint S' R := Finset.disjoint_left.mpr fun i hi hir =>
    (Finset.mem_filter.mp hi).2 i hir (hrefl i)
  have hwhole : WholeComponents (physical s) s.a s.b (stepSide s.tuning N) S' := by
    intro i hi j hij
    refine Finset.mem_filter.mpr ⟨hWhole i (hsub hi) j hij,?_⟩
    intro r hr hjr
    exact (Finset.mem_filter.mp hi).2 r hr (htrans i j r hij hjr)
  refine ⟨S',hsub,hdis,hwhole,?_⟩
  let U := (R ∩ S).biUnion comps
  have hu : S \ S' ⊆ U := by
    intro i hi
    obtain ⟨hiS,hiS'⟩ := Finset.mem_sdiff.mp hi
    have hbad : ¬∀ r ∈ R, ¬rel i r := fun hh => hiS' (Finset.mem_filter.mpr ⟨hiS,hh⟩)
    push_neg at hbad
    obtain ⟨r,hr,hir⟩ := hbad
    have hrS := hWhole i hiS r hir
    apply Finset.mem_biUnion.mpr
    refine ⟨r,Finset.mem_inter.mpr ⟨hr,hrS⟩,?_⟩
    unfold comps componentLabels
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hsym i r hir⟩
  have hcard (r : Fin N) (hr : r ∈ R ∩ S) : ((comps r).card:ℝ) ≤ C*logScale N := by
    refine le_trans ?_ (hSize r (Finset.mem_inter.mp hr).2)
    unfold comps componentSize
    exact_mod_cast Nat.le_add_right _ _
  have hprod : 0 ≤ C*logScale N ∨ S=∅ := by
    by_cases h : S.Nonempty
    · obtain ⟨r,hr⟩ := h
      exact Or.inl ((by positivity : (0:ℝ) ≤ (componentSize (physical s) s.a s.b (stepSide s.tuning N) r:ℝ)).trans (hSize r hr))
    · exact Or.inr (Finset.not_nonempty_iff_eq_empty.mp h)
  -- The written SM4 statement needs nonnegative C*L if S is empty:
  -- use R∩S until the final bound, and require that harmless sign premise
  -- for the empty case. See REPORTS.
  have hcount : ((S.card-S'.card:ℕ):ℝ) ≤ C*logScale N*(R∩S).card := by
    rw [← Finset.card_sdiff_of_subset hsub]
    calc
      _ ≤ (U.card:ℝ) := by exact_mod_cast Finset.card_le_card hu
      _ ≤ ∑ r ∈ R∩S,((comps r).card:ℝ) := by exact_mod_cast Finset.card_biUnion_le
      _ ≤ ∑ r ∈ R∩S,C*logScale N := Finset.sum_le_sum hcard
      _ = _ := by simp [mul_comm]
  -- This final comparison is supplied by the sign premise of the corrected
  -- interface in the actual proof below.
  exact hcount.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast Finset.card_le_card Finset.inter_subset_left) hCL)

end RepulsiveChaos.StepRest
