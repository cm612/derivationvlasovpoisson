module

public import RieszChaos.ProofsB.Cut.TripleMoment

@[expose] public section
namespace RieszChaos.ProofsB
open MeasureTheory Filter Set

/-- Bounds for the five configurations with a common label. In the
three- and four-label cases the cost includes both kinds of prediction. -/
def cut_triple_incident : Prop :=
  ∀ D : CutTrial, cut_uniform D (fun _ => 1) fun n N s K =>
    ∀ a b : CutTripleIndex N, ¬cut_triple_disjoint a b →
    ∀ β : ℝ → ℝ, Measurable β → (∀ t, |β t| ≤ 1) →
    ∀ Θ : Phase → Phase → ℝ, Measurable (Function.uncurry Θ) →
    (∀ z z', |Θ z z'| ≤ switchS D.row N z z') →
    let X := fun Z => cut_triple_piece D n N s β Θ a Z * cut_triple_piece D n N s β Θ b Z
    Integrable X (productLaw (D.F N) s N) ∧
      (∫ Z, X Z ∂productLaw (D.F N) s N) ≤ K * cut_triple_unit D.row N (cut_six_count (a,b))

def cut_triple_separate : Prop :=
  ∀ D : CutTrial, cut_uniform D (fun N => (signRstar D.row N ^ (2 + (D.row.d : ℝ)))^2)
    fun n N s B =>
    ∀ a b : CutTripleIndex N, cut_triple_disjoint a b →
    ∀ β : ℝ → ℝ, Measurable β → (∀ t, |β t| ≤ 1) →
    ∀ Θ : Phase → Phase → ℝ, Measurable (Function.uncurry Θ) →
    (∀ z z', |Θ z z'| ≤ switchS D.row N z z') →
    let X := fun Z => cut_triple_piece D n N s β Θ a Z * cut_triple_piece D n N s β Θ b Z
    Integrable X (productLaw (D.F N) s N) ∧
      |∫ Z, X Z ∂productLaw (D.F N) s N| ≤ B * signM D.row N ^ 2

/-- Inject all six slots into the label set when the blocks are disjoint. -/
theorem cut_triple_disjoint_count {N : ℕ} {a b : CutTripleIndex N}
    (h : cut_triple_disjoint a b) : cut_six_count (a,b) = 6 := by
  have eq : Finset.univ.image (cut_six_slots (a,b)) =
      ({a.i,a.j,a.k} : Finset (Fin N)) ∪ {b.i,b.j,b.k} := by
    ext j
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_union,
      Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨i, rfl⟩
      fin_cases i <;> simp [cut_six_slots]
    · rintro ((rfl | rfl | rfl) | (rfl | rfl | rfl))
      · exact ⟨0,rfl⟩
      · exact ⟨1,rfl⟩
      · exact ⟨2,rfl⟩
      · exact ⟨3,rfl⟩
      · exact ⟨4,rfl⟩
      · exact ⟨5,rfl⟩
  obtain ⟨hi,hj⟩ := mem_predictionIndexSet.mp a.hk
  obtain ⟨hi',hj'⟩ := mem_predictionIndexSet.mp b.hk
  rw [cut_six_count, eq, Finset.card_union_of_disjoint h]
  simp [a.hij,b.hij,hi.symm,hj.symm,hi'.symm,hj'.symm]

end RieszChaos.ProofsB
