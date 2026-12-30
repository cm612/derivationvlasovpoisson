module

public import RieszChaos.ProofsB.Cut.CutMicroOfSign

@[expose] public section

namespace RieszChaos.ProofsB

open MeasureTheory Set Filter

/-- Ordered triples from the summation in `cut_triple`. -/
structure CutTripleIndex (N : ℕ) where
  i : Fin N
  j : Fin N
  k : Fin N
  hij : i ≠ j
  hk : k ∈ predictionIndexSet i j

/-- The actual multiplier block associated to one summand. -/
def cut_triple_block {N : ℕ} (a : CutTripleIndex N) (Θ : Phase → Phase → ℝ) : SignBlock N :=
  .triple a.i a.j a.k a.hij (mem_predictionIndexSet.mp a.hk).1.symm
    (mem_predictionIndexSet.mp a.hk).2.symm Θ

noncomputable def cut_triple_value (D : CutTrial) (n N : ℕ) (s : ℝ)
    (Θ : Phase → Phase → ℝ) (a : CutTripleIndex N) (u : ℝ) (Z : Config N) :=
  cut_raw D n N s a.i a.j u Z * Θ (Z a.i) (Z a.k)

def cut_triple_disjoint {N : ℕ} (a b : CutTripleIndex N) : Prop :=
  Disjoint ({a.i, a.j, a.k} : Finset (Fin N)) {b.i, b.j, b.k}

/-- The six-label term at fixed offsets, conditional on the signed rows. -/
theorem cut_triple_six_fixed_conditional (H : cut_signed_rows) (D : CutTrial) :
    cut_uniform D (fun N =>
      (signRstar D.row N ^ (2 + (D.row.d : ℝ)) / signH D.row N)^2)
      fun n N s B =>
        ∀ a b : CutTripleIndex N, cut_triple_disjoint a b →
        ∀ Θ : Phase → Phase → ℝ, Measurable (Function.uncurry Θ) →
          (∀ z z', |Θ z z'| ≤ switchS D.row N z z') →
        ∀ u ∈ Icc 0 (signH D.row N), ∀ v ∈ Icc 0 (signH D.row N),
          let X := fun Z =>
            cut_triple_value D n N s Θ a u Z * cut_triple_value D n N s Θ b v Z
          Integrable X (productLaw (D.F N) s N) ∧
          |∫ Z, X Z ∂productLaw (D.F N) s N| ≤ B * signM D.row N ^ 2 := by
  filter_upwards [H D 2 (by norm_num)] with n hn
  intro η hη
  obtain ⟨C, hC, hN⟩ := hn η hη
  refine ⟨C, hC, ?_⟩
  filter_upwards [hN] with N hN
  intro s hs a b hab Θ hΘ hΘb u hu v hv
  let blocks : Fin 2 → SignBlock N := ![cut_triple_block a Θ, cut_triple_block b Θ]
  have hdis : SignBlocksDisjoint blocks := by
    intro e f hef
    fin_cases e <;> fin_cases f
    · exact (hef rfl).elim
    · exact hab
    · exact hab.symm
    · exact (hef rfl).elim
  have hvalid : ∀ e, SignBlock.valid (blocks e) := by
    intro e
    fin_cases e <;> exact hΘ
  have hbound : ∀ e z w, |(blocks e).multiplier z w| ≤
      if (blocks e).isTriple then switchS D.row N z w else 1 := by
    intro e z w
    fin_cases e <;> simpa [blocks, cut_triple_block, SignBlock.multiplier,
      SignBlock.isTriple] using hΘb z w
  have hoff : ∀ e : Fin 2, (![u, v] : Fin 2 → ℝ) e ∈ Icc 0 (signH D.row N) := by
    intro e
    fin_cases e
    · exact hu
    · exact hv
  have hcount : signTripleCount blocks = 2 := by
    simp [signTripleCount, Fin.sum_univ_two, blocks, cut_triple_block, SignBlock.isTriple]
  have h := hN s hs blocks hdis hvalid hbound ![u, v] hoff
  dsimp only at h
  rw [hcount] at h
  simpa [Fin.prod_univ_two, blocks, cut_triple_block, cut_block_value, cut_triple_value,
    mul_comm (Θ _ _) (cut_raw ..)] using h

end RieszChaos.ProofsB
