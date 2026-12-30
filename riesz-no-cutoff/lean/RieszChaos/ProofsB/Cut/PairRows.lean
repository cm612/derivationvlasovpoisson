module

public import RieszChaos.ProofsB.Cut.TrpMixture
public import RieszChaos.ProofsB.Cut.PairSize

@[expose] public section
namespace RieszChaos.ProofsB
open Filter MeasureTheory Set

/-- The time weight outside the offset interval never enters this integral. -/
noncomputable def cut_pair_term (D : CutTrial) (n N : ℕ) (s : ℝ) (w : ℝ → ℝ)
    (i j : Fin N) (Z : Config N) :=
  ∫ u in Ioc 0 (signH D.row N), w u * cut_raw D n N s i j u Z

theorem cut_pair_signed_fixed (H : cut_signed_rows) (D : CutTrial) :
    cut_uniform D (fun N => (signRstar D.row N ^ (2 + (D.row.d : ℝ)) / signH D.row N)^2)
      fun n N s B => ∀ i j k l : Fin N, i < j → k < l → cut_pair_disjoint (i,j) (k,l) →
      ∀ u : Fin 2 → ℝ, (∀ e, u e ∈ Icc 0 (signH D.row N)) →
      |∫ Z, cut_raw D n N s i j (u 0) Z * cut_raw D n N s k l (u 1) Z
        ∂productLaw (D.F N) s N| ≤ B := by
  filter_upwards [H D 2 (by norm_num)] with n hn
  intro η hη
  obtain ⟨C,hC,hN⟩ := hn η hη
  refine ⟨C,hC,hN.mono ?_⟩
  intro N h s hs i j k l hij hkl hd u hu
  let b : Fin 2 → SignBlock N := ![.pair i j hij.ne, .pair k l hkl.ne]
  have hdis : SignBlocksDisjoint b := by
    intro e f hef
    fin_cases e <;> fin_cases f
    · exact (hef rfl).elim
    · exact (cut_pair_disjoint_iff _ _).mp hd
    · exact ((cut_pair_disjoint_iff _ _).mp hd).symm
    · exact (hef rfl).elim
  have hv : ∀ e, (b e).valid := by intro e; fin_cases e <;> trivial
  have hm : ∀ e z z', |(b e).multiplier z z'| ≤
      if (b e).isTriple then switchS D.row N z z' else 1 := by
    intro e z z'
    fin_cases e <;> simp [b,SignBlock.multiplier,SignBlock.isTriple]
  have hc : signTripleCount b = 0 := by
    simp [signTripleCount, Fin.sum_univ_two, b, SignBlock.isTriple]
  have hh := (h s hs b hdis hv hm u hu).2
  rw [hc] at hh
  simpa [Fin.prod_univ_two,b,cut_block_value] using hh

end RieszChaos.ProofsB
