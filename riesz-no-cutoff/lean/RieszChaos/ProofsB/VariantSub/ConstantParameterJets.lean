module

public import RieszChaos.ProofsB.VariantSub.SmoothInitialProfiles

/-! # Lifting weighted phase regularity to a constant-parameter chart -/

@[expose] public section
namespace RieszChaos.ProofsB
open Set
open scoped ContDiff

theorem variant_const_parameter_jets {ell : ℕ} {g : Phase → ℝ} (hg : ContDiff ℝ ∞ g)
    (hRapid : ∀ j k : ℕ,∃ A≥0,∀ z,japaneseBracket z^k*‖iteratedFDeriv ℝ j g z‖ ≤ A) :
    ContDiffOn ℝ ∞ (fun q : ParameterSpace ell×Phase=>g q.2) ((univ : Set (ParameterSpace ell))×ˢ univ) ∧
    ∀ j : ℕ,∃ A≥0,∀ q : ParameterSpace ell×Phase,
      japaneseBracket q.2^10*‖iteratedFDeriv ℝ j (fun p : ParameterSpace ell×Phase=>g p.2) q‖ ≤ A := by
  let P := ContinuousLinearMap.snd ℝ (ParameterSpace ell) Phase
  refine ⟨(hg.comp P.contDiff).contDiffOn,?_⟩
  intro j
  obtain ⟨A,hA,HA⟩ := hRapid j 10
  refine ⟨A,hA,?_⟩
  intro q
  change japaneseBracket q.2^10*‖iteratedFDeriv ℝ j (g ∘ P) q‖ ≤ A
  rw [P.iteratedFDeriv_comp_right hg q (by simp)]
  have hP : ‖P‖ ≤ 1 := ContinuousLinearMap.norm_snd_le ℝ _ _
  refine (mul_le_mul_of_nonneg_left (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _)
    (by positivity [japaneseBracket_pos q.2])).trans ?_
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  have hProd : ‖P‖^j ≤ 1 := pow_le_one₀ (norm_nonneg _) hP
  exact (mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (norm_nonneg _) hProd)
    (by positivity [japaneseBracket_pos q.2])).trans (HA q.2)

end RieszChaos.ProofsB
