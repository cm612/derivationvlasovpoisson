module

public import RieszChaos.ProofsB.VarSup.CommonOperator
public import RieszChaos.ProofsB.VarSup.GramFrame
public import RieszChaos.ProofsB.VarSup.GramError
public import RieszChaos.ProofsB.VarSup.Compression
public import RieszChaos.ProofsB.VarSup.ScaleGap

/-! # From the smallest-scale encounters to the full Fisher gap -/

@[expose] public section
namespace RieszChaos.ProofsB
open MeasureTheory Set
open scoped InnerProduct

/-- The constants are fixed before the scale and the score family. The perturbation
cost K may include the change to the mixture law. The spectral assumption is only
the upper bound for the initial Fisher matrix. -/
theorem varSup_gap_window {α T : ℝ} (hα : 2 < α ∧ α < 3) (hT : 0 < T)
    (L H E S : ℝ) (hL : 0 ≤ L) (hH : 0 ≤ H) (hE : 0 ≤ E) (hS : 0 ≤ S)
    : ∃ δ ∈ Ioc 0 T, ∀ a b B K : ℝ, 0 < a → 0 < b → 0 ≤ B →
    ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → ∀ {f : ℝ → Phase → ℝ},
      BaseProfile α T f → ∀ D : LinearisedPropagatorData α T f,
      (∀ s ∈ profileTimeInterval T, ∀ x y : Phase,
        ‖rieszField α f s (position x) - rieszField α f s (position y)‖ ≤ L * phaseDist x y) →
      (∀ s ∈ profileTimeInterval T, ∀ z, japaneseBracket z ^ 8 * ‖f s z‖ ≤ H) →
      (∀ s ∈ profileTimeInterval T, ∀ z : Phase, ‖rieszField α f s (position z)‖ ≤ E) →
      (∀ s ∈ profileTimeInterval T, ∀ z : Phase, ‖velocityScore f s z‖ ≤ S) →
      ∀ t ∈ Icc 0 δ, ∀ {ell : ℕ} (P : ParameterizedLaw ell) (r : ℝ) (N : ℕ)
        (η : ParameterSpace ell) (v : Fin ell → Lp ℝ 2 (vlasovMeasure f 0)),
        fisherInitial P r η = varSupGram v →
        matrixLoewnerLE (fisherInitial P r η) (B • 1) →
        matrixHSSq (fisherTime P r N t η - varSupGram (fun i => D.Ufam t 0 (v i))) ≤ K →
        ∀ s : Finset (Fin ell × Fin ell), a*(m:ℝ)^10 ≤ s.card →
          (∀ p ∈ s, b*(m:ℝ)^(α-7) ≤ |inner ℝ (v p.1) (J_t D.Tfam t (v p.2))|) →
          (a*b^2/4)*(m:ℝ)^(2*(α-2)) ≤ posteriorFullHSSq P r N t η := by
  obtain ⟨δ,hδ,M,_,hcov⟩ := varSup_common_operator hα hT L H E S hL hH hE hS
  refine ⟨δ,hδ,?_⟩
  intro a b B K ha hb hB
  obtain ⟨m₀,hgap⟩ := varSup_scale_gap hα a b (2*(K+B^2*M)) ha hb
  refine ⟨m₀,?_⟩
  intro m hm f hf D hlip hdec field score t ht ell P r N η v h0 hv hk s hcard hentry
  obtain ⟨hR,hM⟩ := hcov hf D hlip hdec field score t ht
  rw [h0] at hv
  have hframe := varSup_gram_frame v B hB hv
  have hcomp := (varSup_compression v B hB hframe _ hR).trans
    (mul_le_mul_of_nonneg_left hM (sq_nonneg B))
  unfold posteriorFullHSSq
  rw [h0]
  refine hgap m hm (varSupMatrix v (-J_t D.Tfam t)) _ s hcard ?_
    (varSup_gram_error v (D.Ufam t 0) (J_t D.Tfam t) _ K (B^2*M) hk hcomp)
  intro p hp
  change _ ≤ |inner ℝ (v p.1) (-(J_t D.Tfam t (v p.2)))|
  rw [inner_neg_right, abs_neg]
  exact hentry p hp

theorem varSup_fisher_gap {α T : ℝ} (hα : 2 < α ∧ α < 3) (hT : 0 < T)
    (L H E S : ℝ) (hL : 0 ≤ L) (hH : 0 ≤ H) (hE : 0 ≤ E) (hS : 0 ≤ S)
    (a b B K : ℝ) (ha : 0 < a) (hb : 0 < b) (hB : 0 ≤ B) :
    ∃ δ ∈ Ioc 0 T, ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → ∀ {f : ℝ → Phase → ℝ},
      BaseProfile α T f → ∀ D : LinearisedPropagatorData α T f,
      (∀ s ∈ profileTimeInterval T, ∀ x y : Phase,
        ‖rieszField α f s (position x) - rieszField α f s (position y)‖ ≤ L * phaseDist x y) →
      (∀ s ∈ profileTimeInterval T, ∀ z, japaneseBracket z ^ 8 * ‖f s z‖ ≤ H) →
      (∀ s ∈ profileTimeInterval T, ∀ z : Phase, ‖rieszField α f s (position z)‖ ≤ E) →
      (∀ s ∈ profileTimeInterval T, ∀ z : Phase, ‖velocityScore f s z‖ ≤ S) →
      ∀ t ∈ Icc 0 δ, ∀ {ell : ℕ} (P : ParameterizedLaw ell) (r : ℝ) (N : ℕ)
        (η : ParameterSpace ell) (v : Fin ell → Lp ℝ 2 (vlasovMeasure f 0)),
        fisherInitial P r η = varSupGram v →
        matrixLoewnerLE (fisherInitial P r η) (B • 1) →
        matrixHSSq (fisherTime P r N t η - varSupGram (fun i => D.Ufam t 0 (v i))) ≤ K →
        ∀ s : Finset (Fin ell × Fin ell), a*(m:ℝ)^10 ≤ s.card →
          (∀ p ∈ s, b*(m:ℝ)^(α-7) ≤ |inner ℝ (v p.1) (J_t D.Tfam t (v p.2))|) →
          (a*b^2/4)*(m:ℝ)^(2*(α-2)) ≤ posteriorFullHSSq P r N t η := by
  obtain ⟨δ,hδ,hgap⟩ := varSup_gap_window hα hT L H E S hL hH hE hS
  exact ⟨δ,hδ,hgap a b B K ha hb hB⟩

end RieszChaos.ProofsB
