module

public import ChaosF.Section4.Proofs.RunBlockB
public import ChaosF.Section3.Proofs.GtFinal
public import ChaosF.Section3.Proofs.VisitCounts
public import ChaosF.Section3.Proofs.ListCountsSmall
public import ChaosF.Section3.Proofs.ForestTwo
public import ChaosF.Section3.Proofs.OneList

/-! # Part F, Section 4, piece 2 (D): statements of the block counts and the good sets at one time (prefix `run_`) -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory Set Classical
open scoped ENNReal
open ChaosF ChaosF.S3

/-- The conclusion of `groups_tests_proof` for the confidence `a` and the label bound `m₀` (the `∃ m₀` removed). -/
def RunGroupsStmt (T pad Cf cf a : ℝ) (m₀ : ℕ) : Prop :=
  ∃ Ca : ℝ, 0 < Ca ∧ ∀ K C₁ : ℝ, 0 < K → 1 ≤ C₁ → ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ β : ℝ, BetaRange β → ∀ f : ℝ → Phase → ℝ, ChaosData T pad Cf cf f →
      ∀ φ : ℝ → ℝ → Phase → Phase, ReferenceFlow T pad f φ → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ t₀ ∈ Icc 0 T,
      ∀ k : ℝ, likelihoodScale N ≤ k → k ≤ C₁ * likelihoodScale N →
        ∃ G : Set (Config N), SampleGood a 1 (productLaw f t₀ N) G ∧ ∀ Z ∈ G, ∃ O : Finset (Fin N), (O.card : ℝ) ≤ Ca * likelihoodScale N ∧
          GroupClosed φ t₀ Z O ∧ ∀ O' : Finset (Fin N), O ⊆ O' → GroupClosed φ t₀ Z O' → RefTests φ t₀ β k Z m₀ K C O'

/-- The conclusion of `forest_counts_proof` for `m`, `m₀` and the constant `γ₀`. -/
def RunForestStmt (T pad Cf cf : ℝ) (m m₀ : ℕ) (γ₀ : ℝ) : Prop :=
  ∀ a K C₁ Λ₀ : ℝ, 0 < a → 0 < K → 1 ≤ C₁ → 0 < Λ₀ →
      ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ β : ℝ, BetaRange β → ∀ f : ℝ → Phase → ℝ, ChaosData T pad Cf cf f →
      ∀ φ : ℝ → ℝ → Phase → Phase, ReferenceFlow T pad f φ → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ t₀ ∈ Icc 0 T,
      ∀ k : ℝ, likelihoodScale N ≤ k → k ≤ C₁ * likelihoodScale N →
        ∃ G : Set (Config N), SampleGood a 1 (RepulsiveChaos.productLaw f t₀ N) G ∧ ∀ Z ∈ G,
          ForestOK₁ φ t₀ β k Z m m₀ K (Λ₀ * logScale N ^ m) C ∧ ForestOK₂ φ t₀ β k Z m m₀ K (Λ₀ * logScale N ^ m) γ₀

/-- `2^{(100315 η)}`-type scale dominates every fixed constant: for `N` large, `C ≤ exp (likelihoodScale N)`. -/
theorem run_exp_large (C : ℝ) : ∃ N₁ : ℕ, ∀ N : ℕ, N₁ ≤ N → C ≤ Real.exp (likelihoodScale N) := by
  have hp : 0 < 100315 * eta := by unfold eta; norm_num
  have ht : Filter.Tendsto (fun N : ℕ => (N : ℝ) ^ (100315 * eta)) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop hp).comp tendsto_natCast_atTop_atTop
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.1 (ht.eventually_ge_atTop (|C| + 1))
  refine ⟨N₁, fun N hN => ?_⟩
  have h1 := hN₁ N hN
  unfold likelihoodScale
  have h2 := Real.add_one_le_exp ((N : ℝ) ^ (100315 * eta))
  linarith [le_abs_self C]

/-- The good sets at one time `t₀` for all the block counts with the constants of the block: the intersection has confidence `a + 1`
(the counts are made with confidence `a + 2`), and for its points the five properties hold. -/
theorem run_time_good {N : ℕ} (f : ℝ → Phase → ℝ) (φ : ℝ → ℝ → Phase → Phase) (β T a Ca Cav δ Cs Λ γ₀ K Kg k CR c₁ : ℝ)
    (m₀ m : ℕ) (𝒦 : Finset ℝ) (hexp : 4 + (𝒦.card : ℝ) ≤ Real.exp (likelihoodScale N))
    (hg : ∀ t₀ ∈ Icc 0 T, ∃ G : Set (Config N), SampleGood (a + 2) 1 (productLaw f t₀ N) G ∧ ∀ Z ∈ G,
      ∃ O : Finset (Fin N), (O.card : ℝ) ≤ Ca * likelihoodScale N ∧ GroupClosed φ t₀ Z O ∧
        ∀ O' : Finset (Fin N), O ⊆ O' → GroupClosed φ t₀ Z O' → RefTests φ t₀ β k Z m₀ Kg CR O')
    (hv : ∀ t₀ ∈ Icc 0 T, ∃ G : Set (Config N), SampleGood (a + 2) 1 (productLaw f t₀ N) G ∧ ∀ Z ∈ G,
      ∃ O : Finset (Fin N), (O.card : ℝ) ≤ Cav * likelihoodScale N ∧ VisitOK φ t₀ Z O m K Cs)
    (hl : ∀ κ ∈ 𝒦, ∀ t₀ ∈ Icc 0 T, ∃ G : Set (Config N), SampleGood (a + 2) 1 (productLaw f t₀ N) G ∧ ∀ Z ∈ G,
      ∃ O : Finset (Fin N), (O.card : ℝ) ≤ δ * likelihoodScale N ∧ ListOK φ t₀ Z O m m₀ K κ c₁ Cs)
    (hf : ∀ t₀ ∈ Icc 0 T, ∃ G : Set (Config N), SampleGood (a + 2) 1 (productLaw f t₀ N) G ∧ ∀ Z ∈ G,
      ForestOK₁ φ t₀ β k Z m m₀ K Λ Cs ∧ ForestOK₂ φ t₀ β k Z m m₀ K Λ γ₀)
    (ho : ∀ t₀ ∈ Icc 0 T, ∃ G : Set (Config N), SampleGood (a + 2) 1 (productLaw f t₀ N) G ∧ ∀ Z ∈ G,
      OneListOK φ t₀ k Z m K Cs) :
    ∀ t₀ ∈ Icc 0 T, ∃ G : Set (Config N), SampleGood (a + 1) 1 (productLaw f t₀ N) G ∧ ∀ Z ∈ G,
      (∃ O : Finset (Fin N), (O.card : ℝ) ≤ Ca * likelihoodScale N ∧ GroupClosed φ t₀ Z O ∧
        ∀ O' : Finset (Fin N), O ⊆ O' → GroupClosed φ t₀ Z O' → RefTests φ t₀ β k Z m₀ Kg CR O') ∧
      (∃ O : Finset (Fin N), (O.card : ℝ) ≤ Cav * likelihoodScale N ∧ VisitOK φ t₀ Z O m K Cs) ∧
      (∀ κ ∈ 𝒦, ∃ O : Finset (Fin N), (O.card : ℝ) ≤ δ * likelihoodScale N ∧ ListOK φ t₀ Z O m m₀ K κ c₁ Cs) ∧
      ForestOK₁ φ t₀ β k Z m m₀ K Λ Cs ∧ ForestOK₂ φ t₀ β k Z m m₀ K Λ γ₀ ∧ OneListOK φ t₀ k Z m K Cs := by
  choose! Gl hGl using hl
  intro t₀ ht
  obtain ⟨Gg, hGg, hGg'⟩ := hg t₀ ht
  obtain ⟨Gv, hGv, hGv'⟩ := hv t₀ ht
  obtain ⟨Gf, hGf, hGf'⟩ := hf t₀ ht
  obtain ⟨Go, hGo, hGo'⟩ := ho t₀ ht
  have hlist : SampleGood (a + 2) (𝒦.card : ℝ) (productLaw f t₀ N) (⋂ κ ∈ 𝒦, Gl κ t₀) :=
    run_sg_biInter (fun κ => Gl κ t₀) 𝒦 (fun κ hκ => (hGl κ hκ t₀ ht).1)
  have hall : SampleGood (a + 2) (1 + 1 + (𝒦.card : ℝ) + 1 + 1) (productLaw f t₀ N)
      (Gg ∩ Gv ∩ (⋂ κ ∈ 𝒦, Gl κ t₀) ∩ Gf ∩ Go) :=
    run_sg_inter (run_sg_inter (run_sg_inter (run_sg_inter hGg hGv (by norm_num) (by norm_num))
      hlist (by positivity) (by positivity)) hGf (by positivity) (by norm_num)) hGo (by positivity) (by norm_num)
  refine ⟨Gg ∩ Gv ∩ (⋂ κ ∈ 𝒦, Gl κ t₀) ∩ Gf ∩ Go,
    run_sg_weaken (run_sg_const hall (by linarith)) (by linarith) hexp, ?_⟩
  rintro Z ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩
  exact ⟨hGg' Z h1, hGv' Z h2, fun κ hκ => (hGl κ hκ t₀ ht).2 Z (Set.mem_iInter₂.1 h3 κ hκ),
    (hGf' Z h4).1, (hGf' Z h4).2, hGo' Z h5⟩

end ChaosF.Proofs

end
