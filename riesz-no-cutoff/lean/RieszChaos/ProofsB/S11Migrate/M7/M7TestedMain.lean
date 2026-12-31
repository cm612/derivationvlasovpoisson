module

public import RieszChaos.ProofsB.S11Migrate.M7.M7TestedStep

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped BigOperators Topology ENNReal InnerProductSpace

namespace RieszChaos.ProofsB.S11Migrate.M7

open RieszChaos
open RieszChaos.ProofsB.S10
open RieszChaos.ProofsB.S10Corrected
open RieszChaos.ProofsB.S5Additive

/-- Monotonicity of `M7TestedSteps` in the scale constant `K` on the
nonnegative majorants. -/
lemma m7TestedSteps_mono_K
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {flow : IndependentVlasovFlow α T f} {n : ℕ} {s : ℝ} {N : ℕ}
    {i j : Fin N} {Z : Config N} {c K₁ K₂ : ℝ}
    (hrow : IsSignScaleRow row) (hN : 1 ≤ N)
    (hK₁ : 0 ≤ K₁) (hK₁₂ : K₁ ≤ K₂)
    (h : M7TestedSteps c K₁ α T f χ row flow n s N i j Z) :
    M7TestedSteps c K₂ α T f χ row flow n s N i j Z := by
  intro t delta tau hdelta_nonneg htau_nonneg hdelta_bounds htau_bounds
  have hle := h t delta tau hdelta_nonneg htau_nonneg hdelta_bounds htau_bounds
  let I : Finset (Fin N) := predictionIndexSet i j
  have hJK_le : ∀ k : Fin N,
      predictionJK K₁ row N (signB row N) flow.Φ s i k Z ≤
        predictionJK K₂ row N (signB row N) flow.Φ s i k Z := by
    intro k
    unfold predictionJK
    exact mul_le_mul_of_nonneg_right hK₁₂
      (predictionJ_nonneg hrow hN (Or.inl rfl) flow.Φ s i k Z)
  have hJK_le' : ∀ k p : Fin N,
      predictionJK K₁ row N (signB row N) flow.Φ s k p Z ≤
        predictionJK K₂ row N (signB row N) flow.Φ s k p Z := by
    intro k p
    unfold predictionJK
    exact mul_le_mul_of_nonneg_right hK₁₂
      (predictionJ_nonneg hrow hN (Or.inl rfl) flow.Φ s k p Z)
  have hsum_le : (∑ k ∈ I,
        predictionJK K₁ row N (signB row N) flow.Φ s i k Z * delta k) ≤
      ∑ k ∈ I,
        predictionJK K₂ row N (signB row N) flow.Φ s i k Z * delta k := by
    refine Finset.sum_le_sum ?_
    intro k hk
    have hk' : k ∈ predictionIndexSet i j := by simpa [I] using hk
    exact mul_le_mul_of_nonneg_right (hJK_le k) (hdelta_nonneg k hk')
  have hrow_le : predictionRowSum
        (fun k p => predictionJK K₁ row N (signB row N) flow.Φ s k p Z) I i ≤
      predictionRowSum
        (fun k p => predictionJK K₂ row N (signB row N) flow.Φ s k p Z) I i := by
    unfold predictionRowSum
    refine Finset.sum_le_sum ?_
    intro k hk
    exact hJK_le' i k
  have hsum_le' : (∑ k ∈ predictionIndexSet i j,
        predictionJK K₁ row N (signB row N) flow.Φ s i k Z * delta k) ≤
      ∑ k ∈ predictionIndexSet i j,
        predictionJK K₂ row N (signB row N) flow.Φ s i k Z * delta k := by
    simpa [I] using hsum_le
  have hrow_le' : predictionRowSum
        (fun k p => predictionJK K₁ row N (signB row N) flow.Φ s k p Z)
        (predictionIndexSet i j) i ≤
      predictionRowSum
        (fun k p => predictionJK K₂ row N (signB row N) flow.Φ s k p Z)
        (predictionIndexSet i j) i := by
    simpa [I] using hrow_le
  have htau_le' := mul_le_mul_of_nonneg_right hrow_le' htau_nonneg
  intro u hu
  have hle_u := hle u hu
  linarith [hle_u, hsum_le', htau_le']

/-- **Eventual uniform tested-step theorem.**  On the one-row good event
`PredictionGoodRow 1`, for all large `N` and uniformly in `s ∈ [0,T]`, the
tested step `M7TestedSteps 2 K` holds for every `K` at least the explicit
threshold `18 * m7UniformSplitC`, conditional on the two exact named inputs:
the tested `mathcalTs` successor variation identity and the perturbed-path
comparison predicate. -/
theorem m7TestedSteps_eventually
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    (flow : IndependentVlasovFlow α T f) {n : ℕ}
    (hα : IsRieszExponent α) (hχ : SmoothCutoff χ)
    (hrow : IsSignScaleRow row) (hdα : (row.d : ℝ) ≤ 2 - α)
    (hId : ∀ᶠ N : ℕ in atTop,
      ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ (i j : Fin N) (Z : Config N),
        PredictionGoodRow 1 α T f χ row flow s N Z →
          M7TestedStepIdentity α T f χ row flow n s N i j Z)
    (hCmp : ∀ᶠ N : ℕ in atTop,
      ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ (i j : Fin N) (Z : Config N),
        PredictionGoodRow 1 α T f χ row flow s N Z →
          M7TestedStepComparison α T f χ row flow n s N i j Z) :
    ∃ K₀ : ℝ, 0 ≤ K₀ ∧ ∀ K : ℝ, K₀ ≤ K →
      ∀ᶠ N : ℕ in atTop,
        ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ (i j : Fin N) (Z : Config N),
          PredictionGoodRow 1 α T f χ row flow s N Z →
            M7TestedSteps 2 K α T f χ row flow n s N i j Z := by
  let K₀ : ℝ := 18 * m7UniformSplitC α row χ hχ
  have hK₀0 : 0 ≤ K₀ := by
    dsimp [K₀]
    have := m7UniformSplitC_nonneg hα row χ hχ
    positivity
  refine ⟨K₀, hK₀0, ?_⟩
  intro K hK
  have hd : (row.d : ℝ) < 1 := by
    rcases hrow with rfl | rfl <;>
      norm_num [scalesRowSubcritical, scalesRowCoulomb]
  filter_upwards [hId, hCmp] with N hIdN hCmpN
  intro s hs i j Z hgood
  exact m7TestedSteps_of_inputs_uniform (flow := flow) (n := n) (s := s)
    (N := N) (i := i) (j := j) (Z := Z) (K := K)
    hα hχ hrow hd hdα hK (hIdN s hs i j Z hgood)
    (hCmpN s hs i j Z hgood)


/-- Existential-threshold form of `m7TestedSteps_eventually`. -/
theorem m7TestedSteps_exists_threshold
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    (flow : IndependentVlasovFlow α T f) {n : ℕ}
    (hα : IsRieszExponent α) (hχ : SmoothCutoff χ)
    (hrow : IsSignScaleRow row) (hdα : (row.d : ℝ) ≤ 2 - α)
    (hId : ∀ᶠ N : ℕ in atTop,
      ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ (i j : Fin N) (Z : Config N),
        PredictionGoodRow 1 α T f χ row flow s N Z →
          M7TestedStepIdentity α T f χ row flow n s N i j Z)
    (hCmp : ∀ᶠ N : ℕ in atTop,
      ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ (i j : Fin N) (Z : Config N),
        PredictionGoodRow 1 α T f χ row flow s N Z →
          M7TestedStepComparison α T f χ row flow n s N i j Z) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ᶠ N : ℕ in atTop,
        ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ (i j : Fin N) (Z : Config N),
          PredictionGoodRow 1 α T f χ row flow s N Z →
            M7TestedSteps 2 K α T f χ row flow n s N i j Z := by
  obtain ⟨K₀, hK₀0, hK₀⟩ := m7TestedSteps_eventually (flow := flow) (n := n)
    hα hχ hrow hdα hId hCmp
  exact ⟨K₀, hK₀0, hK₀ K₀ le_rfl⟩

end RieszChaos.ProofsB.S11Migrate.M7
