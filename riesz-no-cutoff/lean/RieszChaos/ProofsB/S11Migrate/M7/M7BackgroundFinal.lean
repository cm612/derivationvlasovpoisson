module

public import RieszChaos.ProofsB.S11Migrate.M7.M7BackgroundStepMain
public import RieszChaos.ProofsB.S3.GoodRowDefs

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Filter Topology
open scoped BigOperators Topology ENNReal InnerProductSpace

namespace RieszChaos.ProofsB.S11Migrate.M7

open RieszChaos
open RieszChaos.ProofsB.S10
open RieszChaos.ProofsB.S10Corrected

/-- Monotonicity of `M7BackgroundSteps` in the scale constant `K` on the
nonnegative majorants. -/
lemma m7BackgroundSteps_mono_K
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {flow : IndependentVlasovFlow α T f} {n : ℕ} {s : ℝ} {N : ℕ}
    {i j : Fin N} {Z : Config N} {c K₁ K₂ : ℝ}
    (hrow : IsSignScaleRow row) (hN : 1 ≤ N)
    (hK₁ : 0 ≤ K₁) (hK₁₂ : K₁ ≤ K₂)
    (h : M7BackgroundSteps c K₁ α T f χ row flow n s N i j Z) :
    M7BackgroundSteps c K₂ α T f χ row flow n s N i j Z := by
  intro t delta hdelta_nonneg hdelta_bounds
  intro k hk u hu
  let lval : ℝ := if t + 1 = n then signBPrime row N else signB row N
  have hlval : lval = signB row N ∨ lval = signBPrime row N := by
    dsimp [lval]; split_ifs <;> simp
  have hle := h t delta hdelta_nonneg hdelta_bounds k hk u hu
  have hJK_le : ∀ a b : Fin N,
      predictionJK K₁ row N lval flow.Φ s a b Z ≤
        predictionJK K₂ row N lval flow.Φ s a b Z := by
    intro a b
    unfold predictionJK
    exact mul_le_mul_of_nonneg_right hK₁₂
      (predictionJ_nonneg hrow hN hlval flow.Φ s a b Z)
  have hB_le : predictionBStar
        (fun k p => predictionJK K₁ row N lval flow.Φ s k p Z)
        (predictionIndexSet i j) delta k ≤
      predictionBStar
        (fun k p => predictionJK K₂ row N lval flow.Φ s k p Z)
        (predictionIndexSet i j) delta k := by
    unfold predictionBStar
    refine Finset.sum_le_sum ?_
    intro p hp
    exact mul_le_mul_of_nonneg_right (hJK_le k p)
      (add_nonneg (hdelta_nonneg k hk) (hdelta_nonneg p hp))
  have hle' : variationSize
      (backgroundVariationTs α T χ row flow.Φ n s N i j (t + 1) k u Z) u ≤
      c * predictionW α χ row N lval i j k Z +
        predictionBStar
          (fun k p => predictionJK K₁ row N lval flow.Φ s k p Z)
          (predictionIndexSet i j) delta k := by
    simpa [lval] using hle
  have hfin : c * predictionW α χ row N lval i j k Z +
      predictionBStar
        (fun k p => predictionJK K₁ row N lval flow.Φ s k p Z)
        (predictionIndexSet i j) delta k ≤
      c * predictionW α χ row N lval i j k Z +
        predictionBStar
          (fun k p => predictionJK K₂ row N lval flow.Φ s k p Z)
          (predictionIndexSet i j) delta k := by
    linarith [hB_le]
  have hout := hle'.trans hfin
  simpa [lval] using hout

/-- **Eventual uniform background-step theorem.** On the one-row good event
`PredictionGoodRow 1`, for all large `N` and uniformly in `s ∈ [0,T]`, the
background step `M7BackgroundSteps 2 K` holds for every `K` at least the
explicit threshold `m7BackgroundStepK = 18 * m7QDerivSplitConst`, conditional
on the two exact named inputs: the background `mathcalTs` successor variation
identity (differentiation under the integral) and the perturbed-path
comparison predicate. -/
theorem m7BackgroundSteps_eventually
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    (flow : IndependentVlasovFlow α T f) {n : ℕ}
    (hα : IsRieszExponent α) (hχ : SmoothCutoff χ)
    (hrow : IsSignScaleRow row) (hdα : (row.d : ℝ) ≤ 2 - α)
    (hId : ∀ᶠ N : ℕ in atTop,
      ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ (i j : Fin N) (Z : Config N),
        PredictionGoodRow 1 α T f χ row flow s N Z →
          M7BackgroundStepIdentity α T f χ row flow n s N i j Z)
    (hCmp : ∀ᶠ N : ℕ in atTop,
      ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ (i j : Fin N) (Z : Config N),
        PredictionGoodRow 1 α T f χ row flow s N Z →
          M7BackgroundStepComparison α T f χ row flow n s N i j Z) :
    ∃ K₀ : ℝ, 0 ≤ K₀ ∧ ∀ K : ℝ, K₀ ≤ K →
      ∀ᶠ N : ℕ in atTop,
        ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ (i j : Fin N) (Z : Config N),
          PredictionGoodRow 1 α T f χ row flow s N Z →
            M7BackgroundSteps 2 K α T f χ row flow n s N i j Z := by
  let K₀ : ℝ := m7BackgroundStepK α row χ hχ
  have hK₀0 : 0 ≤ K₀ := m7BackgroundStepK_nonneg hα row χ hχ
  refine ⟨K₀, hK₀0, ?_⟩
  intro K hK
  have hd : (row.d : ℝ) < 1 := by
    rcases hrow with rfl | rfl <;>
      norm_num [scalesRowSubcritical, scalesRowCoulomb]
  filter_upwards [hId, hCmp, eventually_ge_atTop (1 : ℕ)] with N hIdN hCmpN hN
  intro s hs i j Z hgood
  have hstep := hIdN s hs i j Z hgood
  have hcomp := hCmpN s hs i j Z hgood
  have h0 := m7_backgroundSteps_two_of_identity_comparison (α := α) (T := T)
    (f := f) (χ := χ) (row := row) hα hχ hrow hd hdα flow hstep hcomp hN hs
  exact m7BackgroundSteps_mono_K hrow hN hK₀0 hK h0

/-- Existential-threshold form of `m7BackgroundSteps_eventually`. -/
theorem m7BackgroundSteps_exists_threshold
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    (flow : IndependentVlasovFlow α T f) {n : ℕ}
    (hα : IsRieszExponent α) (hχ : SmoothCutoff χ)
    (hrow : IsSignScaleRow row) (hdα : (row.d : ℝ) ≤ 2 - α)
    (hId : ∀ᶠ N : ℕ in atTop,
      ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ (i j : Fin N) (Z : Config N),
        PredictionGoodRow 1 α T f χ row flow s N Z →
          M7BackgroundStepIdentity α T f χ row flow n s N i j Z)
    (hCmp : ∀ᶠ N : ℕ in atTop,
      ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ (i j : Fin N) (Z : Config N),
        PredictionGoodRow 1 α T f χ row flow s N Z →
          M7BackgroundStepComparison α T f χ row flow n s N i j Z) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ᶠ N : ℕ in atTop,
        ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ (i j : Fin N) (Z : Config N),
          PredictionGoodRow 1 α T f χ row flow s N Z →
            M7BackgroundSteps 2 K α T f χ row flow n s N i j Z := by
  obtain ⟨K₀, hK₀0, hK₀⟩ := m7BackgroundSteps_eventually (flow := flow) (n := n)
    hα hχ hrow hdα hId hCmp
  exact ⟨K₀, hK₀0, hK₀ K₀ le_rfl⟩

end RieszChaos.ProofsB.S11Migrate.M7
