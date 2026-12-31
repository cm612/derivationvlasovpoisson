module

public import RieszChaos.ProofsB.S11Migrate.M7.Identity.BgIdentity
public import RieszChaos.ProofsB.S11Migrate.M7.M7BackgroundFinal
public import RieszChaos.ProofsB.S11Migrate.M7.M7BackgroundComparison

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory Set Filter Topology
open scoped BigOperators Topology ENNReal InnerProductSpace ContDiff

namespace RieszChaos.ProofsB.S11Migrate.M7

open RieszChaos
open RieszChaos.ProofsB.S10
open RieszChaos.ProofsB.S10Corrected

/-- Unconditional eventual background-step theorem at the explicit fixed
threshold `m7BackgroundStepK`, from the clamped identity and the proved
comparison theorem. -/
theorem m7BackgroundSteps_eventually_fixedK_clamped
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    (flow : IndependentVlasovFlow α T f) {n : ℕ}
    (hα : IsRieszExponent α) (hf : SgcPath α T f) (hχ : SmoothCutoff χ)
    (hrow : IsSignScaleRow row) (hdα : (row.d : ℝ) ≤ 2 - α)
    (hclamped : CoulombCutoff.IsTimeDepFlow
      (CoulombCutoff.vlasovField (flowClampedRieszField α T f)) flow.Φ) :
    ∀ᶠ N : ℕ in atTop,
      ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ (i j : Fin N) (Z : Config N),
        PredictionGoodRow 1 α T f χ row flow s N Z →
          M7BackgroundSteps 2 (m7BackgroundStepK α row χ hχ)
            α T f χ row flow n s N i j Z := by
  have hd : (row.d : ℝ) < 1 := by
    rcases hrow with rfl | rfl <;> norm_num [scalesRowSubcritical, scalesRowCoulomb]
  filter_upwards [m7BackgroundStepIdentity_eventually_all (flow := flow) (n := n)
      hα hf hχ hrow hclamped,
    m7BackgroundStepComparison_eventually (n := n) flow hα hf hχ hrow hdα,
    eventually_ge_atTop (1 : ℕ)] with N hId hCmp hN
  intro s hs i j Z hgood
  exact m7_backgroundSteps_two_of_identity_comparison
    (α := α) (T := T) (f := f) (χ := χ) (row := row)
    hα hχ hrow hd hdα flow (hId s hs i j Z hgood) (hCmp s hs i j Z hgood) hN hs

/-- Uniform-in-`n`, uniform-in-flow clamped background steps with the fixed
threshold `m7BackgroundStepK`, in the `i ≠ j` downstream shape. -/
theorem m7BackgroundSteps_uniform_clamped_fixedK
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    (hα : IsRieszExponent α) (hf : SgcPath α T f) (hχ : SmoothCutoff χ)
    (hrow : IsSignScaleRow row) (hdα : (row.d : ℝ) ≤ 2 - α) :
    ∀ n : ℕ, 2 ≤ n → ∀ flow : IndependentVlasovFlow α T f,
      CoulombCutoff.IsTimeDepFlow
        (CoulombCutoff.vlasovField (flowClampedRieszField α T f)) flow.Φ →
      ∀ᶠ N : ℕ in atTop,
        ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ (i j : Fin N), i ≠ j → ∀ Z : Config N,
          PredictionGoodRow 1 α T f χ row flow s N Z →
            M7BackgroundSteps 2 (m7BackgroundStepK α row χ hχ)
              α T f χ row flow n s N i j Z := by
  intro n hn flow hclamped
  have hd : (row.d : ℝ) < 1 := by
    rcases hrow with rfl | rfl <;> norm_num [scalesRowSubcritical, scalesRowCoulomb]
  filter_upwards [
    m7BackgroundStepIdentity_uniform_clamped (f := f) (χ := χ) (row := row)
      hα hf hχ hrow n hn flow hclamped,
    m7BackgroundStepComparison_eventually (n := n) flow hα hf hχ hrow hdα,
    eventually_ge_atTop (1 : ℕ)] with N hId hCmp hN
  intro s hs i j hij Z hgood
  exact m7_backgroundSteps_two_of_identity_comparison
    (α := α) (T := T) (f := f) (χ := χ) (row := row)
    hα hχ hrow hd hdα flow (hId s hs i j hij Z hgood) (hCmp s hs i j Z hgood) hN hs


/-- Exact compatibility check with the production `m7BackgroundSteps_eventually`
(hypothesis shape `hId` supplied by `m7BackgroundStepIdentity_eventually_all`). -/
theorem m7BackgroundSteps_eventually_clamped
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    (flow : IndependentVlasovFlow α T f) {n : ℕ}
    (hα : IsRieszExponent α) (hf : SgcPath α T f) (hχ : SmoothCutoff χ)
    (hrow : IsSignScaleRow row) (hdα : (row.d : ℝ) ≤ 2 - α)
    (hclamped : CoulombCutoff.IsTimeDepFlow
      (CoulombCutoff.vlasovField (flowClampedRieszField α T f)) flow.Φ) :
    ∃ K₀ : ℝ, 0 ≤ K₀ ∧ ∀ K : ℝ, K₀ ≤ K →
      ∀ᶠ N : ℕ in atTop,
        ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ (i j : Fin N) (Z : Config N),
          PredictionGoodRow 1 α T f χ row flow s N Z →
            M7BackgroundSteps 2 K α T f χ row flow n s N i j Z :=
  m7BackgroundSteps_eventually (flow := flow) (n := n) hα hχ hrow hdα
    (m7BackgroundStepIdentity_eventually_all (flow := flow) (n := n)
      hα hf hχ hrow hclamped)
    (m7BackgroundStepComparison_eventually (n := n) flow hα hf hχ hrow hdα)

end RieszChaos.ProofsB.S11Migrate.M7
