module

public import RieszChaos.ProofsB.S11Migrate.M7.StepIdentity.Idn2F
public import RieszChaos.ProofsB.S11Migrate.M7.StepIdentity.Idn1D

/-! # The two step identities for the clamped flow, eventually in `N` -/

@[expose] public section

open MeasureTheory Set Filter Topology

namespace RieszChaos.ProofsB.S11Migrate.M7

open RieszChaos RieszChaos.ProofsB

theorem idn_tested_step_identity {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    (hα : IsRieszExponent α) (hf : SgcPath α T f) (hχ : SmoothCutoff χ)
    (hrow : IsSignScaleRow row) (hd : (row.d : ℝ) ≤ 2 - α) :
    ∀ n : ℕ, 2 ≤ n → ∀ flow : IndependentVlasovFlow α T f,
      CoulombCutoff.IsTimeDepFlow
        (CoulombCutoff.vlasovField (flowClampedRieszField α T f)) flow.Φ →
      ∀ᶠ N : ℕ in atTop,
        ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ (i j : Fin N), i ≠ j → ∀ Z : Config N,
          PredictionGoodRow 1 α T f χ row flow s N Z →
            M7TestedStepIdentity α T f χ row flow n s N i j Z := by
  intro n _ flow hcl
  filter_upwards [eventually_ge_atTop 1] with N hN s hs i j hij Z _
  exact idnb_tested_identity hα hf flow hcl hχ hrow hd hN (idna_independent_contDiff hα hf flow hcl) n hs i j hij Z

theorem idn_background_step_identity {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    (hα : IsRieszExponent α) (hf : SgcPath α T f) (hχ : SmoothCutoff χ)
    (hrow : IsSignScaleRow row) (hd : (row.d : ℝ) ≤ 2 - α) :
    ∀ n : ℕ, 2 ≤ n → ∀ flow : IndependentVlasovFlow α T f,
      CoulombCutoff.IsTimeDepFlow
        (CoulombCutoff.vlasovField (flowClampedRieszField α T f)) flow.Φ →
      ∀ᶠ N : ℕ in atTop,
        ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ (i j : Fin N), i ≠ j → ∀ Z : Config N,
          PredictionGoodRow 1 α T f χ row flow s N Z →
            M7BackgroundStepIdentity α T f χ row flow n s N i j Z := by
  intro n _ flow hcl
  filter_upwards [eventually_ge_atTop 1] with N hN s hs i j hij Z _
  exact idnb_background_identity hα hf flow hcl hχ hrow hd hN (idna_independent_contDiff hα hf flow hcl) n hs i j hij Z

end RieszChaos.ProofsB.S11Migrate.M7

