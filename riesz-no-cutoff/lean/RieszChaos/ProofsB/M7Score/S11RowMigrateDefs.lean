module

public import RieszChaos.ProofsB.S11.OneRow.OneRowGood
public import RieszChaos.ProofsB.S11.Fields.M3LTUniform
public import RieszChaos.ProofsB.S11.Fields.TinySupport

/-!
# m1 one-row migration: definitions and elementary row facts

This module starts the one-row migration of the `S11Input` assembly.
It introduces the one-row analogues `goodTermRow`, `goodTinyTermRow` of
`S11Defs.goodTerm` and `S11Inputs.goodTinyTerm` (with `goodIndRow` in place
of the legacy two-row indicator `goodInd`), and records the elementary
measurability facts in the uniform field shape used by `S11InputRow`.

All full names are new (namespace `RieszChaos.ProofsB.S11RowMigrate`); no
production declaration is redefined.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped BigOperators Topology ENNReal InnerProductSpace

namespace RieszChaos.ProofsB.S11RowMigrate

open RieszChaos
open RieszChaos.ProofsB.S10
open RieszChaos.ProofsB.S11

/-- One-row analogue of `S11Defs.goodTerm`. -/
noncomputable def goodTermRow (α T : ℝ) (f : ℝ → Phase → ℝ) (χ : ℝ → ℝ)
    (row : ScalesRow) (flow : IndependentVlasovFlow α T f) (n : ℕ) (s : ℝ)
    (N : ℕ) (i j : Fin N) (u : ℝ) (A : Config N → ℝ) (Z : Config N) : ℝ :=
  goodIndRow α T f χ row flow s N Z *
    ((1 - transEta χ row N u * switchCij χ row N i j Z) *
      (derivFactor row N u (predRelPos χ row flow n s N i j u Z) * A Z))

/-- One-row analogue of `S11Inputs.goodTinyTerm`. -/
noncomputable def goodTinyTermRow (α T : ℝ) (f : ℝ → Phase → ℝ) (χ : ℝ → ℝ)
    (row : ScalesRow) (flow : IndependentVlasovFlow α T f) (n : ℕ) (s : ℝ)
    (N : ℕ) (i j : Fin N) (u : ℝ) (Z : Config N) : ℝ :=
  goodIndRow α T f χ row flow s N Z *
    (derivFactor row N u (predRelPos χ row flow n s N i j u Z) *
      ((N : ℝ) ^ (-100 : ℝ) *
        (‖predictionDelta α f s N Z i‖ + ‖predictionDelta α f s N Z j‖)))

lemma goodTermRow_eq (α T : ℝ) (f : ℝ → Phase → ℝ) (χ : ℝ → ℝ)
    (row : ScalesRow) (flow : IndependentVlasovFlow α T f) (n : ℕ) (s : ℝ)
    (N : ℕ) (i j : Fin N) (u : ℝ) (A : Config N → ℝ) (Z : Config N) :
    goodTermRow α T f χ row flow n s N i j u A Z =
      goodIndRow α T f χ row flow s N Z *
        ((1 - transEta χ row N u * switchCij χ row N i j Z) *
          (derivFactor row N u (predRelPos χ row flow n s N i j u Z) * A Z)) := rfl

lemma goodTinyTermRow_eq (α T : ℝ) (f : ℝ → Phase → ℝ) (χ : ℝ → ℝ)
    (row : ScalesRow) (flow : IndependentVlasovFlow α T f) (n : ℕ) (s : ℝ)
    (N : ℕ) (i j : Fin N) (u : ℝ) (Z : Config N) :
    goodTinyTermRow α T f χ row flow n s N i j u Z =
      goodIndRow α T f χ row flow s N Z *
        (derivFactor row N u (predRelPos χ row flow n s N i j u Z) *
          ((N : ℝ) ^ (-100 : ℝ) *
            (‖predictionDelta α f s N Z i‖ + ‖predictionDelta α f s N Z j‖))) := rfl

/-- Uniform measurability of the one-row good event, including `N = 0`. -/
lemma good_meas_row_proved
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    (hbase : BaseProfile α T f) (hχ : SmoothCutoff χ)
    (hα : IsRieszExponent α) (hrow : IsSignScaleRow row)
    {flow : IndependentVlasovFlow α T f} :
    ∀ (N : ℕ), ∀ s ∈ Set.Icc (0 : ℝ) T,
      MeasurableSet {Z : Config N | PredictionGoodRow 1 α T f χ row flow s N Z} := by
  intro N s hs
  exact oneRow_good_measurableSet 1 hα hbase.toC2 hχ row hrow flow hs N

/-- Uniform measurability of `derivFactor ∘ predRelPos` in the time variable. -/
lemma measurable_D_row_proved
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {flow : IndependentVlasovFlow α T f} {n : ℕ}
    (hχ : SmoothCutoff χ) :
    ∀ (s : ℝ) (N : ℕ) (i j : Fin N) (u : ℝ),
      Measurable (fun Z : Config N =>
        derivFactor row N u (predRelPos χ row flow n s N i j u Z)) := by
  intro s N i j u
  exact m2_measurable_D (α := α) (T := T) (f := f) (χ := χ) (row := row)
    (flow := flow) (n := n) (s := s) hχ N i j u

/-- Measurability of the cutoff multiplier `1 - η C^{ij}` in `Z`. -/
lemma measurable_cutoff_row_proved
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) (row : ScalesRow) :
    ∀ (N : ℕ) (i j : Fin N) (u : ℝ),
      Measurable (fun Z : Config N =>
        1 - transEta χ row N u * switchCij χ row N i j Z) := by
  intro N i j u
  have hN : 1 ≤ N := by have := i.isLt; omega
  exact measurable_const.sub
    (measurable_const.mul (m3_measurable_switchCij hχ row hN i j))

end RieszChaos.ProofsB.S11RowMigrate
