module

public import RieszChaos.ProofsB.S11.Adapters.Main
public import RieszChaos.ProofsB.S11.Adapters.S11Fields
public import RieszChaos.ProofsB.S11.Weighted.WeightedMain
public import RieszChaos.ProofsB.S11.Weighted.WeightedCoulomb

/-!
# Closed weighted-field constructors and the `Measurable ζ` correction

This file instantiates the zero-offset bound `FiberWeightedBoundZero` proved in
`S11Zero.Main` together with the accepted positive-offset weighted estimates of
`RieszChaos.ProofsB.S11.Weighted.WeightedMain` / `WeightedCoulomb` to obtain
full weighted-field constructors.  Because `S11Input.m1_weighted` quantifies
over an arbitrary mark-`j`-independent centre `ζ : Config N → Pos`, its
integrable conclusion requires an explicit measurability hypothesis
`Measurable ζ` (insert it immediately after the `j`-independence hypothesis
on `ζ`); the corrected predicate is
`Adapters.M1Weighted.M1WeightedFieldMeasurable`.  No live/frozen statement is
modified here.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal InnerProductSpace

namespace RieszChaos.ProofsB.S11.Adapters

open RieszChaos
open RieszChaos.ProofsB
open RieszChaos.ProofsB.S7
open RieszChaos.ProofsB.S11

/-! ## Positive-offset weighted bounds from the accepted theorems -/

theorem FiberWeightedBoundPositive.of_subcritical
    {α T : ℝ} {f : ℝ → Phase → ℝ} (hα : IsRieszExponent α) (hf : StrongProfile α T f)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {row : ScalesRow} (hrow : IsSignScaleRow row)
    (hαd : α ≤ 2 - (row.d : ℝ)) (hdpos : 0 < (row.d : ℝ)) :
    FiberWeightedBoundPositive α T f χ row :=
  ⟨fiber_weighted_expect_bound_subcritical hα hf hχ hrow hαd hdpos⟩

theorem FiberWeightedBoundPositive.of_coulomb
    {α T : ℝ} {f : ℝ → Phase → ℝ} (hα : IsRieszExponent α) (hf : StrongProfile α T f)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {row : ScalesRow} (hrow : IsSignScaleRow row)
    (hαd : α ≤ 2 - (row.d : ℝ)) (hd : (row.d : ℝ) = 0) :
    FiberWeightedBoundPositive α T f χ row := by
  refine ⟨?_⟩
  intro η hη
  obtain ⟨C, hC0, hCev⟩ :=
    fiber_weighted_expect_bound_coulomb hα hf hχ hrow hαd hd η hη
  refine ⟨C, hC0, ?_⟩
  filter_upwards [hCev] with N hN flow n s i j hij hN1 hs u hu0 huh Z hS5 ζ
  have hb := hN flow hij hN1 hs hu0 huh Z hS5 ζ
  refine ⟨hb.1, ?_⟩
  simpa [hd] using hb.2

/-! ## Closed full weighted-field constructors (corrected `Measurable ζ` field) -/

theorem m1WeightedFieldMeasurable_of_riesz_subcritical
    {α T : ℝ} {f : ℝ → Phase → ℝ} (hα : IsRieszExponent α) (hf : StrongProfile α T f)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    (hαd : α ≤ 2 - (scalesRowSubcritical.d : ℝ))
    (hdpos : 0 < (scalesRowSubcritical.d : ℝ))
    {flow : IndependentVlasovFlow α T f} {n : ℕ} {s : ℝ}
    (hs : s ∈ Set.Icc (0 : ℝ) T)
    (hgood_meas : ∀ N : ℕ,
      MeasurableSet {Z : Config N | PredictionGood 1 α T f χ flow s N Z})
    (hD_meas : ∀ (N : ℕ) (i j : Fin N) (u : ℝ),
      Measurable (fun Z : Config N =>
        derivFactor scalesRowSubcritical N u
          (predRelPos χ scalesRowSubcritical flow n s N i j u Z)))
    (hS5 : ∀ (N : ℕ) (i j : Fin N), i ≠ j → 1 ≤ N →
      ∀ (u : ℝ), 0 < u → u ≤ signH scalesRowSubcritical N → ∀ Z : Config N,
        S5FiberInput α T f χ scalesRowSubcritical flow n s N i j u Z) :
    M1WeightedFieldMeasurable α T f χ scalesRowSubcritical flow n s :=
  m1WeightedFieldMeasurable_of_bounds hf hs
    (FiberWeightedBoundPositive.of_subcritical hα hf hχ (Or.inl rfl) hαd hdpos)
    (FiberWeightedBoundZero.of_subcritical hα hf hχ hαd)
    hgood_meas hD_meas hS5

theorem m1WeightedFieldMeasurable_of_riesz_coulomb
    {α T : ℝ} {f : ℝ → Phase → ℝ} (hα : IsRieszExponent α) (hf : StrongProfile α T f)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    (hαd : α ≤ 2 - (scalesRowCoulomb.d : ℝ))
    {flow : IndependentVlasovFlow α T f} {n : ℕ} {s : ℝ}
    (hs : s ∈ Set.Icc (0 : ℝ) T)
    (hgood_meas : ∀ N : ℕ,
      MeasurableSet {Z : Config N | PredictionGood 1 α T f χ flow s N Z})
    (hD_meas : ∀ (N : ℕ) (i j : Fin N) (u : ℝ),
      Measurable (fun Z : Config N =>
        derivFactor scalesRowCoulomb N u
          (predRelPos χ scalesRowCoulomb flow n s N i j u Z)))
    (hS5 : ∀ (N : ℕ) (i j : Fin N), i ≠ j → 1 ≤ N →
      ∀ (u : ℝ), 0 < u → u ≤ signH scalesRowCoulomb N → ∀ Z : Config N,
        S5FiberInput α T f χ scalesRowCoulomb flow n s N i j u Z) :
    M1WeightedFieldMeasurable α T f χ scalesRowCoulomb flow n s :=
  m1WeightedFieldMeasurable_of_bounds hf hs
    (FiberWeightedBoundPositive.of_coulomb hα hf hχ (Or.inr rfl) hαd
      (by norm_num [scalesRowCoulomb]))
    (FiberWeightedBoundZero.of_coulomb hα hf hχ hαd)
    hgood_meas hD_meas hS5

/-- Closed constructor for the measurable-`ζ` bundle of both `m1` fields on
the subcritical row. -/
theorem S11M1FieldsMeasurable.of_riesz_subcritical
    {α T : ℝ} {f : ℝ → Phase → ℝ} (hα : IsRieszExponent α) (hf : StrongProfile α T f)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    (hαd : α ≤ 2 - (scalesRowSubcritical.d : ℝ))
    (hdpos : 0 < (scalesRowSubcritical.d : ℝ))
    {flow : IndependentVlasovFlow α T f} {n : ℕ} {s : ℝ}
    (hs : s ∈ Set.Icc (0 : ℝ) T)
    (hgood_meas : ∀ N : ℕ,
      MeasurableSet {Z : Config N | PredictionGood 1 α T f χ flow s N Z})
    (hD_meas : ∀ (N : ℕ) (i j : Fin N) (u : ℝ),
      Measurable (fun Z : Config N =>
        derivFactor scalesRowSubcritical N u
          (predRelPos χ scalesRowSubcritical flow n s N i j u Z)))
    (hS5 : ∀ (N : ℕ) (i j : Fin N), i ≠ j → 1 ≤ N →
      ∀ (u : ℝ), 0 < u → u ≤ signH scalesRowSubcritical N → ∀ Z : Config N,
        S5FiberInput α T f χ scalesRowSubcritical flow n s N i j u Z) :
    S11M1FieldsMeasurable α T f χ scalesRowSubcritical flow n s :=
  S11M1FieldsMeasurable.of_bounds hα hf hχ (Or.inl rfl) hs
    (FiberWeightedBoundPositive.of_subcritical hα hf hχ (Or.inl rfl) hαd hdpos)
    (FiberWeightedBoundZero.of_subcritical hα hf hχ hαd)
    hgood_meas hD_meas hS5

/-- Closed constructor for the measurable-`ζ` bundle of both `m1` fields on
the Coulomb row. -/
theorem S11M1FieldsMeasurable.of_riesz_coulomb
    {α T : ℝ} {f : ℝ → Phase → ℝ} (hα : IsRieszExponent α) (hf : StrongProfile α T f)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    (hαd : α ≤ 2 - (scalesRowCoulomb.d : ℝ))
    {flow : IndependentVlasovFlow α T f} {n : ℕ} {s : ℝ}
    (hs : s ∈ Set.Icc (0 : ℝ) T)
    (hgood_meas : ∀ N : ℕ,
      MeasurableSet {Z : Config N | PredictionGood 1 α T f χ flow s N Z})
    (hD_meas : ∀ (N : ℕ) (i j : Fin N) (u : ℝ),
      Measurable (fun Z : Config N =>
        derivFactor scalesRowCoulomb N u
          (predRelPos χ scalesRowCoulomb flow n s N i j u Z)))
    (hS5 : ∀ (N : ℕ) (i j : Fin N), i ≠ j → 1 ≤ N →
      ∀ (u : ℝ), 0 < u → u ≤ signH scalesRowCoulomb N → ∀ Z : Config N,
        S5FiberInput α T f χ scalesRowCoulomb flow n s N i j u Z) :
    S11M1FieldsMeasurable α T f χ scalesRowCoulomb flow n s :=
  S11M1FieldsMeasurable.of_bounds hα hf hχ (Or.inr rfl) hs
    (FiberWeightedBoundPositive.of_coulomb hα hf hχ (Or.inr rfl) hαd
      (by norm_num [scalesRowCoulomb]))
    (FiberWeightedBoundZero.of_coulomb hα hf hχ hαd)
    hgood_meas hD_meas hS5

/-! ## Exact live `S11Input` interface

The live auxiliary field quantifies over all fibre-independent `ζ`; its
integrability conclusion is derivable only after adding `Measurable ζ`.  With
that hypothesis (or the stronger `hζ_all` below) the proved fields replace
`m1_weighted` without changing any frozen statement.
-/

lemma M1WeightedFieldMeasurable.toM1WeightedField'
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {flow : IndependentVlasovFlow α T f} {n : ℕ} {s : ℝ}
    (h : M1WeightedFieldMeasurable α T f χ row flow n s)
    (hζ_all : ∀ {N : ℕ} {j : Fin N} (ζ : Config N → Pos),
      (∀ (W : Config N) (z : Phase), ζ (Function.update W j z) = ζ W) →
      Measurable ζ) :
    M1WeightedField α T f χ row flow n s :=
  h.toM1WeightedField hζ_all

/-- Replace the two `m1` fields of a live `S11Input` on the subcritical row,
using the closed zero-offset constructor and the accepted positive-offset
theorem.  Because the live field quantifies over arbitrary fibre-independent
`ζ`, passing to it still requires the explicit hypothesis `hζ_all`; the
corrected field `M1WeightedFieldMeasurable` above does not. -/
theorem S11Input.withProvedM1_of_riesz_subcritical
    {α T : ℝ} {f : ℝ → Phase → ℝ} (hα : IsRieszExponent α) (hf : StrongProfile α T f)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    (hαd : α ≤ 2 - (scalesRowSubcritical.d : ℝ))
    (hdpos : 0 < (scalesRowSubcritical.d : ℝ))
    {flow : IndependentVlasovFlow α T f} {n : ℕ} {s : ℝ} {C0 : ℝ}
    (hIn : S11Input α T f χ scalesRowSubcritical flow n s C0)
    (hs : s ∈ Set.Icc (0 : ℝ) T)
    (hS5 : ∀ (N : ℕ) (i j : Fin N), i ≠ j → 1 ≤ N →
      ∀ (u : ℝ), 0 < u → u ≤ signH scalesRowSubcritical N → ∀ Z : Config N,
        S5FiberInput α T f χ scalesRowSubcritical flow n s N i j u Z)
    (hζ_all : ∀ {N : ℕ} {j : Fin N} (ζ : Config N → Pos),
      (∀ (W : Config N) (z : Phase), ζ (Function.update W j z) = ζ W) →
      Measurable ζ) :
    S11Input α T f χ scalesRowSubcritical flow n s C0 :=
  S11Input.withProvedM1OfBounds hα hf hχ (Or.inl rfl) hIn hs
    (FiberWeightedBoundPositive.of_subcritical hα hf hχ (Or.inl rfl) hαd hdpos)
    (FiberWeightedBoundZero.of_subcritical hα hf hχ hαd) hS5 hζ_all

/-- Coulomb-row version of `S11Input.withProvedM1_of_riesz_subcritical`. -/
theorem S11Input.withProvedM1_of_riesz_coulomb
    {α T : ℝ} {f : ℝ → Phase → ℝ} (hα : IsRieszExponent α) (hf : StrongProfile α T f)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    (hαd : α ≤ 2 - (scalesRowCoulomb.d : ℝ))
    {flow : IndependentVlasovFlow α T f} {n : ℕ} {s : ℝ} {C0 : ℝ}
    (hIn : S11Input α T f χ scalesRowCoulomb flow n s C0)
    (hs : s ∈ Set.Icc (0 : ℝ) T)
    (hS5 : ∀ (N : ℕ) (i j : Fin N), i ≠ j → 1 ≤ N →
      ∀ (u : ℝ), 0 < u → u ≤ signH scalesRowCoulomb N → ∀ Z : Config N,
        S5FiberInput α T f χ scalesRowCoulomb flow n s N i j u Z)
    (hζ_all : ∀ {N : ℕ} {j : Fin N} (ζ : Config N → Pos),
      (∀ (W : Config N) (z : Phase), ζ (Function.update W j z) = ζ W) →
      Measurable ζ) :
    S11Input α T f χ scalesRowCoulomb flow n s C0 :=
  S11Input.withProvedM1OfBounds hα hf hχ (Or.inr rfl) hIn hs
    (FiberWeightedBoundPositive.of_coulomb hα hf hχ (Or.inr rfl) hαd
      (by norm_num [scalesRowCoulomb]))
    (FiberWeightedBoundZero.of_coulomb hα hf hχ hαd) hS5 hζ_all

end RieszChaos.ProofsB.S11.Adapters
