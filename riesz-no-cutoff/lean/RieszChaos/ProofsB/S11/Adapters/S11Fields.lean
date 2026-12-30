module

public import RieszChaos.ProofsB.S11.Adapters.M1Unweighted
public import RieszChaos.ProofsB.S11.Adapters.M1Weighted

/-!
# The two `S11Input` fields produced by the adapters

`S11M1Fields` bundles the two fields `m1_unweighted` and `m1_weighted` in
their exact live form.  `S11M1FieldsMeasurable` is the same with the
additional `Measurable ζ` hypothesis in the weighted field (the live field
does not state it; see `Adapters.M1Weighted`).

The constructor `S11M1Fields.of_bounds` takes the proved unweighted fibre
estimate `fiber_expect_bound`, the named weighted fibre bounds (DIRECTION 1
for `u > 0` and a separate explicit bound at `u = 0`), the S5 fibre input,
the two measurability fields of `S11Input`, and the explicit hypothesis that
every fibre-independent centre `ζ` is measurable.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal InnerProductSpace

namespace RieszChaos.ProofsB.S11.Adapters

open RieszChaos
open RieszChaos.ProofsB.S7
open RieszChaos.ProofsB.S11

structure S11M1Fields (α T : ℝ) (f : ℝ → Phase → ℝ) (χ : ℝ → ℝ)
    (row : ScalesRow) (flow : IndependentVlasovFlow α T f) (n : ℕ) (s : ℝ) : Prop where
  unweighted : M1UnweightedField α T f χ row flow n s
  weighted : M1WeightedField α T f χ row flow n s

structure S11M1FieldsMeasurable (α T : ℝ) (f : ℝ → Phase → ℝ) (χ : ℝ → ℝ)
    (row : ScalesRow) (flow : IndependentVlasovFlow α T f) (n : ℕ) (s : ℝ) : Prop where
  unweighted : M1UnweightedField α T f χ row flow n s
  weighted : M1WeightedFieldMeasurable α T f χ row flow n s

/-- Any exact weighted field trivially gives its measurable-`ζ` version. -/
lemma M1WeightedField.toMeasurable
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {flow : IndependentVlasovFlow α T f} {n : ℕ} {s : ℝ}
    (h : M1WeightedField α T f χ row flow n s) :
    M1WeightedFieldMeasurable α T f χ row flow n s := by
  refine ⟨?_⟩
  intro η hη
  obtain ⟨C, hC0, hCev⟩ := h.m1_weighted η hη
  refine ⟨C, hC0, ?_⟩
  filter_upwards [hCev] with N hN i j hij u hu ζ hζ_ind _hζ_meas g hg_meas hg_ind hg_nn hg_int
  exact hN i j hij u hu ζ hζ_ind _hζ_meas g hg_meas hg_ind hg_nn hg_int

/-- Projection of the live `S11Input` to its two `m1` fields.  Compiling
this definition checks that the field types of `M1UnweightedField` and
`M1WeightedField` agree definitionally with `S11Input.m1_unweighted` and
`S11Input.m1_weighted`. -/
def S11Input.toS11M1Fields
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {flow : IndependentVlasovFlow α T f} {n : ℕ} {s : ℝ} {C0 : ℝ}
    (hIn : S11Input α T f χ row flow n s C0) :
    S11M1Fields α T f χ row flow n s :=
  ⟨⟨hIn.m1_unweighted⟩, ⟨hIn.m1_weighted⟩⟩

def S11Input.toS11M1FieldsMeasurable
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {flow : IndependentVlasovFlow α T f} {n : ℕ} {s : ℝ} {C0 : ℝ}
    (hIn : S11Input α T f χ row flow n s C0) :
    S11M1FieldsMeasurable α T f χ row flow n s :=
  ⟨⟨hIn.m1_unweighted⟩, (⟨hIn.m1_weighted⟩ : M1WeightedField α T f χ row flow n s).toMeasurable⟩

/-- Convert the measurable-`ζ` bundle to the exact live fields, under the
explicit hypothesis that every fibre-independent `ζ` is measurable. -/
lemma S11M1FieldsMeasurable.toS11M1Fields
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {flow : IndependentVlasovFlow α T f} {n : ℕ} {s : ℝ}
    (h : S11M1FieldsMeasurable α T f χ row flow n s)
    (hζ_all : ∀ {N : ℕ} {j : Fin N} (ζ : Config N → Pos),
      (∀ (W : Config N) (z : Phase), ζ (Function.update W j z) = ζ W) →
      Measurable ζ) :
    S11M1Fields α T f χ row flow n s :=
  ⟨h.unweighted, h.weighted.toM1WeightedField hζ_all⟩

/-- Replace the two `m1` fields of a live `S11Input` by the proved ones. -/
def S11Input.withProvedM1
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {flow : IndependentVlasovFlow α T f} {n : ℕ} {s : ℝ} {C0 : ℝ}
    (hIn : S11Input α T f χ row flow n s C0)
    (hm1 : S11M1Fields α T f χ row flow n s) :
    S11Input α T f χ row flow n s C0 :=
  { hIn with
      m1_unweighted := hm1.unweighted.m1_unweighted
      m1_weighted := hm1.weighted.m1_weighted }

/-- Constructor of the measurable-`ζ` `m1` bundle from `fiber_expect_bound`
and the named weighted fibre bounds. -/
theorem S11M1FieldsMeasurable.of_bounds
    {α T : ℝ} {f : ℝ → Phase → ℝ} (hα : IsRieszExponent α) (hf : StrongProfile α T f)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {row : ScalesRow} (hrow : IsSignScaleRow row)
    {flow : IndependentVlasovFlow α T f} {n : ℕ} {s : ℝ}
    (hs : s ∈ Set.Icc (0 : ℝ) T)
    (hpos : FiberWeightedBoundPositive α T f χ row)
    (hzero : FiberWeightedBoundZero α T f χ row)
    (hgood_meas : ∀ N : ℕ,
      MeasurableSet {Z : Config N | PredictionGood 1 α T f χ flow s N Z})
    (hD_meas : ∀ (N : ℕ) (i j : Fin N) (u : ℝ),
      Measurable (fun Z : Config N =>
        derivFactor row N u (predRelPos χ row flow n s N i j u Z)))
    (hS5 : ∀ (N : ℕ) (i j : Fin N), i ≠ j → 1 ≤ N →
      ∀ (u : ℝ), 0 < u → u ≤ signH row N → ∀ Z : Config N,
        S5FiberInput α T f χ row flow n s N i j u Z) :
    S11M1FieldsMeasurable α T f χ row flow n s :=
  ⟨m1UnweightedField_of_fiber_expect_bound hα hf hχ hrow hs hgood_meas hD_meas hS5,
    m1WeightedFieldMeasurable_of_bounds hf hs hpos hzero hgood_meas hD_meas hS5⟩

/-- Constructor of the exact live `m1` fields from the same inputs, with the
explicit measurability hypothesis on all fibre-independent centres `ζ`. -/
theorem S11M1Fields.of_bounds
    {α T : ℝ} {f : ℝ → Phase → ℝ} (hα : IsRieszExponent α) (hf : StrongProfile α T f)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {row : ScalesRow} (hrow : IsSignScaleRow row)
    {flow : IndependentVlasovFlow α T f} {n : ℕ} {s : ℝ}
    (hs : s ∈ Set.Icc (0 : ℝ) T)
    (hpos : FiberWeightedBoundPositive α T f χ row)
    (hzero : FiberWeightedBoundZero α T f χ row)
    (hgood_meas : ∀ N : ℕ,
      MeasurableSet {Z : Config N | PredictionGood 1 α T f χ flow s N Z})
    (hD_meas : ∀ (N : ℕ) (i j : Fin N) (u : ℝ),
      Measurable (fun Z : Config N =>
        derivFactor row N u (predRelPos χ row flow n s N i j u Z)))
    (hS5 : ∀ (N : ℕ) (i j : Fin N), i ≠ j → 1 ≤ N →
      ∀ (u : ℝ), 0 < u → u ≤ signH row N → ∀ Z : Config N,
        S5FiberInput α T f χ row flow n s N i j u Z)
    (hζ_all : ∀ {N : ℕ} {j : Fin N} (ζ : Config N → Pos),
      (∀ (W : Config N) (z : Phase), ζ (Function.update W j z) = ζ W) →
      Measurable ζ) :
    S11M1Fields α T f χ row flow n s :=
  (S11M1FieldsMeasurable.of_bounds hα hf hχ hrow hs hpos hzero
    hgood_meas hD_meas hS5).toS11M1Fields hζ_all

/-- Constructor of the measurable-`ζ` bundle using the measurability fields
`good_meas` and `measurable_D` already present in a live `S11Input`. -/
def S11Input.toS11M1FieldsMeasurableOfBounds
    {α T : ℝ} {f : ℝ → Phase → ℝ} (hα : IsRieszExponent α) (hf : StrongProfile α T f)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {row : ScalesRow} (hrow : IsSignScaleRow row)
    {flow : IndependentVlasovFlow α T f} {n : ℕ} {s : ℝ} {C0 : ℝ}
    (hIn : S11Input α T f χ row flow n s C0) (hs : s ∈ Set.Icc (0 : ℝ) T)
    (hpos : FiberWeightedBoundPositive α T f χ row)
    (hzero : FiberWeightedBoundZero α T f χ row)
    (hS5 : ∀ (N : ℕ) (i j : Fin N), i ≠ j → 1 ≤ N →
      ∀ (u : ℝ), 0 < u → u ≤ signH row N → ∀ Z : Config N,
        S5FiberInput α T f χ row flow n s N i j u Z) :
    S11M1FieldsMeasurable α T f χ row flow n s :=
  S11M1FieldsMeasurable.of_bounds hα hf hχ hrow hs hpos hzero
    hIn.good_meas hIn.measurable_D hS5

/-- Replace the two `m1` fields of a live `S11Input` by proved ones, using
the measurability fields `good_meas` and `measurable_D` of the same input. -/
def S11Input.withProvedM1OfBounds
    {α T : ℝ} {f : ℝ → Phase → ℝ} (hα : IsRieszExponent α) (hf : StrongProfile α T f)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {row : ScalesRow} (hrow : IsSignScaleRow row)
    {flow : IndependentVlasovFlow α T f} {n : ℕ} {s : ℝ} {C0 : ℝ}
    (hIn : S11Input α T f χ row flow n s C0) (hs : s ∈ Set.Icc (0 : ℝ) T)
    (hpos : FiberWeightedBoundPositive α T f χ row)
    (hzero : FiberWeightedBoundZero α T f χ row)
    (hS5 : ∀ (N : ℕ) (i j : Fin N), i ≠ j → 1 ≤ N →
      ∀ (u : ℝ), 0 < u → u ≤ signH row N → ∀ Z : Config N,
        S5FiberInput α T f χ row flow n s N i j u Z)
    (hζ_all : ∀ {N : ℕ} {j : Fin N} (ζ : Config N → Pos),
      (∀ (W : Config N) (z : Phase), ζ (Function.update W j z) = ζ W) →
      Measurable ζ) :
    S11Input α T f χ row flow n s C0 :=
  withProvedM1 hIn
    ((toS11M1FieldsMeasurableOfBounds hα hf hχ hrow hIn hs hpos hzero hS5).toS11M1Fields hζ_all)

end RieszChaos.ProofsB.S11.Adapters
