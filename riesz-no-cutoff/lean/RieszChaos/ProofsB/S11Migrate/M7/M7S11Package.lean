module

public import RieszChaos.ProofsB.S11Inputs
public import RieszChaos.ProofsB.S11Main01
public import RieszChaos.ProofsB.S11.Fields.TinySupport
public import RieszChaos.ProofsB.S11.Fields.M3Base
public import RieszChaos.ProofsB.S11.Fields.M3Fields
public import RieszChaos.ProofsB.S11.Fields.SoftRegular
public import RieszChaos.ProofsB.S11.Fields.TinyDelta
public import RieszChaos.ProofsB.S11.M2.M2BareDecomp
public import RieszChaos.ProofsB.S11.M2.M2RowBackground
public import RieszChaos.ProofsB.S4.S4GoodMeas

/-!
# m7: fixed-`s` score `S11Input` package

The existing `S11Input` structure (unchanged) is packaged from the
officially proved fields and the m1/m2/m5/m6 black boxes.  The black-box
structure `M7S11BlackBoxes` records exactly the eight fields which are not
yet available unconditionally in production form (`m1_unweighted`,
`m1_weighted`, `trpred`, `row_mean`, `row_source`, `integrable_LT`,
`interval_integrable_LT`, `good_complement`).  The remaining ten fields are
filled by proved declarations:

* `measurable_D` (`m2_measurable_D`), `measurable_cutoff`
  (`m3_measurable_switchCij`), `good_meas` (`measurableSet_predictionGood`);
* `bare_decomp` (`m2_bare_decomp_proved`), `soft_regular`
  (`m2_soft_regular_proved`), `row_background` (`m2_row_background_proved`,
  from the black-box `row_mean`);
* `integrable_bare_term`, `interval_integrable_terms`,
  `interval_integrable_source_soft` (`m3_*_proved`);
* `tiny_regular` (`m2_tiny_regular_proved`), `tiny_delta`
  (`m2_tiny_delta_proved`).

The consistency projection `S11Input.toM7BlackBoxes` checks definitionally
that every black-box field has exactly the `S11Input` type.  The package is
conditional: no unconditional claim is made for the eight black boxes.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped BigOperators Topology ENNReal InnerProductSpace

namespace RieszChaos.ProofsB.S11Migrate.M7

open RieszChaos
open RieszChaos.ProofsB.S10
open RieszChaos.ProofsB.S11
open RieszChaos.ProofsB.S11.M2

/-- The eight numbered-job black boxes needed to inhabit `S11Input`; every
field has exactly the corresponding `S11Input` field type. -/
structure M7S11BlackBoxes (α T : ℝ) (f : ℝ → Phase → ℝ) (χ : ℝ → ℝ)
    (row : ScalesRow) (flow : IndependentVlasovFlow α T f) (n : ℕ) (s : ℝ)
    (C0 : ℝ) : Prop where
  m1_unweighted : ∀ η : ℝ, 0 < η → ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,
    ∀ (i j : Fin N), i ≠ j → ∀ u ∈ Set.Icc (0 : ℝ) (signH row N),
    ∀ g : Config N → ℝ, Measurable g →
      (∀ (W : Config N) (z : Phase), g (Function.update W j z) = g W) →
      (∀ Z : Config N, 0 ≤ g Z) → Integrable g (productLaw f s N) →
      Integrable (fun Z : Config N =>
        goodInd α T f χ flow s N Z *
          derivFactor row N u (predRelPos χ row flow n s N i j u Z) * g Z)
        (productLaw f s N) ∧
      (∫ Z : Config N,
          goodInd α T f χ flow s N Z *
            derivFactor row N u (predRelPos χ row flow n s N i j u Z) * g Z
          ∂(productLaw f s N)) ≤
        C * (N : ℝ) ^ η * (u + signRstar row N) *
          signRstar row N ^ (row.d : ℝ) * ∫ Z : Config N, g Z ∂(productLaw f s N)
  m1_weighted : ∀ η : ℝ, 0 < η → ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,
    ∀ (i j : Fin N), i ≠ j → ∀ u ∈ Set.Icc (0 : ℝ) (signH row N),
    ∀ (ζ : Config N → Pos), (∀ (W : Config N) (z : Phase),
        ζ (Function.update W j z) = ζ W) →
    Measurable ζ →
    ∀ g : Config N → ℝ, Measurable g →
      (∀ (W : Config N) (z : Phase), g (Function.update W j z) = g W) →
      (∀ Z : Config N, 0 ≤ g Z) → Integrable g (productLaw f s N) →
      Integrable (fun Z : Config N =>
        goodInd α T f χ flow s N Z *
          derivFactor row N u (predRelPos χ row flow n s N i j u Z) *
          ‖rieszKernel α (position (Z j) - ζ Z)‖ * g Z)
        (productLaw f s N) ∧
      (∫ Z : Config N,
          goodInd α T f χ flow s N Z *
            derivFactor row N u (predRelPos χ row flow n s N i j u Z) *
            ‖rieszKernel α (position (Z j) - ζ Z)‖ * g Z
          ∂(productLaw f s N)) ≤
        C * (N : ℝ) ^ η * signRstar row N ^ (row.d : ℝ) *
          (signA row N + u) ^ (-1 + (row.d : ℝ)) *
          ∫ Z : Config N, g Z ∂(productLaw f s N)
  trpred : ∀ᶠ N : ℕ in atTop, ∀ (i j : Fin N), i ≠ j → ∀ Z : Config N,
    PredictionGood 1 α T f χ flow s N Z →
    ∀ u ∈ Set.Icc (0 : ℝ) (signH row N),
      variationSize (testedVariation α χ row flow.Φ n s N i j i n u Z) u ≤
          2 * trpredRHS α T f χ row flow n s N i j Z C0 +
            (N : ℝ) ^ (-100 : ℝ) * ‖predictionDelta α f s N Z i‖ ∧
      variationSize (testedVariation α χ row flow.Φ n s N i j j n u Z) u ≤
          2 * trpredRHS α T f χ row flow n s N j i Z C0 +
            (N : ℝ) ^ (-100 : ℝ) * ‖predictionDelta α f s N Z j‖
  row_mean : ∀ η : ℝ, 0 < η → ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,
    ∀ (i j : Fin N), i ≠ j →
      (signH row N) ^ 2 *
          (∫ Z : Config N,
            predictionRowMean (predictionIndexSet i j)
              (fun k => predictionVerrNoJ α f χ row N flow.Φ s n i j Z C0 k)
              ∂(productLaw f s N)) ≤
        ((n : ℝ) + C0) * C * (N : ℝ) ^ η *
          ((signH row N) ^ 2 * signBPrime row N ^ (1 + (row.d : ℝ)) +
            (signH row N) ^ 4 * signB row N ^ (1 + (row.d : ℝ)) +
            (N : ℝ)⁻¹)
  row_source : ∀ η : ℝ, 0 < η → ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,
    ∀ (i j : Fin N), i ≠ j →
      Integrable (fun Z : Config N => sourceRow α χ row N i j Z)
        (productLaw f s N) ∧
      (∫ Z : Config N, sourceRow α χ row N i j Z ∂(productLaw f s N)) ≤
        C * (N : ℝ) ^ η * signB row N ^ (1 + (row.d : ℝ))
  integrable_LT : ∀ᶠ N : ℕ in atTop, ∀ (i j : Fin N), i ≠ j →
    ∀ u ∈ Set.Icc (0 : ℝ) (signH row N),
      Integrable (fun Z : Config N =>
        (1 - transEta χ row N u * switchCij χ row N i j Z) *
          |predictionLT α T f χ row flow n s N i j u Z|) (productLaw f s N)
  interval_integrable_LT : ∀ᶠ N : ℕ in atTop, ∀ (i j : Fin N), i ≠ j →
    IntervalIntegrable (fun u : ℝ =>
        ∫ Z : Config N,
          (1 - transEta χ row N u * switchCij χ row N i j Z) *
            |predictionLT α T f χ row flow n s N i j u Z| ∂(productLaw f s N))
        volume 0 (signH row N) ∧
    IntervalIntegrable (fun u : ℝ =>
        ∫ Z : Config N,
          goodInd α T f χ flow s N Z *
            ((1 - transEta χ row N u * switchCij χ row N i j Z) *
              |predictionLT α T f χ row flow n s N i j u Z|) ∂(productLaw f s N))
        volume 0 (signH row N) ∧
    IntervalIntegrable (fun u : ℝ =>
        ∫ Z : Config N,
          (1 - goodInd α T f χ flow s N Z) *
            ((1 - transEta χ row N u * switchCij χ row N i j Z) *
              |predictionLT α T f χ row flow n s N i j u Z|) ∂(productLaw f s N))
        volume 0 (signH row N)
  good_complement : StarBound
    (fun N : ℕ =>
      (1 / (N : ℝ)) *
        ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j : Fin N => i < j),
          ∫ u in (0 : ℝ)..(signH row N),
            ∫ Z : Config N,
              (1 - goodInd α T f χ flow s N Z) *
                ((1 - transEta χ row N u * switchCij χ row N i j Z) *
                  |predictionLT α T f χ row flow n s N i j u Z|)
              ∂(productLaw f s N))
    (fun N : ℕ => transcostBound row N)

/-- Projection from an actual `S11Input`: checks that every black-box field
has exactly the `S11Input` field type. -/
def S11Input.toM7BlackBoxes
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {flow : IndependentVlasovFlow α T f} {n : ℕ} {s : ℝ} {C0 : ℝ}
    (h : S11Input α T f χ row flow n s C0) :
    M7S11BlackBoxes α T f χ row flow n s C0 where
  m1_unweighted := h.m1_unweighted
  m1_weighted := h.m1_weighted
  trpred := h.trpred
  row_mean := h.row_mean
  row_source := h.row_source
  integrable_LT := h.integrable_LT
  interval_integrable_LT := h.interval_integrable_LT
  good_complement := h.good_complement

/-- The fixed-`s` score `S11Input` assembled from the proved fields and the
eight explicit black boxes. -/
theorem m7_S11Input_of_blackboxes
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {flow : IndependentVlasovFlow α T f} {n : ℕ} {s : ℝ} {C0 : ℝ}
    (hbase : BaseProfile α T f) (hframe : IsVlasovFrame α T f flow.Φ)
    (hχ : SmoothCutoff χ) (hrow : IsSignScaleRow row)
    (hα : IsRieszExponent α) (hd : (row.d : ℝ) ≤ 2 - α)
    (hs : s ∈ Set.Icc (0 : ℝ) T) (hC0 : 0 ≤ C0)
    (hbb : M7S11BlackBoxes α T f χ row flow n s C0) :
    S11Input α T f χ row flow n s C0 where
  measurable_D := m2_measurable_D hχ
  measurable_cutoff := by
    intro N i j u
    have hN : 1 ≤ N := by have := i.isLt; omega
    exact measurable_const.sub
      (measurable_const.mul (m3_measurable_switchCij hχ row hN i j))
  good_meas := fun N => measurableSet_predictionGood 1 hα hbase.toC2 hχ flow hs N
  m1_unweighted := hbb.m1_unweighted
  m1_weighted := hbb.m1_weighted
  trpred := hbb.trpred
  row_mean := hbb.row_mean
  row_background := m2_row_background_proved hbase hframe hχ hrow hα hd hs hC0
    hbb.row_mean
  row_source := hbb.row_source
  bare_decomp := m2_bare_decomp_proved hbase hframe hχ hrow hα hd hs hC0
  soft_regular := m2_soft_regular_proved hbase hframe hχ hrow hα hd hs hC0
  integrable_LT := hbb.integrable_LT
  interval_integrable_LT := hbb.interval_integrable_LT
  integrable_bare_term := m3_integrable_bare_term_proved hbase hframe hχ hrow hα hd hs hC0
  interval_integrable_terms :=
    m3_interval_integrable_terms_proved hbase hframe hχ hrow hα hd hs hC0
  interval_integrable_source_soft :=
    m3_interval_integrable_source_soft_proved hbase hframe hχ hrow hα hd hs hC0
  good_complement := hbb.good_complement
  tiny_regular := m2_tiny_regular_proved hbase hχ hrow hα hd hs
  tiny_delta := m2_tiny_delta_proved hbase hframe hχ hrow hα hd hs

/-- Score corollary: the packaged `S11Input` gives the legacy `eq:transcost`
`StarBound` for the score trial. -/
theorem m7_score_transcost_StarBound
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {flow : IndependentVlasovFlow α T f} {n : ℕ} {s : ℝ} {C0 : ℝ}
    (hf : StrongProfile α T f) (hframe : IsVlasovFrame α T f flow.Φ)
    (hχ : SmoothCutoff χ) (hrow : IsSignScaleRow row)
    (hα : IsRieszExponent α) (hd : (row.d : ℝ) ≤ 2 - α)
    (hs : s ∈ Set.Icc (0 : ℝ) T) (hC0 : 0 ≤ C0)
    (hbb : M7S11BlackBoxes α T f χ row flow n s C0) :
    StarBound (fun N => transcostLHS α T f χ row flow n s N)
      (fun N => transcostBound row N) :=
  eq_transcost_StarBound hf.toBaseProfile hframe hχ hrow hα hd hs hC0
    (m7_S11Input_of_blackboxes hf.toBaseProfile hframe hχ hrow hα hd hs hC0 hbb)

end RieszChaos.ProofsB.S11Migrate.M7
