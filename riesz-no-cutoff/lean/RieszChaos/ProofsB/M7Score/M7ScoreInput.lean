module

public import RieszChaos.ProofsB.M7Score.S11RowMigrateDefs
public import RieszChaos.ProofsB.Cut.CutMicroRows
public import RieszChaos.ProofsB.S10.Corrected.Defs
public import RieszChaos.ProofsB.S11.OneRow.OneRowGood
public import RieszChaos.ProofsB.S11Inputs

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped BigOperators Topology ENNReal InnerProductSpace

namespace RieszChaos.ProofsB.S11

open RieszChaos
open RieszChaos.ProofsB.S10
open RieszChaos.ProofsB.S11RowMigrate

/-- One-row corrected score input package consumed by the
`M7ScoreInput` pair assembly. -/
structure M7ScoreInput (α T : ℝ) (f : ℝ → Phase → ℝ) (χ : ℝ → ℝ) (row : ScalesRow)
    (flow : IndependentVlasovFlow α T f) (n : ℕ) (C0 : ℝ) : Prop where
  /-- field -/
  measurable_D : ∀ (N : ℕ) (s : ℝ) (i j : Fin N) (u : ℝ),
    Measurable (fun Z : Config N =>
      derivFactor row N u (predRelPos χ row flow n s N i j u Z))
  /-- field -/
  measurable_cutoff : ∀ (N : ℕ) (i j : Fin N) (u : ℝ),
    Measurable (fun Z : Config N =>
      1 - transEta χ row N u * switchCij χ row N i j Z)
  /-- field -/
  good_meas : ∀ N : ℕ, ∀ s ∈ Set.Icc (0 : ℝ) T,
    MeasurableSet {Z : Config N | PredictionGoodRow 1 α T f χ row flow s N Z}
  /-- field -/
  m1_unweighted : ∀ η : ℝ, 0 < η → ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop, ∀ s ∈ Set.Icc (0 : ℝ) T,
    ∀ (i j : Fin N), i ≠ j → ∀ u ∈ Set.Icc (0 : ℝ) (signH row N),
    ∀ g : Config N → ℝ, Measurable g →
      (∀ (W : Config N) (z : Phase), g (Function.update W j z) = g W) →
      (∀ Z : Config N, 0 ≤ g Z) → Integrable g (productLaw f s N) →
      Integrable (fun Z : Config N =>
        goodIndRow α T f χ row flow s N Z *
          derivFactor row N u (predRelPos χ row flow n s N i j u Z) * g Z)
        (productLaw f s N) ∧
      (∫ Z : Config N,
          goodIndRow α T f χ row flow s N Z *
            derivFactor row N u (predRelPos χ row flow n s N i j u Z) * g Z
          ∂(productLaw f s N)) ≤
        C * (N : ℝ) ^ η * (u + signRstar row N) *
          signRstar row N ^ (row.d : ℝ) * ∫ Z : Config N, g Z ∂(productLaw f s N)
  /-- field -/
  m1_weighted : ∀ η : ℝ, 0 < η → ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop, ∀ s ∈ Set.Icc (0 : ℝ) T,
    ∀ (i j : Fin N), i ≠ j → ∀ u ∈ Set.Icc (0 : ℝ) (signH row N),
    ∀ (ζ : Config N → Pos), (∀ (W : Config N) (z : Phase),
        ζ (Function.update W j z) = ζ W) →
    Measurable ζ →
    ∀ g : Config N → ℝ, Measurable g →
      (∀ (W : Config N) (z : Phase), g (Function.update W j z) = g W) →
      (∀ Z : Config N, 0 ≤ g Z) → Integrable g (productLaw f s N) →
      Integrable (fun Z : Config N =>
        goodIndRow α T f χ row flow s N Z *
          derivFactor row N u (predRelPos χ row flow n s N i j u Z) *
          ‖rieszKernel α (position (Z j) - ζ Z)‖ * g Z)
        (productLaw f s N) ∧
      (∫ Z : Config N,
          goodIndRow α T f χ row flow s N Z *
            derivFactor row N u (predRelPos χ row flow n s N i j u Z) *
            ‖rieszKernel α (position (Z j) - ζ Z)‖ * g Z
          ∂(productLaw f s N)) ≤
        C * (N : ℝ) ^ η * signRstar row N ^ (row.d : ℝ) *
          (signA row N + u) ^ (-1 + (row.d : ℝ)) *
          ∫ Z : Config N, g Z ∂(productLaw f s N)
  /-- field -/
  trpred : ∃ Ctr : ℝ, 0 ≤ Ctr ∧ ∀ᶠ N : ℕ in atTop, ∀ s ∈ Set.Icc (0 : ℝ) T,
    ∀ (i j : Fin N), i ≠ j → ∀ Z : Config N,
    PredictionGoodRow 1 α T f χ row flow s N Z →
    ∀ u ∈ Set.Icc (0 : ℝ) (signH row N),
      variationSize (RieszChaos.ProofsB.S10Corrected.testedVariationTs α T χ row flow.Φ n s N i j i n u Z) u ≤
          Ctr * (trpredSoft α f χ row N flow.Φ s n i j Z C0 +
            trpredBare α f χ row N flow.Φ s n i j Z C0) +
            (N : ℝ) ^ (-100 : ℝ) * ‖predictionDelta α f s N Z i‖ ∧
      variationSize (RieszChaos.ProofsB.S10Corrected.testedVariationTs α T χ row flow.Φ n s N i j j n u Z) u ≤
          Ctr * (trpredSoft α f χ row N flow.Φ s n j i Z C0 +
            trpredBare α f χ row N flow.Φ s n j i Z C0) +
            (N : ℝ) ^ (-100 : ℝ) * ‖predictionDelta α f s N Z j‖
  /-- field -/
  row_mean : ∀ η : ℝ, 0 < η → ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop, ∀ s ∈ Set.Icc (0 : ℝ) T,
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
  /-- field -/
  row_source : ∀ η : ℝ, 0 < η → ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop, ∀ s ∈ Set.Icc (0 : ℝ) T,
    ∀ (i j : Fin N), i ≠ j →
      Integrable (fun Z : Config N => sourceRow α χ row N i j Z)
        (productLaw f s N) ∧
      (∫ Z : Config N, sourceRow α χ row N i j Z ∂(productLaw f s N)) ≤
        C * (N : ℝ) ^ η * signB row N ^ (1 + (row.d : ℝ))
  /-- field -/
  row_background : ∀ η : ℝ, 0 < η → ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop, ∀ s ∈ Set.Icc (0 : ℝ) T,
    ∀ (i j : Fin N), i ≠ j →
      Integrable (fun Z : Config N =>
        (∑ k ∈ predictionIndexSet i j,
          RieszChaos.ProofsB.S10.predictionJ row N (signB row N) flow.Φ s i k Z *
            predictionVerrSoft α f χ row N flow.Φ s n i j Z C0 k))
        (productLaw f s N) ∧
      (∫ Z : Config N,
          (∑ k ∈ predictionIndexSet i j,
            RieszChaos.ProofsB.S10.predictionJ row N (signB row N) flow.Φ s i k Z *
              predictionVerrSoft α f χ row N flow.Φ s n i j Z C0 k)
          ∂(productLaw f s N)) ≤
        C * (N : ℝ) ^ η *
          ((signH row N) ^ 2 * signBPrime row N ^ (1 + (row.d : ℝ)) +
            (signH row N) ^ 4 * signB row N ^ (1 + (row.d : ℝ)) +
            (N : ℝ)⁻¹)
  /-- field -/
  bare_decomp : ∀ η : ℝ, 0 < η → ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop, ∀ s ∈ Set.Icc (0 : ℝ) T,
    ∀ (i j : Fin N), i ≠ j →
      ∃ (ci cj : Config N → Fin N → ℝ),
        (∀ (Z : Config N) (p : Fin N), 0 ≤ ci Z p) ∧
        (∀ Z : Config N, PredictionGoodRow 1 α T f χ row flow s N Z →
          ∑ p : Fin N, ci Z p ≤ C * (N : ℝ) ^ η / (N : ℝ)) ∧
        (∀ (W : Config N) (z : Phase) (p : Fin N),
          ci (Function.update W j z) p = ci W p) ∧
        (∀ p : Fin N, Measurable (fun Z' : Config N => ci Z' p)) ∧
        (∀ p : Fin N, Integrable (fun Z' : Config N => ci Z' p) (productLaw f s N)) ∧
        (∀ Z : Config N, PredictionGoodRow 1 α T f χ row flow s N Z →
          trpredBare α f χ row N flow.Φ s n i j Z C0 =
            ∑ p : Fin N, ci Z p * wbpKPair α (Z p) (Z j)) ∧
        (∀ (Z : Config N) (p : Fin N), 0 ≤ cj Z p) ∧
        (∀ Z : Config N, PredictionGoodRow 1 α T f χ row flow s N Z →
          ∑ p : Fin N, cj Z p ≤ C * (N : ℝ) ^ η / (N : ℝ)) ∧
        (∀ (W : Config N) (z : Phase) (p : Fin N),
          cj (Function.update W i z) p = cj W p) ∧
        (∀ p : Fin N, Measurable (fun Z' : Config N => cj Z' p)) ∧
        (∀ p : Fin N, Integrable (fun Z' : Config N => cj Z' p) (productLaw f s N)) ∧
        (∀ Z : Config N, PredictionGoodRow 1 α T f χ row flow s N Z →
          trpredBare α f χ row N flow.Φ s n j i Z C0 =
            ∑ p : Fin N, cj Z p * wbpKPair α (Z p) (Z i))
  /-- field -/
  soft_regular : ∀ᶠ N : ℕ in atTop, ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ (i j : Fin N), i ≠ j →
    (∀ Z : Config N, 0 ≤ sourceRow α χ row N i j Z) ∧
    Measurable (fun Z : Config N => sourceRow α χ row N i j Z) ∧
    Integrable (fun Z : Config N => sourceRow α χ row N i j Z) (productLaw f s N) ∧
    (∀ (W : Config N) (z : Phase),
      sourceRow α χ row N i j (Function.update W j z) = sourceRow α χ row N i j W) ∧
    (∀ Z : Config N, 0 ≤ trpredSoft α f χ row N flow.Φ s n i j Z C0) ∧
    Measurable (fun Z : Config N => trpredSoft α f χ row N flow.Φ s n i j Z C0) ∧
    Integrable (fun Z : Config N => trpredSoft α f χ row N flow.Φ s n i j Z C0)
      (productLaw f s N) ∧
    (∀ (W : Config N) (z : Phase),
      trpredSoft α f χ row N flow.Φ s n i j (Function.update W j z) C0 =
        trpredSoft α f χ row N flow.Φ s n i j W C0)
  /-- field -/
  integrable_LT : ∀ᶠ N : ℕ in atTop, ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ (i j : Fin N), i ≠ j →
    ∀ u ∈ Set.Icc (0 : ℝ) (signH row N),
      Integrable (fun Z : Config N =>
        (1 - transEta χ row N u * switchCij χ row N i j Z) *
          |RieszChaos.ProofsB.cut_LT flow (velocityScore f) χ row n s i j u Z|) (productLaw f s N)
  /-- field -/
  interval_integrable_LT : ∀ᶠ N : ℕ in atTop, ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ (i j : Fin N), i ≠ j →
    IntervalIntegrable (fun u : ℝ =>
        ∫ Z : Config N,
          (1 - transEta χ row N u * switchCij χ row N i j Z) *
            |RieszChaos.ProofsB.cut_LT flow (velocityScore f) χ row n s i j u Z| ∂(productLaw f s N))
        volume 0 (signH row N) ∧
    IntervalIntegrable (fun u : ℝ =>
        ∫ Z : Config N,
          goodIndRow α T f χ row flow s N Z *
            ((1 - transEta χ row N u * switchCij χ row N i j Z) *
              |RieszChaos.ProofsB.cut_LT flow (velocityScore f) χ row n s i j u Z|) ∂(productLaw f s N))
        volume 0 (signH row N) ∧
    IntervalIntegrable (fun u : ℝ =>
        ∫ Z : Config N,
          (1 - goodIndRow α T f χ row flow s N Z) *
            ((1 - transEta χ row N u * switchCij χ row N i j Z) *
              |RieszChaos.ProofsB.cut_LT flow (velocityScore f) χ row n s i j u Z|) ∂(productLaw f s N))
        volume 0 (signH row N)
  /-- field -/
  integrable_bare_term : ∀ᶠ N : ℕ in atTop, ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ (i j : Fin N), i ≠ j →
    ∀ u ∈ Set.Icc (0 : ℝ) (signH row N),
      Integrable (RieszChaos.ProofsB.S11RowMigrate.goodTermRow α T f χ row flow n s N i j u
        (fun Z => trpredBare α f χ row N flow.Φ s n i j Z C0)) (productLaw f s N) ∧
      Integrable (RieszChaos.ProofsB.S11RowMigrate.goodTermRow α T f χ row flow n s N i j u
        (fun Z => trpredBare α f χ row N flow.Φ s n j i Z C0)) (productLaw f s N)
  /-- field -/
  interval_integrable_terms : ∀ᶠ N : ℕ in atTop, ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ (i j : Fin N), i ≠ j →
    IntervalIntegrable (fun u : ℝ =>
        ∫ Z : Config N,
          goodIndRow α T f χ row flow s N Z *
            ((1 - transEta χ row N u * switchCij χ row N i j Z) *
              (derivFactor row N u (predRelPos χ row flow n s N i j u Z) *
                trpredSoft α f χ row N flow.Φ s n i j Z C0))
          ∂(productLaw f s N)) volume 0 (signH row N) ∧
    IntervalIntegrable (fun u : ℝ =>
        ∫ Z : Config N,
          goodIndRow α T f χ row flow s N Z *
            ((1 - transEta χ row N u * switchCij χ row N i j Z) *
              (derivFactor row N u (predRelPos χ row flow n s N i j u Z) *
                trpredBare α f χ row N flow.Φ s n i j Z C0))
          ∂(productLaw f s N)) volume 0 (signH row N) ∧
    IntervalIntegrable (fun u : ℝ =>
        ∫ Z : Config N,
          goodIndRow α T f χ row flow s N Z *
            ((1 - transEta χ row N u * switchCij χ row N i j Z) *
              (derivFactor row N u (predRelPos χ row flow n s N i j u Z) *
                trpredSoft α f χ row N flow.Φ s n j i Z C0))
          ∂(productLaw f s N)) volume 0 (signH row N) ∧
    IntervalIntegrable (fun u : ℝ =>
        ∫ Z : Config N,
          goodIndRow α T f χ row flow s N Z *
            ((1 - transEta χ row N u * switchCij χ row N i j Z) *
              (derivFactor row N u (predRelPos χ row flow n s N i j u Z) *
                trpredBare α f χ row N flow.Φ s n j i Z C0))
          ∂(productLaw f s N)) volume 0 (signH row N) ∧
    IntervalIntegrable (fun u : ℝ =>
        ∫ Z : Config N,
          goodIndRow α T f χ row flow s N Z *
            (derivFactor row N u (predRelPos χ row flow n s N i j u Z) *
              ((N : ℝ) ^ (-100 : ℝ) *
                (‖predictionDelta α f s N Z i‖ + ‖predictionDelta α f s N Z j‖)))
          ∂(productLaw f s N)) volume 0 (signH row N)
  /-- field -/
  interval_integrable_source_soft : ∀ᶠ N : ℕ in atTop, ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ (i j : Fin N), i ≠ j →
    IntervalIntegrable (fun u : ℝ =>
        ∫ Z : Config N,
          RieszChaos.ProofsB.S11RowMigrate.goodTermRow α T f χ row flow n s N i j u (fun Z => sourceRow α χ row N i j Z) Z
          ∂(productLaw f s N)) volume 0 (signH row N) ∧
    IntervalIntegrable (fun u : ℝ =>
        ∫ Z : Config N,
          RieszChaos.ProofsB.S11RowMigrate.goodTermRow α T f χ row flow n s N i j u
            (fun Z => softJ α f χ row N flow.Φ s n i j Z C0) Z
          ∂(productLaw f s N)) volume 0 (signH row N)
  /-- field -/
  tiny_regular : ∀ᶠ N : ℕ in atTop, ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ (i j : Fin N), i ≠ j →
    ∀ u ∈ Set.Icc (0 : ℝ) (signH row N),
      Integrable (fun Z : Config N =>
        goodIndRow α T f χ row flow s N Z *
          (derivFactor row N u (predRelPos χ row flow n s N i j u Z) *
            ((N : ℝ) ^ (-100 : ℝ) *
              (‖predictionDelta α f s N Z i‖ + ‖predictionDelta α f s N Z j‖))))
        (productLaw f s N)
  /-- field -/
  tiny_delta : ∀ η : ℝ, 0 < η → ∃ C : ℝ, 0 ≤ C ∧
    ∀ᶠ N : ℕ in atTop, ∀ s ∈ Set.Icc (0 : ℝ) T,
      ‖(1 / (N : ℝ)) *
          ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j : Fin N => i < j),
            ∫ u in (0 : ℝ)..(signH row N),
              ∫ Z : Config N,
                goodIndRow α T f χ row flow s N Z *
                  (derivFactor row N u (predRelPos χ row flow n s N i j u Z) *
                    ((N : ℝ) ^ (-100 : ℝ) *
                      (‖predictionDelta α f s N Z i‖ +
                        ‖predictionDelta α f s N Z j‖)))
                ∂(productLaw f s N)‖ ≤
        C * (N : ℝ) ^ η * ‖transcostBound row N‖


end RieszChaos.ProofsB.S11
