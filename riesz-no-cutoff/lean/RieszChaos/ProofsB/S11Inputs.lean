module

public import RieszChaos.ProofsB.S11Defs

/-!
# S11 inputs: the explicit hypotheses of `eq:transcost`

This file records the exact hypotheses under which `S11Assembly.lean`
proves `eq:transcost` (TeX 1694--1700).  They are the inputs of the task:

* `S11Input.m1_unweighted`, `S11Input.m1_weighted`: the two truncated
  relative-kernel expectation estimates of TeX 1680--1685, in the
  conditional (`E_j`) form integrated against an arbitrary function of
  the remaining marks;
* `S11Input.trpred`: S10 `eq_trpred_good` (TeX 1628--1632) for both
  tested endpoints of a pair;
* `S11Input.row_mean`: the conclusion of S10 `eq_row_of_rowInputs`
  (TeX 1640--1674) for the background row with the bare force of the
  other endpoint removed;
* `S11Input.row_background`: the TeX form of `eq:row` for the background
  term `∑_k J_{ik} Verr_k` of `eq:trpred`;
* `S11Input.bare_decomp`: the deterministic decomposition of the
  bare-force part of `eq:trpred` into initial forces `|K(x_p - x_j)|`
  with coefficients independent of `x_j` and total size `O_*(1/N)`
  (TeX 1686--1691);
* `S11Input.good_complement`: the contribution of the complement of the
  good event (absorbed by S3 `prediction_good_probability`);
* `S11Input.tiny_delta`: the `N^{-100} |Δ|` tail of `eq:trpred`.

All fields are exact inequalities; no final `eq:transcost` bound is
assumed.  The deterministic phase decomposition
`|𝒯 L_{ij}| ≤ C (u k_3 + k_2)(var_i + var_j)` is proved separately in
`S11DetBound.lean` from `BaseProfile`, `SmoothCutoff`, `IsSignScaleRow`
and the Riesz exponent hypotheses; `S11Det.lean` proves the `u ≤ 40 m`
support restriction of the first term of `eq:trpred`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped BigOperators Topology InnerProductSpace

namespace RieszChaos.ProofsB.S11

open RieszChaos
open RieszChaos.ProofsB.S10

/-! ## Good-event indicator and the pieces of `eq:trpred` -/

/-- Indicator of the good event `PredictionGood 1`. -/
noncomputable def goodInd (α T : ℝ) (f : ℝ → Phase → ℝ) (χ : ℝ → ℝ)
    (flow : IndependentVlasovFlow α T f) (s : ℝ) (N : ℕ) (Z : Config N) : ℝ := by
  classical
  exact if PredictionGood 1 α T f χ flow s N Z then 1 else 0

/-- The `j`-independent part of the first term of `eq:trpred`:
`N⁻¹ ∑_{k ∈ I} |K(x_i - x_k) - Q_b(x_i - x_k, v_i - v_k)|`. -/
noncomputable def sourceRow (α : ℝ) (χ : ℝ → ℝ) (row : ScalesRow) (N : ℕ)
    (i j : Fin N) (Z : Config N) : ℝ :=
  (1 / (N : ℝ)) * ∑ k ∈ predictionIndexSet i j,
    wbpQPair α χ row N (signB row N) (Z i) (Z k)

/-- The bare force of `j` in the first term of `eq:trpred`. -/
noncomputable def sourceBare (α : ℝ) {N : ℕ} (i j : Fin N) (Z : Config N) : ℝ :=
  (1 / (N : ℝ)) * wbpKPair α (Z i) (Z j)

/-- Newton acceleration with particle `j` omitted from the sum. -/
noncomputable def newtonAccelNoJ (α : ℝ) (N : ℕ) (j : Fin N) (Z : Config N)
    (k : Fin N) : Pos :=
  (1 / (N : ℝ)) • ∑ l ∈ (Finset.univ.erase k).erase j,
    rieszKernel α (position (Z k) - position (Z l))

/-- `predictionDelta` with particle `j` omitted from the Newton acceleration. -/
noncomputable def predictionDeltaNoJ (α : ℝ) (f : ℝ → Phase → ℝ) (s : ℝ)
    (N : ℕ) (j : Fin N) (Z : Config N) (k : Fin N) : Pos :=
  newtonAccelNoJ α N j Z k - rieszField α f s (position (Z k))

/-- The `j`-independent part of `predictionVerr`: `W^{l,-j}` in place of
`W^l` and `Δ^{-j}` in place of `Δ`. -/
noncomputable def predictionVerrSoft (α : ℝ) (f : ℝ → Phase → ℝ) (χ : ℝ → ℝ)
    (row : ScalesRow) (N : ℕ) (Φ : ℝ → ℝ → Phase → Phase) (s : ℝ) (n : ℕ)
    (i j : Fin N) (Z : Config N) (C0 : ℝ) : Fin N → ℝ :=
  let I := predictionIndexSet i j
  let J0 : Fin N → Fin N → ℝ := fun k p => predictionJ row N (signB row N) Φ s k p Z
  let J1 : Fin N → Fin N → ℝ := fun k p => predictionJ row N (signBPrime row N) Φ s k p Z
  let Wb : Fin N → ℝ := fun k => predictionWNoJ α χ row N (signB row N) i j k Z
  let Wbp : Fin N → ℝ := fun k => predictionWNoJ α χ row N (signBPrime row N) i j k Z
  let Δ : Fin N → ℝ := fun k => ‖predictionDeltaNoJ α f s N j Z k‖
  fun k => Wbp k
    + predictionBStar J1 I
        (fun p => ∑ r ∈ Finset.range (n - 1), predictionBStarPow J0 I r Wb p) k
    + C0 * predictionBStar J1 I
        (predictionBStarPow J0 I (n - 1) Δ) k

/-- The bare-force part of `predictionVerr` due to the forces `|K(x_p - x_j)|`
of `j` in `W^l` and in `Δ`. -/
noncomputable def predictionVerrBare (α : ℝ) (χ : ℝ → ℝ) (row : ScalesRow)
    (N : ℕ) (Φ : ℝ → ℝ → Phase → Phase) (s : ℝ) (n : ℕ) (i j : Fin N)
    (Z : Config N) (C0 : ℝ) : Fin N → ℝ :=
  let I := predictionIndexSet i j
  let J0 : Fin N → Fin N → ℝ := fun k p => predictionJ row N (signB row N) Φ s k p Z
  let J1 : Fin N → Fin N → ℝ := fun k p => predictionJ row N (signBPrime row N) Φ s k p Z
  let v : Fin N → ℝ := fun k => (1 / (N : ℝ)) * wbpKPair α (Z k) (Z j)
  fun k => v k
    + predictionBStar J1 I
        (fun p => ∑ r ∈ Finset.range (n - 1), predictionBStarPow J0 I r v p) k
    + C0 * predictionBStar J1 I
        (predictionBStarPow J0 I (n - 1) v) k

/-- The `j`-independent `eq:trpred` background term:
`N⁻¹ ∑_{k ∈ I} |K(x_i - x_k) - Q_b| + ∑_{k ∈ I} J_{ik} Verr^{soft}_k`. -/
noncomputable def trpredSoft (α : ℝ) (f : ℝ → Phase → ℝ) (χ : ℝ → ℝ)
    (row : ScalesRow) (N : ℕ) (Φ : ℝ → ℝ → Phase → Phase) (s : ℝ) (n : ℕ)
    (i j : Fin N) (Z : Config N) (C0 : ℝ) : ℝ :=
  sourceRow α χ row N i j Z +
    ∑ k ∈ predictionIndexSet i j,
      predictionJ row N (signB row N) Φ s i k Z *
        predictionVerrSoft α f χ row N Φ s n i j Z C0 k

/-- The `j`-independent background term `∑_{k ∈ I} J_{ik} Verr^{soft}_k`
of `eq:trpred`. -/
noncomputable def softJ (α : ℝ) (f : ℝ → Phase → ℝ) (χ : ℝ → ℝ)
    (row : ScalesRow) (N : ℕ) (Φ : ℝ → ℝ → Phase → Phase) (s : ℝ) (n : ℕ)
    (i j : Fin N) (Z : Config N) (C0 : ℝ) : ℝ :=
  ∑ k ∈ predictionIndexSet i j,
    predictionJ row N (signB row N) Φ s i k Z *
      predictionVerrSoft α f χ row N Φ s n i j Z C0 k

lemma trpredSoft_eq_sourceRow_add_softJ (α : ℝ) (f : ℝ → Phase → ℝ) (χ : ℝ → ℝ)
    (row : ScalesRow) (N : ℕ) (Φ : ℝ → ℝ → Phase → Phase) (s : ℝ) (n : ℕ)
    (i j : Fin N) (Z : Config N) (C0 : ℝ) :
    trpredSoft α f χ row N Φ s n i j Z C0 =
      sourceRow α χ row N i j Z +
        softJ α f χ row N Φ s n i j Z C0 := rfl

/-- The `j`-bare part of the `eq:trpred` background term. -/
noncomputable def trpredBare (α : ℝ) (f : ℝ → Phase → ℝ) (χ : ℝ → ℝ)
    (row : ScalesRow) (N : ℕ) (Φ : ℝ → ℝ → Phase → Phase) (s : ℝ) (n : ℕ)
    (i j : Fin N) (Z : Config N) (C0 : ℝ) : ℝ :=
  sourceBare α i j Z +
    ∑ k ∈ predictionIndexSet i j,
      predictionJ row N (signB row N) Φ s i k Z *
        predictionVerrBare α χ row N Φ s n i j Z C0 k

/-- The `eq:trpred` right hand side (background plus tested source and the
`N^{-100}` tail), without the constant `2`. -/
noncomputable def trpredRHS (α T : ℝ) (f : ℝ → Phase → ℝ) (χ : ℝ → ℝ)
    (row : ScalesRow) (flow : IndependentVlasovFlow α T f) (n : ℕ) (s : ℝ)
    (N : ℕ) (i j : Fin N) (Z : Config N) (C0 : ℝ) : ℝ :=
  predictionSource α χ row N i j Z +
    ∑ k ∈ predictionIndexSet i j,
      predictionJ row N (signB row N) flow.Φ s i k Z *
        predictionVerr α f χ row N flow.Φ s n i j Z C0 k

/-- Contribution of the good event `PredictionGood 1` to `eq:transcost`. -/
noncomputable def transcostGoodPart (α T : ℝ) (f : ℝ → Phase → ℝ) (χ : ℝ → ℝ)
    (row : ScalesRow) (flow : IndependentVlasovFlow α T f) (n : ℕ) (s : ℝ)
    (N : ℕ) : ℝ :=
  (1 / (N : ℝ)) *
    ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j : Fin N => i < j),
      ∫ u in (0 : ℝ)..(signH row N),
        ∫ Z : Config N,
          goodInd α T f χ flow s N Z *
            ((1 - transEta χ row N u * switchCij χ row N i j Z) *
              |predictionLT α T f χ row flow n s N i j u Z|)
          ∂(productLaw f s N)

/-- Contribution of the complement of the good event to `eq:transcost`. -/
noncomputable def transcostBadPart (α T : ℝ) (f : ℝ → Phase → ℝ) (χ : ℝ → ℝ)
    (row : ScalesRow) (flow : IndependentVlasovFlow α T f) (n : ℕ) (s : ℝ)
    (N : ℕ) : ℝ :=
  (1 / (N : ℝ)) *
    ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j : Fin N => i < j),
      ∫ u in (0 : ℝ)..(signH row N),
        ∫ Z : Config N,
          (1 - goodInd α T f χ flow s N Z) *
            ((1 - transEta χ row N u * switchCij χ row N i j Z) *
              |predictionLT α T f χ row flow n s N i j u Z|)
          ∂(productLaw f s N)

/-- The truncated coefficient weight used for the bare-force terms: on the
good event (where the coefficient sum bound holds) it equals the coefficient,
and off it it is set to zero so that the bound on the sum holds pointwise. -/
noncomputable def bareWeight {N : ℕ} (ci : Config N → Fin N → ℝ) (bound : ℝ)
    (j p : Fin N) (Z : Config N) : ℝ := by
  classical
  exact if p = j then 0 else
    if (∑ q : Fin N, ci Z q) ≤ bound then ci Z p else 0

lemma sum_bareWeight_le {N : ℕ} (ci : Config N → Fin N → ℝ) (bound : ℝ)
    (j : Fin N) (Z : Config N) (hci : ∀ q, 0 ≤ ci Z q) (hbound : 0 ≤ bound) :
    ∑ p : Fin N, bareWeight ci bound j p Z ≤ bound := by
  classical
  by_cases hsum : (∑ q : Fin N, ci Z q) ≤ bound
  · have hrew : ∀ p : Fin N, bareWeight ci bound j p Z =
        if p = j then 0 else ci Z p := by
      intro p
      unfold bareWeight
      simp [hsum]
    calc ∑ p : Fin N, bareWeight ci bound j p Z
        = ∑ p : Fin N, (if p = j then 0 else ci Z p) :=
          Finset.sum_congr rfl fun p _ => hrew p
      _ ≤ ∑ p : Fin N, ci Z p := by
          refine Finset.sum_le_sum fun p _ => ?_
          split_ifs with hp
          · exact hci p
          · exact le_rfl
      _ ≤ bound := hsum
  · have hzero : ∀ p : Fin N, bareWeight ci bound j p Z = 0 := by
      intro p
      unfold bareWeight
      by_cases hp : p = j <;> simp [hp, hsum]
    rw [Finset.sum_eq_zero (fun p _ => hzero p)]
    exact hbound


/-- The integrand of a soft/bare term for a function `A` of the configuration. -/
noncomputable def goodTerm (α T : ℝ) (f : ℝ → Phase → ℝ) (χ : ℝ → ℝ)
    (row : ScalesRow) (flow : IndependentVlasovFlow α T f) (n : ℕ) (s : ℝ)
    (N : ℕ) (i j : Fin N) (u : ℝ) (A : Config N → ℝ) (Z : Config N) : ℝ :=
  goodInd α T f χ flow s N Z *
    ((1 - transEta χ row N u * switchCij χ row N i j Z) *
      (derivFactor row N u (predRelPos χ row flow n s N i j u Z) * A Z))

/-- The integrand of the `N^{-100} |Δ|` tail of `eq:trpred`. -/
noncomputable def goodTinyTerm (α T : ℝ) (f : ℝ → Phase → ℝ) (χ : ℝ → ℝ)
    (row : ScalesRow) (flow : IndependentVlasovFlow α T f) (n : ℕ) (s : ℝ)
    (N : ℕ) (i j : Fin N) (u : ℝ) (Z : Config N) : ℝ :=
  goodInd α T f χ flow s N Z *
    (derivFactor row N u (predRelPos χ row flow n s N i j u Z) *
      ((N : ℝ) ^ (-100 : ℝ) *
        (‖predictionDelta α f s N Z i‖ + ‖predictionDelta α f s N Z j‖)))

/-! ## The input structure -/

/-- The explicit hypotheses of `eq:transcost`. -/
structure S11Input (α T : ℝ) (f : ℝ → Phase → ℝ) (χ : ℝ → ℝ) (row : ScalesRow)
    (flow : IndependentVlasovFlow α T f) (n : ℕ) (s : ℝ) (C0 : ℝ) : Prop where
  /-- Measurability in `Z` of the derivative factor `derivFactor` and of the
  cutoff multiplier `1 - η C^{ij}`. -/
  measurable_D : ∀ (N : ℕ) (i j : Fin N) (u : ℝ),
    Measurable (fun Z : Config N =>
      derivFactor row N u (predRelPos χ row flow n s N i j u Z))
  measurable_cutoff : ∀ (N : ℕ) (i j : Fin N) (u : ℝ),
    Measurable (fun Z : Config N =>
      1 - transEta χ row N u * switchCij χ row N i j Z)
  /-- Measurability of the good event (used to split the integral into the
  good and bad parts). -/
  good_meas : ∀ N : ℕ,
    MeasurableSet {Z : Config N | PredictionGood 1 α T f χ flow s N Z}
  /-- m1, unweighted form of TeX 1680--1681: conditional expectation over
  the second mark `j`, integrated against an arbitrary function of the
  remaining marks. -/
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
  /-- m1, force-weighted form of TeX 1682--1685. -/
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
  /-- S10 `eq:trpred` (TeX 1628--1632) for the two tested endpoints `i` and `j`. -/
  trpred : ∀ᶠ N : ℕ in atTop, ∀ (i j : Fin N), i ≠ j → ∀ Z : Config N,
    PredictionGood 1 α T f χ flow s N Z →
    ∀ u ∈ Set.Icc (0 : ℝ) (signH row N),
      variationSize (testedVariation α χ row flow.Φ n s N i j i n u Z) u ≤
          2 * trpredRHS α T f χ row flow n s N i j Z C0 +
            (N : ℝ) ^ (-100 : ℝ) * ‖predictionDelta α f s N Z i‖ ∧
      variationSize (testedVariation α χ row flow.Φ n s N i j j n u Z) u ≤
          2 * trpredRHS α T f χ row flow n s N j i Z C0 +
            (N : ℝ) ^ (-100 : ℝ) * ‖predictionDelta α f s N Z j‖
  /-- S10 `eq:row_of_rowInputs` (TeX 1640--1674) in its accepted Lean form. -/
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
  /-- TeX `eq:row` background expectation: the `∑_k J_{ik} Verr^{soft}_k`
  term of `eq:trpred` (TeX 1640--1641). -/
  row_background : ∀ η : ℝ, 0 < η → ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,
    ∀ (i j : Fin N), i ≠ j →
      Integrable (fun Z : Config N =>
        (∑ k ∈ predictionIndexSet i j,
          predictionJ row N (signB row N) flow.Φ s i k Z *
            predictionVerrSoft α f χ row N flow.Φ s n i j Z C0 k))
        (productLaw f s N) ∧
      (∫ Z : Config N,
          (∑ k ∈ predictionIndexSet i j,
            predictionJ row N (signB row N) flow.Φ s i k Z *
              predictionVerrSoft α f χ row N flow.Φ s n i j Z C0 k)
          ∂(productLaw f s N)) ≤
        C * (N : ℝ) ^ η *
          ((signH row N) ^ 2 * signBPrime row N ^ (1 + (row.d : ℝ)) +
            (signH row N) ^ 4 * signB row N ^ (1 + (row.d : ℝ)) +
            (N : ℝ)⁻¹)
  /-- The row-source expectation `E_Z[N⁻¹ ∑_{k ∈ I} |K(x_i - x_k) - Q_b|] ≲ b^{1+d}`
  (from S2 `s2_conditional_Q_close` and S10 pair Fubini). -/
  row_source : ∀ η : ℝ, 0 < η → ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,
    ∀ (i j : Fin N), i ≠ j →
      Integrable (fun Z : Config N => sourceRow α χ row N i j Z)
        (productLaw f s N) ∧
      (∫ Z : Config N, sourceRow α χ row N i j Z ∂(productLaw f s N)) ≤
        C * (N : ℝ) ^ η * signB row N ^ (1 + (row.d : ℝ))
  /-- The deterministic bare-force decomposition of the `eq:trpred` background
  term: on the good event, the `j`-bare term is a nonnegative combination of
  `|K(x_p - x_j)|` with coefficients independent of `Z_j` whose sum is
  `O_*(1/N)`.  The `i`- and `j`-versions are both recorded. -/
  bare_decomp : ∀ η : ℝ, 0 < η → ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,
    ∀ (i j : Fin N), i ≠ j →
      ∃ (ci cj : Config N → Fin N → ℝ),
        (∀ (Z : Config N) (p : Fin N), 0 ≤ ci Z p) ∧
        (∀ Z : Config N, PredictionGood 1 α T f χ flow s N Z →
          ∑ p : Fin N, ci Z p ≤ C * (N : ℝ) ^ η / (N : ℝ)) ∧
        (∀ (W : Config N) (z : Phase) (p : Fin N),
          ci (Function.update W j z) p = ci W p) ∧
        (∀ p : Fin N, Measurable (fun Z' : Config N => ci Z' p)) ∧
        (∀ p : Fin N, Integrable (fun Z' : Config N => ci Z' p) (productLaw f s N)) ∧
        (∀ Z : Config N, PredictionGood 1 α T f χ flow s N Z →
          trpredBare α f χ row N flow.Φ s n i j Z C0 =
            ∑ p : Fin N, ci Z p * wbpKPair α (Z p) (Z j)) ∧
        (∀ (Z : Config N) (p : Fin N), 0 ≤ cj Z p) ∧
        (∀ Z : Config N, PredictionGood 1 α T f χ flow s N Z →
          ∑ p : Fin N, cj Z p ≤ C * (N : ℝ) ^ η / (N : ℝ)) ∧
        (∀ (W : Config N) (z : Phase) (p : Fin N),
          cj (Function.update W i z) p = cj W p) ∧
        (∀ p : Fin N, Measurable (fun Z' : Config N => cj Z' p)) ∧
        (∀ p : Fin N, Integrable (fun Z' : Config N => cj Z' p) (productLaw f s N)) ∧
        (∀ Z : Config N, PredictionGood 1 α T f χ flow s N Z →
          trpredBare α f χ row N flow.Φ s n j i Z C0 =
            ∑ p : Fin N, cj Z p * wbpKPair α (Z p) (Z i))
  /-- Regularity of `sourceRow` and `trpredSoft`: nonnegativity, measurability,
  integrability and independence of the omitted endpoint. -/
  soft_regular : ∀ᶠ N : ℕ in atTop, ∀ (i j : Fin N), i ≠ j →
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
  /-- Integrability of the `predictionLT` integrand of `transcostLHS`. -/
  integrable_LT : ∀ᶠ N : ℕ in atTop, ∀ (i j : Fin N), i ≠ j →
    ∀ u ∈ Set.Icc (0 : ℝ) (signH row N),
      Integrable (fun Z : Config N =>
        (1 - transEta χ row N u * switchCij χ row N i j Z) *
          |predictionLT α T f χ row flow n s N i j u Z|) (productLaw f s N)
  /-- Interval integrability in `u` of the inner integrals split along the
  good event (the measurability input of `eq:transcost`). -/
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
  /-- Integrability in `Z` of the cutoff-inserted bare terms. -/
  integrable_bare_term : ∀ᶠ N : ℕ in atTop, ∀ (i j : Fin N), i ≠ j →
    ∀ u ∈ Set.Icc (0 : ℝ) (signH row N),
      Integrable (goodTerm α T f χ row flow n s N i j u
        (fun Z => trpredBare α f χ row N flow.Φ s n i j Z C0)) (productLaw f s N) ∧
      Integrable (goodTerm α T f χ row flow n s N i j u
        (fun Z => trpredBare α f χ row N flow.Φ s n j i Z C0)) (productLaw f s N)
  /-- Interval integrability in `u` of the inner integrals of the soft, bare
  and tiny pieces (the measurability input for integrating the pointwise
  decomposition over `u`). -/
  interval_integrable_terms : ∀ᶠ N : ℕ in atTop, ∀ (i j : Fin N), i ≠ j →
    IntervalIntegrable (fun u : ℝ =>
        ∫ Z : Config N,
          goodInd α T f χ flow s N Z *
            ((1 - transEta χ row N u * switchCij χ row N i j Z) *
              (derivFactor row N u (predRelPos χ row flow n s N i j u Z) *
                trpredSoft α f χ row N flow.Φ s n i j Z C0))
          ∂(productLaw f s N)) volume 0 (signH row N) ∧
    IntervalIntegrable (fun u : ℝ =>
        ∫ Z : Config N,
          goodInd α T f χ flow s N Z *
            ((1 - transEta χ row N u * switchCij χ row N i j Z) *
              (derivFactor row N u (predRelPos χ row flow n s N i j u Z) *
                trpredBare α f χ row N flow.Φ s n i j Z C0))
          ∂(productLaw f s N)) volume 0 (signH row N) ∧
    IntervalIntegrable (fun u : ℝ =>
        ∫ Z : Config N,
          goodInd α T f χ flow s N Z *
            ((1 - transEta χ row N u * switchCij χ row N i j Z) *
              (derivFactor row N u (predRelPos χ row flow n s N i j u Z) *
                trpredSoft α f χ row N flow.Φ s n j i Z C0))
          ∂(productLaw f s N)) volume 0 (signH row N) ∧
    IntervalIntegrable (fun u : ℝ =>
        ∫ Z : Config N,
          goodInd α T f χ flow s N Z *
            ((1 - transEta χ row N u * switchCij χ row N i j Z) *
              (derivFactor row N u (predRelPos χ row flow n s N i j u Z) *
                trpredBare α f χ row N flow.Φ s n j i Z C0))
          ∂(productLaw f s N)) volume 0 (signH row N) ∧
    IntervalIntegrable (fun u : ℝ =>
        ∫ Z : Config N,
          goodInd α T f χ flow s N Z *
            (derivFactor row N u (predRelPos χ row flow n s N i j u Z) *
              ((N : ℝ) ^ (-100 : ℝ) *
                (‖predictionDelta α f s N Z i‖ + ‖predictionDelta α f s N Z j‖)))
          ∂(productLaw f s N)) volume 0 (signH row N)
  /-- Interval integrability in `u` of the inner integrals of the
  `sourceRow` and `softJ` pieces. -/
  interval_integrable_source_soft : ∀ᶠ N : ℕ in atTop, ∀ (i j : Fin N), i ≠ j →
    IntervalIntegrable (fun u : ℝ =>
        ∫ Z : Config N,
          goodTerm α T f χ row flow n s N i j u (fun Z => sourceRow α χ row N i j Z) Z
          ∂(productLaw f s N)) volume 0 (signH row N) ∧
    IntervalIntegrable (fun u : ℝ =>
        ∫ Z : Config N,
          goodTerm α T f χ row flow n s N i j u
            (fun Z => softJ α f χ row N flow.Φ s n i j Z C0) Z
          ∂(productLaw f s N)) volume 0 (signH row N)
  /-- Contribution of the complement of the good event to `transcostLHS`. -/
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
  /-- Integrability of the `N^{-100}|Δ|` integrand. -/
  tiny_regular : ∀ᶠ N : ℕ in atTop, ∀ (i j : Fin N), i ≠ j →
    ∀ u ∈ Set.Icc (0 : ℝ) (signH row N),
      Integrable (fun Z : Config N =>
        goodInd α T f χ flow s N Z *
          (derivFactor row N u (predRelPos χ row flow n s N i j u Z) *
            ((N : ℝ) ^ (-100 : ℝ) *
              (‖predictionDelta α f s N Z i‖ + ‖predictionDelta α f s N Z j‖))))
        (productLaw f s N)
  /-- Contribution of the `N^{-100} |Δ|` tail of `eq:trpred`. -/
  tiny_delta : StarBound
    (fun N : ℕ =>
      (1 / (N : ℝ)) *
        ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j : Fin N => i < j),
          ∫ u in (0 : ℝ)..(signH row N),
            ∫ Z : Config N,
              goodInd α T f χ flow s N Z *
                (derivFactor row N u (predRelPos χ row flow n s N i j u Z) *
                  ((N : ℝ) ^ (-100 : ℝ) *
                    (‖predictionDelta α f s N Z i‖ +
                      ‖predictionDelta α f s N Z j‖)))
              ∂(productLaw f s N))
    (fun N : ℕ => transcostBound row N)

end RieszChaos.ProofsB.S11
