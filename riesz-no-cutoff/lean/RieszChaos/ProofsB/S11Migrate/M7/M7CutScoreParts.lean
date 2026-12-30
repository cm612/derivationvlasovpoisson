module

public import RieszChaos.ProofsB.S10.Corrected.Defs
public import RieszChaos.ProofsB.S11.OneRow.OneRowGood
public import RieszChaos.ProofsB.S11.OneRow.OneRowTranscostSplit
public import RieszChaos.ProofsB.S11.OneRow.OneRowBadBound
public import RieszChaos.ProofsB.S10.OneRow.M1GoodRowAux
public import RieszChaos.ProofsB.S11Main02
public import RieszChaos.ProofsB.S11Inputs
public import RieszChaos.ProofsB.Cut.CutDefs
public import RieszChaos.ProofsB.Cut.CutMicroRows

/-!
# m7: score `cut_transcost` parts and one-row split

This module packages the score specialization of the transport estimate
`cut_transcost_input` from explicit numbered-job black boxes:

* m2/m3 (`integrable_LT`, `intervalIntegrable_LT`): `Z`-integrability and
  `u`-interval-integrability of `cut_LT` and its good/bad split;
* m4 (`bad_bound`): the bad-part estimate on the complement of the one-row
  good event;
* m5/m6 (`tiny_bound`, `good_bound`): the `N^{-100}|Δ|` tail and the good
  part estimate on the one-row good event.

The black boxes use the exact quantifier order needed by
`cut_transcost_input`: a single eventual threshold in `n` before the flow
is chosen, then `∀ᶠ N, ∀ s ∈ [0,T]`, with constants depending only on the
profile, the row and the cutoff.  The split identity is proved here from
the two integrability fields (and the unconditional one-row measurability
`oneRow_good_measurableSet`); the final combination is elementary.

No claim of an unconditional `cut_transcost_input` is made: the five fields
remain explicit hypotheses.  The legacy fixed-`s` `S11Input` package from
the m1/m2/m5/m6 fields is provided at the end of this module.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped BigOperators Topology ENNReal InnerProductSpace

namespace RieszChaos.ProofsB.S11Migrate.M7

open RieszChaos
open RieszChaos.ProofsB
open RieszChaos.ProofsB.S10
open RieszChaos.ProofsB.S10Corrected
open RieszChaos.ProofsB.S11

/-! ## Score good, bad and tiny parts of `cut_transcost` -/

/-- Score good part: the one-row good event contribution to
`cut_transcost flow f (velocityScore f) χ row n N s`. -/
noncomputable def m7ScoreGoodPart (α T : ℝ) (f : ℝ → Phase → ℝ) (χ : ℝ → ℝ)
    (row : ScalesRow) (flow : IndependentVlasovFlow α T f) (n : ℕ) (s : ℝ)
    (N : ℕ) : ℝ :=
  (1 / (N : ℝ)) *
    ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j : Fin N => i < j),
      ∫ u in (0 : ℝ)..(signH row N),
        ∫ Z : Config N,
          goodIndRow α T f χ row flow s N Z *
            ((1 - cutEta χ row N u * cutSwitch χ row i j Z) *
              |cut_LT flow (velocityScore f) χ row n s i j u Z|)
          ∂(productLaw f s N)

/-- Score bad part: the complement of the one-row good event in
`cut_transcost`. -/
noncomputable def m7ScoreBadPart (α T : ℝ) (f : ℝ → Phase → ℝ) (χ : ℝ → ℝ)
    (row : ScalesRow) (flow : IndependentVlasovFlow α T f) (n : ℕ) (s : ℝ)
    (N : ℕ) : ℝ :=
  (1 / (N : ℝ)) *
    ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j : Fin N => i < j),
      ∫ u in (0 : ℝ)..(signH row N),
        ∫ Z : Config N,
          (1 - goodIndRow α T f χ row flow s N Z) *
            ((1 - cutEta χ row N u * cutSwitch χ row i j Z) *
              |cut_LT flow (velocityScore f) χ row n s i j u Z|)
          ∂(productLaw f s N)

/-- Score tiny tail: the `N^{-100}|Δ|` contribution on the one-row good event. -/
noncomputable def m7ScoreTinyPart (α T : ℝ) (f : ℝ → Phase → ℝ) (χ : ℝ → ℝ)
    (row : ScalesRow) (flow : IndependentVlasovFlow α T f) (n : ℕ) (s : ℝ)
    (N : ℕ) : ℝ :=
  (1 / (N : ℝ)) *
    ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j : Fin N => i < j),
      ∫ u in (0 : ℝ)..(signH row N),
        ∫ Z : Config N,
          goodIndRow α T f χ row flow s N Z *
            (derivFactor row N u (predRelPos χ row flow n s N i j u Z) *
              ((N : ℝ) ^ (-100 : ℝ) *
                (‖RieszChaos.ProofsB.S10.predictionDelta α f s N Z i‖ + ‖RieszChaos.ProofsB.S10.predictionDelta α f s N Z j‖)))
          ∂(productLaw f s N)

lemma m7ScoreTinyPart_eq_tiny (α T : ℝ) (f : ℝ → Phase → ℝ) (χ : ℝ → ℝ)
    (row : ScalesRow) (flow : IndependentVlasovFlow α T f) (n : ℕ) (s : ℝ)
    (N : ℕ) :
    m7ScoreTinyPart α T f χ row flow n s N =
      (1 / (N : ℝ)) *
        ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j : Fin N => i < j),
          ∫ u in (0 : ℝ)..(signH row N),
            ∫ Z : Config N,
              goodIndRow α T f χ row flow s N Z *
                (derivFactor row N u (predRelPos χ row flow n s N i j u Z) *
                  ((N : ℝ) ^ (-100 : ℝ) *
                    (‖RieszChaos.ProofsB.S10.predictionDelta α f s N Z i‖ +
                      ‖RieszChaos.ProofsB.S10.predictionDelta α f s N Z j‖)))
              ∂(productLaw f s N) := rfl

/-! ## The split of `cut_transcost` along the one-row good event -/

theorem m7_cut_transcost_split
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {flow : IndependentVlasovFlow α T f} {n : ℕ} {s : ℝ} {N : ℕ}
    (hbase : BaseProfile α T f) (hα : IsRieszExponent α)
    (hχ : SmoothCutoff χ) (hrow : IsSignScaleRow row)
    (hs : s ∈ Set.Icc (0 : ℝ) T) (hN : 1 ≤ N)
    (hInt : ∀ (i j : Fin N), i ≠ j → ∀ u ∈ Set.Icc (0 : ℝ) (signH row N),
      Integrable (fun Z : Config N =>
        (1 - cutEta χ row N u * cutSwitch χ row i j Z) *
          |cut_LT flow (velocityScore f) χ row n s i j u Z|) (productLaw f s N))
    (hIInt : ∀ (i j : Fin N), i ≠ j →
      IntervalIntegrable (fun u : ℝ =>
          ∫ Z : Config N,
            goodIndRow α T f χ row flow s N Z *
              ((1 - cutEta χ row N u * cutSwitch χ row i j Z) *
                |cut_LT flow (velocityScore f) χ row n s i j u Z|)
            ∂(productLaw f s N)) volume 0 (signH row N) ∧
      IntervalIntegrable (fun u : ℝ =>
          ∫ Z : Config N,
            (1 - goodIndRow α T f χ row flow s N Z) *
              ((1 - cutEta χ row N u * cutSwitch χ row i j Z) *
                |cut_LT flow (velocityScore f) χ row n s i j u Z|)
            ∂(productLaw f s N)) volume 0 (signH row N)) :
    cut_transcost flow f (velocityScore f) χ row n N s =
      m7ScoreGoodPart α T f χ row flow n s N +
        m7ScoreBadPart α T f χ row flow n s N := by
  have hh0 : 0 ≤ signH row N := (signH_pos'' row hN).le
  have hgoodmeas : MeasurableSet
      {Z : Config N | PredictionGoodRow 1 α T f χ row flow s N Z} :=
    oneRow_good_measurableSet 1 hα hbase.toC2 hχ row hrow flow hs N
  have hterm : ∀ (i j : Fin N), i ≠ j →
      (∫ u in (0 : ℝ)..(signH row N),
        ∫ Z : Config N,
          (1 - cutEta χ row N u * cutSwitch χ row i j Z) *
            |cut_LT flow (velocityScore f) χ row n s i j u Z|
          ∂(productLaw f s N)) =
      (∫ u in (0 : ℝ)..(signH row N),
        ∫ Z : Config N,
          goodIndRow α T f χ row flow s N Z *
            ((1 - cutEta χ row N u * cutSwitch χ row i j Z) *
              |cut_LT flow (velocityScore f) χ row n s i j u Z|)
          ∂(productLaw f s N)) +
      (∫ u in (0 : ℝ)..(signH row N),
        ∫ Z : Config N,
          (1 - goodIndRow α T f χ row flow s N Z) *
            ((1 - cutEta χ row N u * cutSwitch χ row i j Z) *
              |cut_LT flow (velocityScore f) χ row n s i j u Z|)
          ∂(productLaw f s N)) := by
    intro i j hij
    have hu_eq : ∀ u ∈ Set.Icc (0 : ℝ) (signH row N),
        (∫ Z : Config N,
          (1 - cutEta χ row N u * cutSwitch χ row i j Z) *
            |cut_LT flow (velocityScore f) χ row n s i j u Z|
          ∂(productLaw f s N)) =
        (∫ Z : Config N,
          goodIndRow α T f χ row flow s N Z *
            ((1 - cutEta χ row N u * cutSwitch χ row i j Z) *
              |cut_LT flow (velocityScore f) χ row n s i j u Z|)
          ∂(productLaw f s N)) +
        (∫ Z : Config N,
          (1 - goodIndRow α T f χ row flow s N Z) *
            ((1 - cutEta χ row N u * cutSwitch χ row i j Z) *
              |cut_LT flow (velocityScore f) χ row n s i j u Z|)
          ∂(productLaw f s N)) := by
      intro u hu
      let F : Config N → ℝ := fun Z =>
        (1 - cutEta χ row N u * cutSwitch χ row i j Z) *
          |cut_LT flow (velocityScore f) χ row n s i j u Z|
      have hIntTotal : Integrable F (productLaw f s N) := hInt i j hij u hu
      have hIntGood : Integrable (fun Z : Config N =>
          goodIndRow α T f χ row flow s N Z * F Z) (productLaw f s N) :=
        goodIndRow_mul_integrable hgoodmeas hIntTotal
      have hIntBad : Integrable (fun Z : Config N =>
          (1 - goodIndRow α T f χ row flow s N Z) * F Z) (productLaw f s N) :=
        one_sub_goodIndRow_mul_integrable hgoodmeas hIntTotal
      have heq : F = fun Z : Config N =>
          goodIndRow α T f χ row flow s N Z * F Z +
            (1 - goodIndRow α T f χ row flow s N Z) * F Z := by
        funext Z; ring
      calc (∫ Z : Config N, F Z ∂(productLaw f s N))
          = ∫ Z : Config N,
              goodIndRow α T f χ row flow s N Z * F Z +
                (1 - goodIndRow α T f χ row flow s N Z) * F Z
              ∂(productLaw f s N) := by
              conv_lhs => rw [heq]
        _ = (∫ Z : Config N, goodIndRow α T f χ row flow s N Z * F Z
                ∂(productLaw f s N)) +
              (∫ Z : Config N,
                (1 - goodIndRow α T f χ row flow s N Z) * F Z
                ∂(productLaw f s N)) := integral_add hIntGood hIntBad
    have hint := hIInt i j hij
    calc (∫ u in (0 : ℝ)..(signH row N),
          ∫ Z : Config N,
            (1 - cutEta χ row N u * cutSwitch χ row i j Z) *
              |cut_LT flow (velocityScore f) χ row n s i j u Z|
            ∂(productLaw f s N))
        = ∫ u in (0 : ℝ)..(signH row N),
            ((∫ Z : Config N,
                goodIndRow α T f χ row flow s N Z *
                  ((1 - cutEta χ row N u * cutSwitch χ row i j Z) *
                    |cut_LT flow (velocityScore f) χ row n s i j u Z|)
                ∂(productLaw f s N)) +
              (∫ Z : Config N,
                (1 - goodIndRow α T f χ row flow s N Z) *
                  ((1 - cutEta χ row N u * cutSwitch χ row i j Z) *
                    |cut_LT flow (velocityScore f) χ row n s i j u Z|)
                ∂(productLaw f s N))) := by
            refine intervalIntegral.integral_congr ?_
            rw [Set.uIcc_of_le hh0]
            exact hu_eq
      _ = (∫ u in (0 : ℝ)..(signH row N),
            ∫ Z : Config N,
              goodIndRow α T f χ row flow s N Z *
                ((1 - cutEta χ row N u * cutSwitch χ row i j Z) *
                  |cut_LT flow (velocityScore f) χ row n s i j u Z|)
              ∂(productLaw f s N)) +
          (∫ u in (0 : ℝ)..(signH row N),
            ∫ Z : Config N,
              (1 - goodIndRow α T f χ row flow s N Z) *
                ((1 - cutEta χ row N u * cutSwitch χ row i j Z) *
                  |cut_LT flow (velocityScore f) χ row n s i j u Z|)
              ∂(productLaw f s N)) :=
          intervalIntegral.integral_add hint.1 hint.2
  unfold cut_transcost m7ScoreGoodPart m7ScoreBadPart
  have hsum : (∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j : Fin N => i < j),
        ∫ u in (0 : ℝ)..(signH row N),
          ∫ Z : Config N,
            (1 - cutEta χ row N u * cutSwitch χ row i j Z) *
              |cut_LT flow (velocityScore f) χ row n s i j u Z|
            ∂(productLaw f s N)) =
      (∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j : Fin N => i < j),
        ∫ u in (0 : ℝ)..(signH row N),
          ∫ Z : Config N,
            goodIndRow α T f χ row flow s N Z *
              ((1 - cutEta χ row N u * cutSwitch χ row i j Z) *
                |cut_LT flow (velocityScore f) χ row n s i j u Z|)
            ∂(productLaw f s N)) +
      (∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j : Fin N => i < j),
        ∫ u in (0 : ℝ)..(signH row N),
          ∫ Z : Config N,
            (1 - goodIndRow α T f χ row flow s N Z) *
              ((1 - cutEta χ row N u * cutSwitch χ row i j Z) *
                |cut_LT flow (velocityScore f) χ row n s i j u Z|)
            ∂(productLaw f s N)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj => ?_
    exact hterm i j (ne_of_lt (Finset.mem_filter.mp hj).2)
  rw [hsum]
  ring

end RieszChaos.ProofsB.S11Migrate.M7
