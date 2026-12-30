module

public import RieszChaos.ProofsB.S11.OneRow.OneRowGood

/-!
# One-row split of `transcostLHS`

One-row analogue of `S11Main01.eventually_transcostLHS_eq`: for a live
`S11Input` (only its `integrable_LT` field is reused) and the one-row
interval-integrability of the two split inner integrals, `transcostLHS`
splits into `transcostGoodPartRow + transcostBadPartRow` along the one-row
event `PredictionGoodRow 1 ... row`.

The measurability of the one-row event is supplied unconditionally by
`oneRow_good_measurableSet`; the one-row interval-integrability hypothesis
is exactly the migrated form of the third field of
`S11Input.interval_integrable_LT` (to be discharged by the LT-field work of
m3/m4, after the joint measurability of `predictionLT` is available).
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped BigOperators Topology

namespace RieszChaos.ProofsB.S11

open RieszChaos
open RieszChaos.ProofsB.S10

lemma oneRow_intervalIntegral_congr_Icc {f g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (h : ∀ u ∈ Set.Icc a b, f u = g u) :
    ∫ u in a..b, f u = ∫ u in a..b, g u := by
  refine intervalIntegral.integral_congr ?_
  rw [Set.uIcc_of_le hab]
  exact h

lemma eventually_transcostLHS_eq_row
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {flow : IndependentVlasovFlow α T f} {n : ℕ} {s : ℝ} {C0 : ℝ}
    (hbase : BaseProfile α T f)
    (hα : IsRieszExponent α) (hχ : SmoothCutoff χ) (hrow : IsSignScaleRow row)
    (hs : s ∈ Set.Icc (0 : ℝ) T)
    (hIn : S11Input α T f χ row flow n s C0)
    (hIIntRow : ∀ᶠ N : ℕ in atTop, ∀ (i j : Fin N), i ≠ j →
      IntervalIntegrable (fun u : ℝ => ∫ Z : Config N,
          goodIndRow α T f χ row flow s N Z *
            ((1 - transEta χ row N u * switchCij χ row N i j Z) *
              |predictionLT α T f χ row flow n s N i j u Z|)
          ∂(productLaw f s N)) volume 0 (signH row N) ∧
      IntervalIntegrable (fun u : ℝ => ∫ Z : Config N,
          (1 - goodIndRow α T f χ row flow s N Z) *
            ((1 - transEta χ row N u * switchCij χ row N i j Z) *
              |predictionLT α T f χ row flow n s N i j u Z|)
          ∂(productLaw f s N)) volume 0 (signH row N)) :
    ∀ᶠ N : ℕ in atTop,
      transcostLHS α T f χ row flow n s N =
        transcostGoodPartRow α T f χ row flow n s N +
          transcostBadPartRow α T f χ row flow n s N := by
  filter_upwards [eventually_ge_atTop 1, hIn.integrable_LT, hIIntRow]
    with N hN1 hIntLTN hIIntN
  have hh0 : 0 ≤ signH row N := (signH_pos'' row hN1).le
  have hgoodmeas : MeasurableSet
      {Z : Config N | PredictionGoodRow 1 α T f χ row flow s N Z} :=
    oneRow_good_measurableSet 1 hα hbase.toC2 hχ row hrow flow hs N
  have hterm : ∀ (i j : Fin N), i ≠ j →
      (∫ u in (0 : ℝ)..(signH row N),
        ∫ Z : Config N,
          (1 - transEta χ row N u * switchCij χ row N i j Z) *
            |predictionLT α T f χ row flow n s N i j u Z|
          ∂(productLaw f s N)) =
      (∫ u in (0 : ℝ)..(signH row N),
        ∫ Z : Config N,
          goodIndRow α T f χ row flow s N Z *
            ((1 - transEta χ row N u * switchCij χ row N i j Z) *
              |predictionLT α T f χ row flow n s N i j u Z|)
          ∂(productLaw f s N)) +
      (∫ u in (0 : ℝ)..(signH row N),
        ∫ Z : Config N,
          (1 - goodIndRow α T f χ row flow s N Z) *
            ((1 - transEta χ row N u * switchCij χ row N i j Z) *
              |predictionLT α T f χ row flow n s N i j u Z|)
          ∂(productLaw f s N)) := by
    intro i j hij
    have hu_eq : ∀ u ∈ Set.Icc (0 : ℝ) (signH row N),
        (∫ Z : Config N,
          (1 - transEta χ row N u * switchCij χ row N i j Z) *
            |predictionLT α T f χ row flow n s N i j u Z|
          ∂(productLaw f s N)) =
        (∫ Z : Config N,
          goodIndRow α T f χ row flow s N Z *
            ((1 - transEta χ row N u * switchCij χ row N i j Z) *
              |predictionLT α T f χ row flow n s N i j u Z|)
          ∂(productLaw f s N)) +
        (∫ Z : Config N,
          (1 - goodIndRow α T f χ row flow s N Z) *
            ((1 - transEta χ row N u * switchCij χ row N i j Z) *
              |predictionLT α T f χ row flow n s N i j u Z|)
          ∂(productLaw f s N)) := by
      intro u hu
      let F : Config N → ℝ := fun Z =>
        (1 - transEta χ row N u * switchCij χ row N i j Z) *
          |predictionLT α T f χ row flow n s N i j u Z|
      have hIntTotal : Integrable F (productLaw f s N) := hIntLTN i j hij u hu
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
          = ∫ Z : Config N, goodIndRow α T f χ row flow s N Z * F Z +
              (1 - goodIndRow α T f χ row flow s N Z) * F Z
              ∂(productLaw f s N) := by
              conv_lhs => rw [heq]
        _ = (∫ Z : Config N, goodIndRow α T f χ row flow s N Z * F Z
                ∂(productLaw f s N)) +
              (∫ Z : Config N,
                (1 - goodIndRow α T f χ row flow s N Z) * F Z
                ∂(productLaw f s N)) := integral_add hIntGood hIntBad
    have hint := hIIntN i j hij
    have hIntGoodU : IntervalIntegrable (fun u : ℝ => ∫ Z : Config N,
        goodIndRow α T f χ row flow s N Z *
          ((1 - transEta χ row N u * switchCij χ row N i j Z) *
            |predictionLT α T f χ row flow n s N i j u Z|)
        ∂(productLaw f s N)) volume 0 (signH row N) := hint.1
    have hIntBadU : IntervalIntegrable (fun u : ℝ => ∫ Z : Config N,
        (1 - goodIndRow α T f χ row flow s N Z) *
          ((1 - transEta χ row N u * switchCij χ row N i j Z) *
            |predictionLT α T f χ row flow n s N i j u Z|)
        ∂(productLaw f s N)) volume 0 (signH row N) := hint.2
    rw [oneRow_intervalIntegral_congr_Icc hh0 hu_eq,
      intervalIntegral.integral_add hIntGoodU hIntBadU]
  have hsum_eq : (∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j : Fin N => i < j),
        ∫ u in (0 : ℝ)..(signH row N),
          ∫ Z : Config N,
            (1 - transEta χ row N u * switchCij χ row N i j Z) *
              |predictionLT α T f χ row flow n s N i j u Z|
            ∂(productLaw f s N)) =
      (∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j : Fin N => i < j),
        ∫ u in (0 : ℝ)..(signH row N),
          ∫ Z : Config N,
            goodIndRow α T f χ row flow s N Z *
              ((1 - transEta χ row N u * switchCij χ row N i j Z) *
                |predictionLT α T f χ row flow n s N i j u Z|)
            ∂(productLaw f s N)) +
      (∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j : Fin N => i < j),
        ∫ u in (0 : ℝ)..(signH row N),
          ∫ Z : Config N,
            (1 - goodIndRow α T f χ row flow s N Z) *
              ((1 - transEta χ row N u * switchCij χ row N i j Z) *
                |predictionLT α T f χ row flow n s N i j u Z|)
            ∂(productLaw f s N)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hijlt : i < j := (Finset.mem_filter.mp hj).2
    exact hterm i j (ne_of_lt hijlt)
  unfold transcostLHS transcostGoodPartRow transcostBadPartRow
  rw [hsum_eq]
  ring

end RieszChaos.ProofsB.S11
