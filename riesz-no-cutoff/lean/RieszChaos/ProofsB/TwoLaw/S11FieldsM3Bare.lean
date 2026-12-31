module

public import RieszChaos.ProofsB.TwoLaw.TwoLawBase
public import RieszChaos.ProofsB.S11.Fields.M3Bare
public import RieszChaos.ProofsB.TwoLaw.S10S10RowWbp
public import RieszChaos.ProofsB.TwoLaw.S10S10RowWbpAux
public import RieszChaos.ProofsB.TwoLaw.S11FieldsSoftRegularCore
public import RieszChaos.ProofsB.TwoLaw.S3GoodMeasure

/-! Version for two laws of
`RieszChaos.ProofsB.S11.Fields.M3Bare`:
the paths and the field are those of the profile `f`, the particles are sampled
from `lawN N`, and the estimates for one particle hold for a majorant `lawD`. See `TwoLawBase`. -/

set_option autoImplicit false
set_option linter.all false

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped BigOperators Topology InnerProductSpace

open RieszChaos RieszChaos.ProofsB.TwoLaw

namespace RieszChaos.ProofsB.S11

open RieszChaos
open RieszChaos.ProofsB.S10

lemma m3_integrable_predictionVerrBare_gen {lawN : ℕ → ℝ → Phase → ℝ} {lawD : ℝ → Phase → ℝ}
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {flow : IndependentVlasovFlow α T f} {s : ℝ} {n : ℕ} {N : ℕ}
    (hbase : GPack α T f lawN lawD) (hframe : IsVlasovFrame α T f flow.Φ)
    (hrow : IsSignScaleRow row) (hα : IsRieszExponent α) (hα2 : α ≤ 2)
    (hs : s ∈ Set.Icc (0 : ℝ) T) (hN : 1 ≤ N) (i j : Fin N) (C0 : ℝ) :
    ∀ k, k ∈ predictionIndexSet i j →
      Integrable (fun Z : Config N =>
        predictionVerrBare α χ row N flow.Φ s n i j Z C0 k)
        (productLaw (lawN N) s N) := by
  classical
  intro k hk
  have hsprof : s ∈ profileTimeInterval T := profileTimeInterval_subset hs
  let I := predictionIndexSet i j
  let J0 : Config N → Fin N → Fin N → ℝ := fun Z a b =>
    RieszChaos.ProofsB.S10.predictionJ row N (signB row N) flow.Φ s a b Z
  let J1 : Config N → Fin N → Fin N → ℝ := fun Z a b =>
    RieszChaos.ProofsB.S10.predictionJ row N (signBPrime row N) flow.Φ s a b Z
  let v : Config N → Fin N → ℝ := fun Z p =>
    (1 / (N : ℝ)) * wbpKPair α (Z p) (Z j)
  have hJ0meas : ∀ a b, Measurable (fun Z : Config N => J0 Z a b) := by
    intro a b
    exact measurable_predictionJMatrix_entry flow s row N hN (signB_pos' row hN) a b
  have hJ1meas : ∀ a b, Measurable (fun Z : Config N => J1 Z a b) := by
    intro a b
    exact measurable_predictionJMatrix_entry flow s row N hN (signBPrime_pos' row hN) a b
  let Cj0 : ℝ := 65 * (signH row N / (N : ℝ)) *
    (signH row N * (1 + (signB row N) ^ (-3 + (row.d : ℝ))))
  let Cj1 : ℝ := 65 * (signH row N / (N : ℝ)) *
    (signH row N * (1 + (signBPrime row N) ^ (-3 + (row.d : ℝ))))
  have hCj00 : 0 ≤ Cj0 :=
    m2_predictionJMatrix_bound_nonneg row hN (signB_pos' row hN) _
  have hCj10 : 0 ≤ Cj1 :=
    m2_predictionJMatrix_bound_nonneg row hN (signBPrime_pos' row hN) _
  have hJ0bd : ∀ a b (Z : Config N), ‖J0 Z a b‖ ≤ Cj0 := by
    intro a b Z
    simpa [J0, Cj0, predictionJMatrix] using
      m2_predictionJMatrix_bound_gen (flow := flow) hframe hrow hN (Or.inl rfl) hs a b Z
  have hJ1bd : ∀ a b (Z : Config N), ‖J1 Z a b‖ ≤ Cj1 := by
    intro a b Z
    simpa [J1, Cj1, predictionJMatrix] using
      m2_predictionJMatrix_bound_gen (flow := flow) hframe hrow hN (Or.inr rfl) hs a b Z
  haveI : IsProbabilityMeasure (vlasovMeasure (lawN N) s) :=
    isProbabilityMeasure_vlasovMeasure_of_base_gen hbase hsprof
  have hKint : Integrable (Function.uncurry (wbpKPair α))
      ((vlasovMeasure (lawN N) s).prod (vlasovMeasure (lawN N) s)) :=
    wbpKPair_pair_integrable_gen hbase hα hα2 hsprof
  have hvInt : ∀ p, p ∈ I → Integrable (fun Z : Config N => v Z p) (productLaw (lawN N) s N) := by
    intro p hp
    have hpj : p ≠ j := (mem_predictionIndexSet.mp hp).2
    have h := integrable_pair_eval_of_integrable (μ := vlasovMeasure (lawN N) s)
      (measurable_wbpKPair_uncurry α) hKint hpj
    rw [productLaw_eq_pi_gen (lawN := lawN)]
    simpa only [v, Function.comp_def] using h.const_mul (1 / (N : ℝ))
  have hpowW : ∀ r : ℕ, ∀ k', k' ∈ I → Integrable (fun Z : Config N =>
      predictionBStarPow (J0 Z) I r (v Z) k') (productLaw (lawN N) s N) :=
    fun r => m2_integrable_BStarPow (I := I) (J := J0) (v := v)
      hJ0meas Cj0 hCj00 hJ0bd hvInt r
  have hsumInt : ∀ p, p ∈ I → Integrable (fun Z : Config N =>
      ∑ r ∈ Finset.range (n - 1),
        predictionBStarPow (J0 Z) I r (v Z) p)
      (productLaw (lawN N) s N) := by
    intro p hp
    exact integrable_finset_sum' (Finset.range (n - 1))
      (fun r _ => hpowW r p hp)
  have hB1Int := m2_integrable_BStar (I := I) (J := J1)
    (v := fun Z p => ∑ r ∈ Finset.range (n - 1),
      predictionBStarPow (J0 Z) I r (v Z) p)
    hJ1meas Cj1 hCj10 hJ1bd hsumInt hk
  have hpowD := m2_integrable_BStarPow (I := I) (J := J0) (v := v)
    hJ0meas Cj0 hCj00 hJ0bd hvInt (n - 1)
  have hBtInt := m2_integrable_BStar (I := I) (J := J1)
    (v := fun Z p => predictionBStarPow (J0 Z) I (n - 1) (v Z) p)
    hJ1meas Cj1 hCj10 hJ1bd (fun p hp => hpowD p hp) hk
  have hint : Integrable (fun Z : Config N =>
      v Z k +
        predictionBStar (J1 Z) I
          (fun p => ∑ r ∈ Finset.range (n - 1),
            predictionBStarPow (J0 Z) I r (v Z) p) k +
        C0 * predictionBStar (J1 Z) I
          (fun p => predictionBStarPow (J0 Z) I (n - 1) (v Z) p) k)
      (productLaw (lawN N) s N) :=
    ((hvInt k hk).add hB1Int).add (hBtInt.const_mul C0)
  unfold predictionVerrBare
  dsimp only
  exact hint

lemma m3_trpredBare_integrable_gen {lawN : ℕ → ℝ → Phase → ℝ} {lawD : ℝ → Phase → ℝ}
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {flow : IndependentVlasovFlow α T f} {n : ℕ} {s : ℝ} {N : ℕ}
    (hbase : GPack α T f lawN lawD) (hframe : IsVlasovFrame α T f flow.Φ)
    (hrow : IsSignScaleRow row) (hα : IsRieszExponent α) (hα2 : α ≤ 2)
    (hs : s ∈ Set.Icc (0 : ℝ) T) (hN : 1 ≤ N) (i j : Fin N) (hij : i ≠ j)
    (C0 : ℝ) :
    Integrable (fun Z : Config N => trpredBare α f χ row N flow.Φ s n i j Z C0)
      (productLaw (lawN N) s N) := by
  classical
  have hsprof : s ∈ profileTimeInterval T := profileTimeInterval_subset hs
  haveI : IsProbabilityMeasure (vlasovMeasure (lawN N) s) :=
    isProbabilityMeasure_vlasovMeasure_of_base_gen hbase hsprof
  have hKint : Integrable (Function.uncurry (wbpKPair α))
      ((vlasovMeasure (lawN N) s).prod (vlasovMeasure (lawN N) s)) :=
    wbpKPair_pair_integrable_gen hbase hα hα2 hsprof
  have hsrc : Integrable (fun Z : Config N =>
      (1 / (N : ℝ)) * wbpKPair α (Z i) (Z j)) (productLaw (lawN N) s N) := by
    have h := integrable_pair_eval_of_integrable (μ := vlasovMeasure (lawN N) s)
      (measurable_wbpKPair_uncurry α) hKint hij
    rw [productLaw_eq_pi_gen (lawN := lawN)]
    simpa only [Function.comp_def] using h.const_mul (1 / (N : ℝ))
  let Cj0 : ℝ := 65 * (signH row N / (N : ℝ)) *
    (signH row N * (1 + (signB row N) ^ (-3 + (row.d : ℝ))))
  let J0 : Config N → Fin N → Fin N → ℝ := fun Z a b =>
    RieszChaos.ProofsB.S10.predictionJ row N (signB row N) flow.Φ s a b Z
  have hCj00 : 0 ≤ Cj0 :=
    m2_predictionJMatrix_bound_nonneg row hN (signB_pos' row hN) _
  have hJmeas : ∀ a b, Measurable (fun Z : Config N => J0 Z a b) := by
    intro a b
    exact measurable_predictionJMatrix_entry flow s row N hN (signB_pos' row hN) a b
  have hJbd : ∀ a b (Z : Config N), ‖J0 Z a b‖ ≤ Cj0 := by
    intro a b Z
    simpa [J0, Cj0, predictionJMatrix] using
      m2_predictionJMatrix_bound_gen (flow := flow) hframe hrow hN (Or.inl rfl) hs a b Z
  have hterm : ∀ k ∈ predictionIndexSet i j,
      Integrable (fun Z : Config N =>
        RieszChaos.ProofsB.S10.predictionJ row N (signB row N) flow.Φ s i k Z *
          predictionVerrBare α χ row N flow.Φ s n i j Z C0 k)
        (productLaw (lawN N) s N) := by
    intro k hk
    have hV := m3_integrable_predictionVerrBare_gen (α := α) (T := T) (f := f)
      (χ := χ) (row := row) (flow := flow) (n := n) (s := s)
      hbase hframe hrow hα hα2 hs hN i j C0 k hk
    have hprod := hV.bdd_mul (hJmeas i k).aestronglyMeasurable
      (Filter.Eventually.of_forall fun Z => hJbd i k Z)
    refine hprod.congr (Filter.Eventually.of_forall fun Z => ?_)
    ring
  unfold trpredBare
  exact hsrc.add (integrable_finset_sum' _ hterm)

end RieszChaos.ProofsB.S11
