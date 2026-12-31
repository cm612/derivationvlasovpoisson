module

public import RieszChaos.ProofsB.TwoLaw.TwoLawBase
public import RieszChaos.ProofsB.S11.Fields.SoftRegularCore
public import RieszChaos.ProofsB.TwoLaw.S10R0S10RowsR0Aux
public import RieszChaos.ProofsB.TwoLaw.S10R0S10RowsR0Integrable
public import RieszChaos.ProofsB.TwoLaw.S10S10RowWbp
public import RieszChaos.ProofsB.TwoLaw.S10S10RowWbpAux
public import RieszChaos.ProofsB.TwoLaw.S11FieldsSoftSupport
public import RieszChaos.ProofsB.TwoLaw.S3GoodMeasure

/-! Version for two laws of
`RieszChaos.ProofsB.S11.Fields.SoftRegularCore`:
the paths and the field are those of the profile `f`, the particles are sampled
from `lawN N`, and the estimates for one particle hold for a majorant `lawD`. See `TwoLawBase`. -/

set_option autoImplicit false
set_option linter.all false

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped BigOperators Topology ENNReal

open RieszChaos RieszChaos.ProofsB.TwoLaw

namespace RieszChaos.ProofsB.S11

open RieszChaos
open RieszChaos.ProofsB.S10

lemma m2_predictionJMatrix_bound_gen
    {α T : ℝ} {f : ℝ → Phase → ℝ} {row : ScalesRow}
    {flow : IndependentVlasovFlow α T f} {s : ℝ}
    (hframe : IsVlasovFrame α T f flow.Φ) (hrow : IsSignScaleRow row)
    {N : ℕ} (hN : 1 ≤ N) {lval : ℝ} (hlval : IsS2Radius row N lval)
    (hs : s ∈ Set.Icc (0 : ℝ) T) (k p : Fin N) (Z : Config N) :
    ‖predictionJMatrix row N lval flow.Φ s Z k p‖ ≤
      65 * (signH row N / (N : ℝ)) *
        (signH row N * (1 + lval ^ (-3 + (row.d : ℝ)))) := by
  have hnn : 0 ≤ RieszChaos.ProofsB.S10.predictionJ row N lval flow.Φ s k p Z :=
    RieszChaos.ProofsB.S10.predictionJ_nonneg hrow hN hlval flow.Φ s k p Z
  change ‖RieszChaos.ProofsB.S10.predictionJ row N lval flow.Φ s k p Z‖ ≤ _
  rw [Real.norm_eq_abs, abs_of_nonneg hnn]
  exact RieszChaos.ProofsB.S10.predictionJ_le_const_gen hframe hs row hrow hN hlval k p Z

lemma m2_measurable_predictionVerrSoft_gen
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {flow : IndependentVlasovFlow α T f} {n : ℕ} {s : ℝ}
    (hbase : GPath α T f) (hχ : SmoothCutoff χ)
    (hrow : IsSignScaleRow row) {N : ℕ} (hN : 1 ≤ N)
    (hs : s ∈ Set.Icc (0 : ℝ) T) (i j : Fin N) (C0 : ℝ) :
    ∀ k : Fin N, Measurable (fun Z : Config N =>
      predictionVerrSoft α f χ row N flow.Φ s n i j Z C0 k) := by
  classical
  intro k
  let I := predictionIndexSet i j
  let J0 : Config N → Fin N → Fin N → ℝ :=
    fun Z => predictionJMatrix row N (signB row N) flow.Φ s Z
  let J1 : Config N → Fin N → Fin N → ℝ :=
    fun Z => predictionJMatrix row N (signBPrime row N) flow.Φ s Z
  let Wb : Config N → Fin N → ℝ := fun Z p =>
    predictionWNoJ α χ row N (signB row N) i j p Z
  let Wbp : Config N → Fin N → ℝ := fun Z p =>
    predictionWNoJ α χ row N (signBPrime row N) i j p Z
  let D : Config N → Fin N → ℝ := fun Z p =>
    ‖predictionDeltaNoJ α f s N j Z p‖
  have hJ0 : ∀ a b, Measurable (fun Z : Config N => J0 Z a b) := fun a b =>
    measurable_predictionJMatrix_entry flow s row N hN (signB_pos' row hN) a b
  have hJ1 : ∀ a b, Measurable (fun Z : Config N => J1 Z a b) := fun a b =>
    measurable_predictionJMatrix_entry flow s row N hN (signBPrime_pos' row hN) a b
  have hWb : ∀ p : Fin N, Measurable (fun Z : Config N => Wb Z p) := fun p =>
    measurable_predictionWNoJ hχ row N (signB row N) i j p
  have hWbp : ∀ p : Fin N, Measurable (fun Z : Config N => Wbp Z p) := fun p =>
    measurable_predictionWNoJ hχ row N (signBPrime row N) i j p
  have hD : ∀ p : Fin N, Measurable (fun Z : Config N => D Z p) := fun p =>
    m2_measurable_predictionDeltaNoJ_norm_gen hbase hs N j p
  have hpowWb : ∀ r : ℕ, ∀ k : Fin N, Measurable (fun Z : Config N =>
      predictionBStarPow (J0 Z) I r (fun p => Wb Z p) k) := fun r =>
    m2_measurable_BStarPow (I := I) (J := J0) (v := Wb) hJ0 hWb r
  have hsumMeas : ∀ p : Fin N, Measurable (fun Z : Config N =>
      ∑ r ∈ Finset.range (n - 1),
        predictionBStarPow (J0 Z) I r (fun q => Wb Z q) p) := by
    intro p
    exact Finset.measurable_sum _ fun r _ => hpowWb r p
  have hB1 := m2_measurable_BStar (I := I) (J := J1)
    (v := fun Z p => ∑ r ∈ Finset.range (n - 1),
      predictionBStarPow (J0 Z) I r (fun q => Wb Z q) p)
    hJ1 hsumMeas k
  have hpowD := m2_measurable_BStarPow (I := I) (J := J0) (v := D) hJ0 hD (n - 1)
  have hBt := m2_measurable_BStar (I := I) (J := J1)
    (v := fun Z p => predictionBStarPow (J0 Z) I (n - 1) (fun q => D Z q) p)
    hJ1 (fun p => hpowD p) k
  unfold predictionVerrSoft
  dsimp only
  change Measurable (fun Z : Config N =>
    Wbp Z k +
      predictionBStar (J1 Z) I
        (fun p => ∑ r ∈ Finset.range (n - 1),
          predictionBStarPow (J0 Z) I r (fun q => Wb Z q) p) k +
      C0 * predictionBStar (J1 Z) I
        (predictionBStarPow (J0 Z) I (n - 1) (fun q => D Z q)) k)
  have hBtC : Measurable (fun Z : Config N =>
      C0 * predictionBStar (J1 Z) I
        (predictionBStarPow (J0 Z) I (n - 1) (fun q => D Z q)) k) := by
    simpa [mul_comm] using hBt.const_mul C0
  exact ((hWbp k).add hB1).add hBtC

lemma m2_integrable_predictionVerrSoft_gen {lawN : ℕ → ℝ → Phase → ℝ} {lawD : ℝ → Phase → ℝ}
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {flow : IndependentVlasovFlow α T f} {n : ℕ} {s : ℝ}
    (hbase : GPack α T f lawN lawD) (hframe : IsVlasovFrame α T f flow.Φ)
    (hχ : SmoothCutoff χ) (hrow : IsSignScaleRow row)
    (hα : IsRieszExponent α) (hα2 : α ≤ 2)
    (hs : s ∈ Set.Icc (0 : ℝ) T) {N : ℕ} (hN : 1 ≤ N)
    (i j : Fin N) (C0 : ℝ) :
    ∀ k, k ∈ predictionIndexSet i j →
      Integrable (fun Z : Config N =>
        predictionVerrSoft α f χ row N flow.Φ s n i j Z C0 k)
        (productLaw (lawN N) s N) := by
  classical
  intro k hk
  have hsprof : s ∈ profileTimeInterval T := profileTimeInterval_subset hs
  let I := predictionIndexSet i j
  let J0 : Config N → Fin N → Fin N → ℝ :=
    fun Z => predictionJMatrix row N (signB row N) flow.Φ s Z
  let J1 : Config N → Fin N → Fin N → ℝ :=
    fun Z => predictionJMatrix row N (signBPrime row N) flow.Φ s Z
  let Wb : Config N → Fin N → ℝ := fun Z p =>
    predictionWNoJ α χ row N (signB row N) i j p Z
  let Wbp : Config N → Fin N → ℝ := fun Z p =>
    predictionWNoJ α χ row N (signBPrime row N) i j p Z
  let D : Config N → Fin N → ℝ := fun Z p =>
    ‖predictionDeltaNoJ α f s N j Z p‖
  have hJ0meas : ∀ a b, Measurable (fun Z : Config N => J0 Z a b) := fun a b =>
    measurable_predictionJMatrix_entry flow s row N hN (signB_pos' row hN) a b
  have hJ1meas : ∀ a b, Measurable (fun Z : Config N => J1 Z a b) := fun a b =>
    measurable_predictionJMatrix_entry flow s row N hN (signBPrime_pos' row hN) a b
  let Cj0 : ℝ := 65 * (signH row N / (N : ℝ)) *
    (signH row N * (1 + (signB row N) ^ (-3 + (row.d : ℝ))))
  let Cj1 : ℝ := 65 * (signH row N / (N : ℝ)) *
    (signH row N * (1 + (signBPrime row N) ^ (-3 + (row.d : ℝ))))
  have hCj00 : 0 ≤ Cj0 :=
    m2_predictionJMatrix_bound_nonneg row hN (signB_pos' row hN) _
  have hCj10 : 0 ≤ Cj1 :=
    m2_predictionJMatrix_bound_nonneg row hN (signBPrime_pos' row hN) _
  have hJ0bd : ∀ a b (Z : Config N), ‖J0 Z a b‖ ≤ Cj0 := fun a b Z =>
    m2_predictionJMatrix_bound_gen hframe hrow hN (Or.inl rfl) hs a b Z
  have hJ1bd : ∀ a b (Z : Config N), ‖J1 Z a b‖ ≤ Cj1 := fun a b Z =>
    m2_predictionJMatrix_bound_gen hframe hrow hN (Or.inr rfl) hs a b Z
  have hWbInt : ∀ p, p ∈ I → Integrable (fun Z : Config N => Wb Z p) (productLaw (lawN N) s N) := by
    intro p hp
    have hpi : p ≠ i := (mem_predictionIndexSet.mp (by simpa [I] using hp)).1
    exact integrable_predictionWNoJ_productLaw_gen hbase hframe hχ row hrow hα hs hN i j p hpi
  have hWbpInt : ∀ p, p ∈ I → Integrable (fun Z : Config N => Wbp Z p) (productLaw (lawN N) s N) := by
    intro p hp
    exact integrable_wbp_noJ_gen hbase hχ hrow hα hα2 hN i j hsprof
      (by simpa [I] using hp)
  have hDInt : ∀ p, p ∈ I → Integrable (fun Z : Config N => D Z p) (productLaw (lawN N) s N) := by
    intro p hp
    have hpj : p ≠ j := (mem_predictionIndexSet.mp (by simpa [I] using hp)).2
    exact m2_integrable_predictionDeltaNoJ_norm_gen hbase hα hα2 hs N j p hpj
  have hpowWb : ∀ r : ℕ, ∀ k, k ∈ I → Integrable (fun Z : Config N =>
      predictionBStarPow (J0 Z) I r (fun p => Wb Z p) k) (productLaw (lawN N) s N) :=
    fun r => m2_integrable_BStarPow (I := I) (J := J0) (v := Wb)
      hJ0meas Cj0 hCj00 hJ0bd hWbInt r
  have hsumInt : ∀ p, p ∈ I → Integrable (fun Z : Config N =>
      ∑ r ∈ Finset.range (n - 1),
        predictionBStarPow (J0 Z) I r (fun q => Wb Z q) p)
      (productLaw (lawN N) s N) := by
    intro p hp
    exact integrable_finset_sum' (Finset.range (n - 1))
      (fun r _ => hpowWb r p hp)
  have hB1Int := m2_integrable_BStar (I := I) (J := J1)
    (v := fun Z p => ∑ r ∈ Finset.range (n - 1),
      predictionBStarPow (J0 Z) I r (fun q => Wb Z q) p)
    hJ1meas Cj1 hCj10 hJ1bd hsumInt hk
  have hpowD := m2_integrable_BStarPow (I := I) (J := J0) (v := D)
    hJ0meas Cj0 hCj00 hJ0bd hDInt (n - 1)
  have hBtInt := m2_integrable_BStar (I := I) (J := J1)
    (v := fun Z p => predictionBStarPow (J0 Z) I (n - 1) (fun q => D Z q) p)
    hJ1meas Cj1 hCj10 hJ1bd (fun p hp => hpowD p hp) hk
  have hWbpK : Integrable (fun Z : Config N => Wbp Z k) (productLaw (lawN N) s N) :=
    hWbpInt k hk
  have hint : Integrable (fun Z : Config N =>
      Wbp Z k +
        predictionBStar (J1 Z) I
          (fun p => ∑ r ∈ Finset.range (n - 1),
            predictionBStarPow (J0 Z) I r (fun q => Wb Z q) p) k +
        C0 * predictionBStar (J1 Z) I
          (predictionBStarPow (J0 Z) I (n - 1) (fun q => D Z q)) k)
      (productLaw (lawN N) s N) :=
    (hWbpK.add hB1Int).add (hBtInt.const_mul C0)
  unfold predictionVerrSoft
  dsimp only
  change Integrable (fun Z : Config N =>
    Wbp Z k +
      predictionBStar (J1 Z) I
        (fun p => ∑ r ∈ Finset.range (n - 1),
          predictionBStarPow (J0 Z) I r (fun q => Wb Z q) p) k +
      C0 * predictionBStar (J1 Z) I
        (predictionBStarPow (J0 Z) I (n - 1) (fun q => D Z q)) k)
    (productLaw (lawN N) s N)
  exact hint

lemma m2_integrable_sourceRow_gen {lawN : ℕ → ℝ → Phase → ℝ} {lawD : ℝ → Phase → ℝ}
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    (hbase : GPack α T f lawN lawD) (hχ : SmoothCutoff χ) (hrow : IsSignScaleRow row)
    (hα : IsRieszExponent α) (hα2 : α ≤ 2) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T)
    {N : ℕ} (hN : 1 ≤ N) (i j : Fin N) :
    Integrable (fun Z : Config N => sourceRow α χ row N i j Z)
      (productLaw (lawN N) s N) := by
  classical
  have hsprof : s ∈ profileTimeInterval T := profileTimeInterval_subset hs
  have hprob_v : IsProbabilityMeasure (vlasovMeasure (lawN N) s) :=
    isProbabilityMeasure_vlasovMeasure_of_base_gen hbase hsprof
  haveI : IsProbabilityMeasure (vlasovMeasure (lawN N) s) := hprob_v
  have hprob : IsProbabilityMeasure (productLaw (lawN N) s N) := by
    rw [productLaw_eq_pi_gen (lawN := lawN)]
    infer_instance
  haveI : IsProbabilityMeasure (productLaw (lawN N) s N) := hprob
  have hlpos : 0 < signB row N := signB_pos' row hN
  have hlh : signB row N ≤ signH row N := signB_le_signH row hrow hN
  have hQint : Integrable (Function.uncurry (wbpQPair α χ row N (signB row N)))
      ((vlasovMeasure (lawN N) s).prod (vlasovMeasure (lawN N) s)) :=
    wbpQPair_pair_integrable_gen hbase hχ hrow hα hα2 hN hlpos hlh hsprof
  have hQmeas : Measurable (Function.uncurry (wbpQPair α χ row N (signB row N))) :=
    measurable_wbpQPair_uncurry α hχ row N (signB row N)
  have hterm : ∀ k ∈ predictionIndexSet i j,
      Integrable (fun Z : Config N =>
        wbpQPair α χ row N (signB row N) (Z i) (Z k)) (productLaw (lawN N) s N) := by
    intro k hk
    have hik : i ≠ k := (mem_predictionIndexSet.mp hk).1.symm
    have h := integrable_pair_eval_of_integrable (μ := vlasovMeasure (lawN N) s)
      hQmeas hQint hik
    rw [productLaw_eq_pi_gen (lawN := lawN)]
    simpa only using h
  unfold sourceRow
  exact (integrable_finset_sum' _ hterm).const_mul (1 / (N : ℝ))

lemma m2_measurable_softJ_gen
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {flow : IndependentVlasovFlow α T f} {n : ℕ} {s : ℝ}
    (hbase : GPath α T f) (hχ : SmoothCutoff χ)
    (hrow : IsSignScaleRow row) {N : ℕ} (hN : 1 ≤ N)
    (hs : s ∈ Set.Icc (0 : ℝ) T) (i j : Fin N) (C0 : ℝ) :
    Measurable (fun Z : Config N =>
      softJ α f χ row N flow.Φ s n i j Z C0) := by
  unfold softJ
  refine Finset.measurable_sum (predictionIndexSet i j) fun k _ => ?_
  have hJ := measurable_predictionJMatrix_entry flow s row N hN
    (signB_pos' row hN) i k
  have hV := m2_measurable_predictionVerrSoft_gen (α := α) (T := T) (f := f)
    (χ := χ) (row := row) (flow := flow) (n := n) (s := s)
    hbase hχ hrow hN hs i j C0 k
  change Measurable (fun Z : Config N =>
    predictionJMatrix row N (signB row N) flow.Φ s Z i k *
      predictionVerrSoft α f χ row N flow.Φ s n i j Z C0 k)
  exact hJ.mul hV

lemma m2_integrable_softJ_gen {lawN : ℕ → ℝ → Phase → ℝ} {lawD : ℝ → Phase → ℝ}
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {flow : IndependentVlasovFlow α T f} {n : ℕ} {s : ℝ}
    (hbase : GPack α T f lawN lawD) (hframe : IsVlasovFrame α T f flow.Φ)
    (hχ : SmoothCutoff χ) (hrow : IsSignScaleRow row)
    (hα : IsRieszExponent α) (hα2 : α ≤ 2)
    (hs : s ∈ Set.Icc (0 : ℝ) T) {N : ℕ} (hN : 1 ≤ N)
    (i j : Fin N) (C0 : ℝ) :
    Integrable (fun Z : Config N =>
      softJ α f χ row N flow.Φ s n i j Z C0) (productLaw (lawN N) s N) := by
  classical
  unfold softJ
  refine integrable_finset_sum' (predictionIndexSet i j) fun k hk => ?_
  let Cj : ℝ := 65 * (signH row N / (N : ℝ)) *
    (signH row N * (1 + (signB row N) ^ (-3 + (row.d : ℝ))))
  have hCj0 : 0 ≤ Cj :=
    m2_predictionJMatrix_bound_nonneg row hN (signB_pos' row hN) _
  have hJmeas : Measurable (fun Z : Config N =>
      predictionJMatrix row N (signB row N) flow.Φ s Z i k) :=
    measurable_predictionJMatrix_entry flow s row N hN (signB_pos' row hN) i k
  have hJbd : ∀ Z : Config N,
      ‖predictionJMatrix row N (signB row N) flow.Φ s Z i k‖ ≤ Cj := fun Z =>
    m2_predictionJMatrix_bound_gen hframe hrow hN (Or.inl rfl) hs i k Z
  have hVint := m2_integrable_predictionVerrSoft_gen (α := α) (T := T) (f := f)
    (χ := χ) (row := row) (flow := flow) (n := n) (s := s)
    hbase hframe hχ hrow hα hα2 hs hN i j C0 k hk
  have hprod := hVint.bdd_mul hJmeas.aestronglyMeasurable
    (Eventually.of_forall fun Z => hJbd Z)
  change Integrable (fun Z : Config N =>
    predictionJMatrix row N (signB row N) flow.Φ s Z i k *
      predictionVerrSoft α f χ row N flow.Φ s n i j Z C0 k)
    (productLaw (lawN N) s N)
  refine hprod.congr (Eventually.of_forall fun Z => ?_)
  ring

lemma m2_trpredSoft_measurable_gen
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {flow : IndependentVlasovFlow α T f} {n : ℕ} {s : ℝ}
    (hbase : GPath α T f) (hχ : SmoothCutoff χ)
    (hrow : IsSignScaleRow row) {N : ℕ} (hN : 1 ≤ N)
    (hs : s ∈ Set.Icc (0 : ℝ) T) (i j : Fin N) (C0 : ℝ) :
    Measurable (fun Z : Config N =>
      trpredSoft α f χ row N flow.Φ s n i j Z C0) := by
  have hEq : (fun Z : Config N => trpredSoft α f χ row N flow.Φ s n i j Z C0) =
      fun Z => sourceRow α χ row N i j Z +
        softJ α f χ row N flow.Φ s n i j Z C0 := by
    funext Z
    exact trpredSoft_eq_sourceRow_add_softJ α f χ row N flow.Φ s n i j Z C0
  rw [hEq]
  exact (m2_sourceRow_measurable α hχ row N i j).add
    (m2_measurable_softJ_gen hbase hχ hrow hN hs i j C0)

lemma m2_trpredSoft_integrable_gen {lawN : ℕ → ℝ → Phase → ℝ} {lawD : ℝ → Phase → ℝ}
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {flow : IndependentVlasovFlow α T f} {n : ℕ} {s : ℝ}
    (hbase : GPack α T f lawN lawD) (hframe : IsVlasovFrame α T f flow.Φ)
    (hχ : SmoothCutoff χ) (hrow : IsSignScaleRow row)
    (hα : IsRieszExponent α) (hα2 : α ≤ 2)
    (hs : s ∈ Set.Icc (0 : ℝ) T) {N : ℕ} (hN : 1 ≤ N)
    (i j : Fin N) (C0 : ℝ) :
    Integrable (fun Z : Config N =>
      trpredSoft α f χ row N flow.Φ s n i j Z C0) (productLaw (lawN N) s N) := by
  have hEq : (fun Z : Config N => trpredSoft α f χ row N flow.Φ s n i j Z C0) =
      fun Z => sourceRow α χ row N i j Z +
        softJ α f χ row N flow.Φ s n i j Z C0 := by
    funext Z
    exact trpredSoft_eq_sourceRow_add_softJ α f χ row N flow.Φ s n i j Z C0
  rw [hEq]
  exact (m2_integrable_sourceRow_gen hbase hχ hrow hα hα2 hs hN i j).add
    (m2_integrable_softJ_gen hbase hframe hχ hrow hα hα2 hs hN i j C0)

end RieszChaos.ProofsB.S11
