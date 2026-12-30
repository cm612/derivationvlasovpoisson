module

public import RieszChaos.ProofsB.S11.Fields.SoftInvariance
public import RieszChaos.ProofsB.S11Inputs

/-!
# m2 support for `soft_regular`: the propagated soft vector and `softJ`
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped BigOperators Topology ENNReal

namespace RieszChaos.ProofsB.S11

open RieszChaos
open RieszChaos.ProofsB.S10

/-! ## Entrywise bounds for `predictionJMatrix` -/

lemma m2_predictionJMatrix_bound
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
  exact RieszChaos.ProofsB.S10.predictionJ_le_const hframe hs row hrow hN hlval k p Z

lemma m2_predictionJMatrix_bound_nonneg (row : ScalesRow) {N : ℕ} (hN : 1 ≤ N)
    {lval : ℝ} (hl : 0 < lval) (d : ℝ) :
    0 ≤ 65 * (signH row N / (N : ℝ)) *
        (signH row N * (1 + lval ^ (-3 + d))) := by
  have hh0 : 0 ≤ signH row N := (signH_pos'' row hN).le
  have hdiv : 0 ≤ signH row N / (N : ℝ) :=
    div_nonneg hh0 (Nat.cast_nonneg N)
  have hpow : 0 ≤ lval ^ (-3 + d) := Real.rpow_nonneg hl.le _
  positivity

/-! ## Measurability of `predictionVerrSoft` -/

lemma m2_measurable_predictionVerrSoft
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {flow : IndependentVlasovFlow α T f} {n : ℕ} {s : ℝ}
    (hbase : BaseProfile α T f) (hχ : SmoothCutoff χ)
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
    m2_measurable_predictionDeltaNoJ_norm hbase hs N j p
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

/-! ## Integrability of `predictionVerrSoft` -/

lemma m2_integrable_predictionVerrSoft
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {flow : IndependentVlasovFlow α T f} {n : ℕ} {s : ℝ}
    (hbase : BaseProfile α T f) (hframe : IsVlasovFrame α T f flow.Φ)
    (hχ : SmoothCutoff χ) (hrow : IsSignScaleRow row)
    (hα : IsRieszExponent α) (hα2 : α ≤ 2)
    (hs : s ∈ Set.Icc (0 : ℝ) T) {N : ℕ} (hN : 1 ≤ N)
    (i j : Fin N) (C0 : ℝ) :
    ∀ k, k ∈ predictionIndexSet i j →
      Integrable (fun Z : Config N =>
        predictionVerrSoft α f χ row N flow.Φ s n i j Z C0 k)
        (productLaw f s N) := by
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
    m2_predictionJMatrix_bound hframe hrow hN (Or.inl rfl) hs a b Z
  have hJ1bd : ∀ a b (Z : Config N), ‖J1 Z a b‖ ≤ Cj1 := fun a b Z =>
    m2_predictionJMatrix_bound hframe hrow hN (Or.inr rfl) hs a b Z
  have hWbInt : ∀ p, p ∈ I → Integrable (fun Z : Config N => Wb Z p) (productLaw f s N) := by
    intro p hp
    have hpi : p ≠ i := (mem_predictionIndexSet.mp (by simpa [I] using hp)).1
    exact integrable_predictionWNoJ_productLaw hbase hframe hχ row hrow hα hs hN i j p hpi
  have hWbpInt : ∀ p, p ∈ I → Integrable (fun Z : Config N => Wbp Z p) (productLaw f s N) := by
    intro p hp
    exact integrable_wbp_noJ hbase hχ hrow hα hα2 hN i j hsprof
      (by simpa [I] using hp)
  have hDInt : ∀ p, p ∈ I → Integrable (fun Z : Config N => D Z p) (productLaw f s N) := by
    intro p hp
    have hpj : p ≠ j := (mem_predictionIndexSet.mp (by simpa [I] using hp)).2
    exact m2_integrable_predictionDeltaNoJ_norm hbase hα hα2 hs N j p hpj
  have hpowWb : ∀ r : ℕ, ∀ k, k ∈ I → Integrable (fun Z : Config N =>
      predictionBStarPow (J0 Z) I r (fun p => Wb Z p) k) (productLaw f s N) :=
    fun r => m2_integrable_BStarPow (I := I) (J := J0) (v := Wb)
      hJ0meas Cj0 hCj00 hJ0bd hWbInt r
  have hsumInt : ∀ p, p ∈ I → Integrable (fun Z : Config N =>
      ∑ r ∈ Finset.range (n - 1),
        predictionBStarPow (J0 Z) I r (fun q => Wb Z q) p)
      (productLaw f s N) := by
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
  have hWbpK : Integrable (fun Z : Config N => Wbp Z k) (productLaw f s N) :=
    hWbpInt k hk
  have hint : Integrable (fun Z : Config N =>
      Wbp Z k +
        predictionBStar (J1 Z) I
          (fun p => ∑ r ∈ Finset.range (n - 1),
            predictionBStarPow (J0 Z) I r (fun q => Wb Z q) p) k +
        C0 * predictionBStar (J1 Z) I
          (predictionBStarPow (J0 Z) I (n - 1) (fun q => D Z q)) k)
      (productLaw f s N) :=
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
    (productLaw f s N)
  exact hint

/-! ## `sourceRow` regularity -/

lemma m2_sourceRow_nonneg (α : ℝ) (χ : ℝ → ℝ) (row : ScalesRow) {N : ℕ}
    (hN : 1 ≤ N) (i j : Fin N) (Z : Config N) :
    0 ≤ sourceRow α χ row N i j Z := by
  unfold sourceRow wbpQPair
  have hNpos : (0 : ℝ) ≤ 1 / (N : ℝ) := by positivity
  exact mul_nonneg hNpos (Finset.sum_nonneg fun k _ => norm_nonneg _)

lemma m2_sourceRow_measurable (α : ℝ) {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    (row : ScalesRow) (N : ℕ) (i j : Fin N) :
    Measurable (fun Z : Config N => sourceRow α χ row N i j Z) := by
  unfold sourceRow
  refine measurable_const.mul (Finset.measurable_sum (predictionIndexSet i j) fun k _ => ?_)
  let F : Phase × Phase → ℝ := Function.uncurry (wbpQPair α χ row N (signB row N))
  have hF : Measurable F := measurable_wbpQPair_uncurry α hχ row N (signB row N)
  have hpair : Measurable (fun Z : Config N => (Z i, Z k)) :=
    (measurable_pi_apply i).prodMk (measurable_pi_apply k)
  have hFk : Measurable (fun Z : Config N => F (Z i, Z k)) := hF.comp hpair
  convert hFk using 1
  rfl

lemma m2_sourceRow_update_of_ne {α : ℝ} {χ : ℝ → ℝ} {row : ScalesRow} {N : ℕ}
    {i j : Fin N} (hij : i ≠ j) (W : Config N) (z : Phase) :
    sourceRow α χ row N i j (Function.update W j z) =
      sourceRow α χ row N i j W := by
  unfold sourceRow
  rw [Function.update_of_ne hij]
  congr 1
  refine Finset.sum_congr rfl fun k hk => ?_
  have hkj : k ≠ j := (mem_predictionIndexSet.mp hk).2
  rw [Function.update_of_ne hkj]

lemma m2_integrable_sourceRow
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    (hbase : BaseProfile α T f) (hχ : SmoothCutoff χ) (hrow : IsSignScaleRow row)
    (hα : IsRieszExponent α) (hα2 : α ≤ 2) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T)
    {N : ℕ} (hN : 1 ≤ N) (i j : Fin N) :
    Integrable (fun Z : Config N => sourceRow α χ row N i j Z)
      (productLaw f s N) := by
  classical
  have hsprof : s ∈ profileTimeInterval T := profileTimeInterval_subset hs
  have hprob_v : IsProbabilityMeasure (vlasovMeasure f s) :=
    isProbabilityMeasure_vlasovMeasure_of_base hbase hsprof
  haveI : IsProbabilityMeasure (vlasovMeasure f s) := hprob_v
  have hprob : IsProbabilityMeasure (productLaw f s N) := by
    rw [productLaw_eq_pi]
    infer_instance
  haveI : IsProbabilityMeasure (productLaw f s N) := hprob
  have hlpos : 0 < signB row N := signB_pos' row hN
  have hlh : signB row N ≤ signH row N := signB_le_signH row hrow hN
  have hQint : Integrable (Function.uncurry (wbpQPair α χ row N (signB row N)))
      ((vlasovMeasure f s).prod (vlasovMeasure f s)) :=
    wbpQPair_pair_integrable hbase hχ hrow hα hα2 hN hlpos hlh hsprof
  have hQmeas : Measurable (Function.uncurry (wbpQPair α χ row N (signB row N))) :=
    measurable_wbpQPair_uncurry α hχ row N (signB row N)
  have hterm : ∀ k ∈ predictionIndexSet i j,
      Integrable (fun Z : Config N =>
        wbpQPair α χ row N (signB row N) (Z i) (Z k)) (productLaw f s N) := by
    intro k hk
    have hik : i ≠ k := (mem_predictionIndexSet.mp hk).1.symm
    have h := integrable_pair_eval_of_integrable (μ := vlasovMeasure f s)
      hQmeas hQint hik
    rw [productLaw_eq_pi]
    simpa only using h
  unfold sourceRow
  exact (integrable_finset_sum' _ hterm).const_mul (1 / (N : ℝ))

/-! ## `softJ` and `trpredSoft` regularity -/

lemma m2_measurable_softJ
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {flow : IndependentVlasovFlow α T f} {n : ℕ} {s : ℝ}
    (hbase : BaseProfile α T f) (hχ : SmoothCutoff χ)
    (hrow : IsSignScaleRow row) {N : ℕ} (hN : 1 ≤ N)
    (hs : s ∈ Set.Icc (0 : ℝ) T) (i j : Fin N) (C0 : ℝ) :
    Measurable (fun Z : Config N =>
      softJ α f χ row N flow.Φ s n i j Z C0) := by
  unfold softJ
  refine Finset.measurable_sum (predictionIndexSet i j) fun k _ => ?_
  have hJ := measurable_predictionJMatrix_entry flow s row N hN
    (signB_pos' row hN) i k
  have hV := m2_measurable_predictionVerrSoft (α := α) (T := T) (f := f)
    (χ := χ) (row := row) (flow := flow) (n := n) (s := s)
    hbase hχ hrow hN hs i j C0 k
  change Measurable (fun Z : Config N =>
    predictionJMatrix row N (signB row N) flow.Φ s Z i k *
      predictionVerrSoft α f χ row N flow.Φ s n i j Z C0 k)
  exact hJ.mul hV

lemma m2_integrable_softJ
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {flow : IndependentVlasovFlow α T f} {n : ℕ} {s : ℝ}
    (hbase : BaseProfile α T f) (hframe : IsVlasovFrame α T f flow.Φ)
    (hχ : SmoothCutoff χ) (hrow : IsSignScaleRow row)
    (hα : IsRieszExponent α) (hα2 : α ≤ 2)
    (hs : s ∈ Set.Icc (0 : ℝ) T) {N : ℕ} (hN : 1 ≤ N)
    (i j : Fin N) (C0 : ℝ) :
    Integrable (fun Z : Config N =>
      softJ α f χ row N flow.Φ s n i j Z C0) (productLaw f s N) := by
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
    m2_predictionJMatrix_bound hframe hrow hN (Or.inl rfl) hs i k Z
  have hVint := m2_integrable_predictionVerrSoft (α := α) (T := T) (f := f)
    (χ := χ) (row := row) (flow := flow) (n := n) (s := s)
    hbase hframe hχ hrow hα hα2 hs hN i j C0 k hk
  have hprod := hVint.bdd_mul hJmeas.aestronglyMeasurable
    (Eventually.of_forall fun Z => hJbd Z)
  change Integrable (fun Z : Config N =>
    predictionJMatrix row N (signB row N) flow.Φ s Z i k *
      predictionVerrSoft α f χ row N flow.Φ s n i j Z C0 k)
    (productLaw f s N)
  refine hprod.congr (Eventually.of_forall fun Z => ?_)
  ring

lemma m2_softJ_nonneg
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {flow : IndependentVlasovFlow α T f} {n : ℕ} {s : ℝ} {N : ℕ}
    {i j : Fin N} {Z : Config N} {C0 : ℝ}
    (hrow : IsSignScaleRow row) (hN : 1 ≤ N) (hC0 : 0 ≤ C0) :
    0 ≤ softJ α f χ row N flow.Φ s n i j Z C0 := by
  unfold softJ
  refine Finset.sum_nonneg fun k hk => ?_
  refine mul_nonneg ?_ ?_
  · exact RieszChaos.ProofsB.S10.predictionJ_nonneg hrow hN (Or.inl rfl)
      flow.Φ s i k Z
  · exact m2_predictionVerrSoft_nonneg (χ := χ) (row := row) (flow := flow)
      (s := s) (n := n) hrow hN hC0 k hk

lemma m2_softJ_update_of_ne
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {flow : IndependentVlasovFlow α T f} {n : ℕ} {s : ℝ} {N : ℕ}
    {i j : Fin N} (hij : i ≠ j) (W : Config N) (z : Phase) (C0 : ℝ) :
    softJ α f χ row N flow.Φ s n i j (Function.update W j z) C0 =
      softJ α f χ row N flow.Φ s n i j W C0 := by
  unfold softJ
  refine Finset.sum_congr rfl fun k hk => ?_
  have hkj : k ≠ j := (mem_predictionIndexSet.mp hk).2
  have hJ : RieszChaos.ProofsB.S10.predictionJ row N (signB row N) flow.Φ s i k
        (Function.update W j z) =
      RieszChaos.ProofsB.S10.predictionJ row N (signB row N) flow.Φ s i k W :=
    m2_predictionJMatrix_update_of_ne row (signB row N) flow.Φ s j W z hij hkj
  have hV := m2_predictionVerrSoft_update_of_ne (χ := χ) (row := row)
    (flow := flow) (n := n) (s := s) hij W z (C0 := C0) k hk
  rw [hJ, hV]

lemma m2_trpredSoft_measurable
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {flow : IndependentVlasovFlow α T f} {n : ℕ} {s : ℝ}
    (hbase : BaseProfile α T f) (hχ : SmoothCutoff χ)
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
    (m2_measurable_softJ hbase hχ hrow hN hs i j C0)

lemma m2_trpredSoft_nonneg
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {flow : IndependentVlasovFlow α T f} {n : ℕ} {s : ℝ} {N : ℕ}
    {i j : Fin N} {Z : Config N} {C0 : ℝ}
    (hrow : IsSignScaleRow row) (hN : 1 ≤ N) (hC0 : 0 ≤ C0) :
    0 ≤ trpredSoft α f χ row N flow.Φ s n i j Z C0 := by
  rw [trpredSoft_eq_sourceRow_add_softJ]
  exact add_nonneg (m2_sourceRow_nonneg α χ row hN i j Z)
    (m2_softJ_nonneg (flow := flow) (n := n) (Z := Z) hrow hN hC0)

lemma m2_trpredSoft_integrable
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {flow : IndependentVlasovFlow α T f} {n : ℕ} {s : ℝ}
    (hbase : BaseProfile α T f) (hframe : IsVlasovFrame α T f flow.Φ)
    (hχ : SmoothCutoff χ) (hrow : IsSignScaleRow row)
    (hα : IsRieszExponent α) (hα2 : α ≤ 2)
    (hs : s ∈ Set.Icc (0 : ℝ) T) {N : ℕ} (hN : 1 ≤ N)
    (i j : Fin N) (C0 : ℝ) :
    Integrable (fun Z : Config N =>
      trpredSoft α f χ row N flow.Φ s n i j Z C0) (productLaw f s N) := by
  have hEq : (fun Z : Config N => trpredSoft α f χ row N flow.Φ s n i j Z C0) =
      fun Z => sourceRow α χ row N i j Z +
        softJ α f χ row N flow.Φ s n i j Z C0 := by
    funext Z
    exact trpredSoft_eq_sourceRow_add_softJ α f χ row N flow.Φ s n i j Z C0
  rw [hEq]
  exact (m2_integrable_sourceRow hbase hχ hrow hα hα2 hs hN i j).add
    (m2_integrable_softJ hbase hframe hχ hrow hα hα2 hs hN i j C0)

lemma m2_trpredSoft_update_of_ne
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {flow : IndependentVlasovFlow α T f} {n : ℕ} {s : ℝ} {N : ℕ}
    {i j : Fin N} (hij : i ≠ j) (W : Config N) (z : Phase) (C0 : ℝ) :
    trpredSoft α f χ row N flow.Φ s n i j (Function.update W j z) C0 =
      trpredSoft α f χ row N flow.Φ s n i j W C0 := by
  rw [trpredSoft_eq_sourceRow_add_softJ, trpredSoft_eq_sourceRow_add_softJ,
    m2_sourceRow_update_of_ne hij W z, m2_softJ_update_of_ne hij W z C0]

end RieszChaos.ProofsB.S11
