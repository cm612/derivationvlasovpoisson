module

public import RieszChaos.ProofsB.TwoLaw.TwoLawBase
public import RieszChaos.ProofsB.S11.M2.M2RowBgAux
public import RieszChaos.ProofsB.TwoLaw.S10R0S10RowsR0Integrable
public import RieszChaos.ProofsB.TwoLaw.S10S10RowWbp
public import RieszChaos.ProofsB.TwoLaw.S11FieldsSoftRegularCore
public import RieszChaos.ProofsB.TwoLaw.S11FieldsTinySupport
public import RieszChaos.ProofsB.TwoLaw.S11M2M2BareInt
public import RieszChaos.ProofsB.TwoLaw.S11M2M2CoordReg
public import RieszChaos.ProofsB.TwoLaw.S11M2M2Fiber
public import RieszChaos.ProofsB.TwoLaw.S3GoodMeasure

/-! Version for two laws of
`RieszChaos.ProofsB.S11.M2.M2RowBgAux`:
the paths and the field are those of the profile `f`, the particles are sampled
from `lawN N`, and the estimates for one particle hold for a majorant `lawD`. See `TwoLawBase`. -/

set_option autoImplicit false
set_option linter.all false

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped BigOperators Topology ENNReal

open RieszChaos RieszChaos.ProofsB.TwoLaw

namespace RieszChaos.ProofsB.S11.M2

open RieszChaos
open RieszChaos.ProofsB.S10

lemma m2_integrable_predictionVerrNoJ_gen {lawN : ℕ → ℝ → Phase → ℝ} {lawD : ℝ → Phase → ℝ}
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {flow : IndependentVlasovFlow α T f} {n : ℕ} {s : ℝ}
    (hbase : GPack α T f lawN lawD) (hframe : IsVlasovFrame α T f flow.Φ)
    (hχ : SmoothCutoff χ) (hrow : IsSignScaleRow row)
    (hα : IsRieszExponent α) (hα2 : α ≤ 2)
    (hs : s ∈ Set.Icc (0 : ℝ) T) {N : ℕ} (hN : 1 ≤ N)
    (i j : Fin N) (C0 : ℝ) :
    ∀ k, k ∈ predictionIndexSet i j →
      Integrable (fun Z : Config N =>
        predictionVerrNoJ α f χ row N flow.Φ s n i j Z C0 k)
        (productLaw (lawN N) s N) := by
  classical
  intro k hk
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
    ‖predictionDelta α f s N Z p‖
  have hJ0 : ∀ a b, Measurable (fun Z : Config N => J0 Z a b) := fun a b =>
    measurable_predictionJMatrix_entry flow s row N hN (signB_pos' row hN) a b
  have hJ1 : ∀ a b, Measurable (fun Z : Config N => J1 Z a b) := fun a b =>
    measurable_predictionJMatrix_entry flow s row N hN (signBPrime_pos' row hN) a b
  let Cj0 : ℝ := 65 * (signH row N / (N : ℝ)) *
    (signH row N * (1 + (signB row N) ^ (-3 + (row.d : ℝ))))
  let Cj1 : ℝ := 65 * (signH row N / (N : ℝ)) *
    (signH row N * (1 + (signBPrime row N) ^ (-3 + (row.d : ℝ))))
  have hCj00 : 0 ≤ Cj0 := m2CJ_nonneg' row hN (signB_pos' row hN)
  have hCj10 : 0 ≤ Cj1 := m2CJ_nonneg' row hN (signBPrime_pos' row hN)
  have hJ0bd : ∀ a b (Z : Config N), ‖J0 Z a b‖ ≤ Cj0 := fun a b Z =>
    RieszChaos.ProofsB.S11.m2_predictionJMatrix_bound_gen (flow := flow) (s := s)
      hframe hrow hN (Or.inl rfl) hs a b Z
  have hJ1bd : ∀ a b (Z : Config N), ‖J1 Z a b‖ ≤ Cj1 := fun a b Z =>
    RieszChaos.ProofsB.S11.m2_predictionJMatrix_bound_gen (flow := flow) (s := s)
      hframe hrow hN (Or.inr rfl) hs a b Z
  have hWbInt : ∀ p, p ∈ I → Integrable (fun Z : Config N => Wb Z p)
      (productLaw (lawN N) s N) := by
    intro p hp
    have hpI : p ∈ predictionIndexSet i j := by simpa [I] using hp
    have hpi : p ≠ i := (mem_predictionIndexSet.mp hpI).1
    exact integrable_predictionWNoJ_productLaw_gen hbase hframe hχ row hrow hα
      hs hN i j p hpi
  have hWbpInt : ∀ p, p ∈ I → Integrable (fun Z : Config N => Wbp Z p)
      (productLaw (lawN N) s N) := by
    intro p hp
    have hpI : p ∈ predictionIndexSet i j := by simpa [I] using hp
    have hsprof : s ∈ profileTimeInterval T := profileTimeInterval_subset hs
    exact integrable_wbp_noJ_gen (α := α) (T := T) (f := f)
      hbase hχ (row := row) hrow hα hα2 hN i j hsprof hpI
  have hDInt : ∀ p, p ∈ I → Integrable (fun Z : Config N => D Z p)
      (productLaw (lawN N) s N) := by
    intro p _
    have hsprof : s ∈ profileTimeInterval T := profileTimeInterval_subset hs
    obtain ⟨CΔ, hCΔ0, hΔunif⟩ := m2_predictionDelta_L1_uniform_gen hbase hα hα2
    exact (hΔunif s hsprof N p hs).1
  have hpowWb : ∀ r : ℕ, ∀ q, q ∈ I → Integrable (fun Z : Config N =>
      predictionBStarPow (J0 Z) I r (Wb Z) q) (productLaw (lawN N) s N) :=
    fun r => m2_integrable_BStarPow (I := I) (J := J0) (v := Wb)
      hJ0 Cj0 hCj00 hJ0bd hWbInt r
  have hsumInt : ∀ p, p ∈ I → Integrable (fun Z : Config N =>
      ∑ r ∈ Finset.range (n - 1),
        predictionBStarPow (J0 Z) I r (Wb Z) p)
      (productLaw (lawN N) s N) := by
    intro p hp
    exact integrable_finset_sum' (Finset.range (n - 1))
      (fun r _ => hpowWb r p hp)
  have hB1Int := m2_integrable_BStar (I := I) (J := J1)
    (v := fun Z p => ∑ r ∈ Finset.range (n - 1),
      predictionBStarPow (J0 Z) I r (Wb Z) p)
    hJ1 Cj1 hCj10 hJ1bd hsumInt hk
  have hpowD := m2_integrable_BStarPow (I := I) (J := J0) (v := D)
    hJ0 Cj0 hCj00 hJ0bd hDInt (n - 1)
  have hBtInt := m2_integrable_BStar (I := I) (J := J1)
    (v := fun Z p => predictionBStarPow (J0 Z) I (n - 1) (D Z) p)
    hJ1 Cj1 hCj10 hJ1bd (fun p hp => hpowD p hp) hk
  have hWbpK : Integrable (fun Z : Config N => Wbp Z k) (productLaw (lawN N) s N) :=
    hWbpInt k hk
  have hint : Integrable (fun Z : Config N =>
      Wbp Z k +
        predictionBStar (J1 Z) I
          (fun p => ∑ r ∈ Finset.range (n - 1),
            predictionBStarPow (J0 Z) I r (Wb Z) p) k +
        C0 * predictionBStar (J1 Z) I
          (predictionBStarPow (J0 Z) I (n - 1) (D Z)) k)
      (productLaw (lawN N) s N) :=
    (hWbpK.add hB1Int).add (hBtInt.const_mul C0)
  have hEqfun : (fun Z : Config N =>
        predictionVerrNoJ α f χ row N flow.Φ s n i j Z C0 k) =
      fun Z : Config N =>
        Wbp Z k +
          predictionBStar (J1 Z) I
            (fun p => ∑ r ∈ Finset.range (n - 1),
              predictionBStarPow (J0 Z) I r (Wb Z) p) k +
          C0 * predictionBStar (J1 Z) I
            (predictionBStarPow (J0 Z) I (n - 1) (D Z)) k := rfl
  rw [hEqfun]
  exact hint

lemma m2_integrable_rowMean_VerrNoJ_gen {lawN : ℕ → ℝ → Phase → ℝ} {lawD : ℝ → Phase → ℝ}
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {flow : IndependentVlasovFlow α T f} {n : ℕ} {s : ℝ}
    (hbase : GPack α T f lawN lawD) (hframe : IsVlasovFrame α T f flow.Φ)
    (hχ : SmoothCutoff χ) (hrow : IsSignScaleRow row)
    (hα : IsRieszExponent α) (hα2 : α ≤ 2)
    (hs : s ∈ Set.Icc (0 : ℝ) T) {N : ℕ} (hN : 1 ≤ N)
    (i j : Fin N) (C0 : ℝ) :
    Integrable (fun Z : Config N =>
      predictionRowMean (predictionIndexSet i j)
        (fun k => predictionVerrNoJ α f χ row N flow.Φ s n i j Z C0 k))
      (productLaw (lawN N) s N) := by
  classical
  have hint : ∀ k ∈ predictionIndexSet i j, Integrable (fun Z : Config N =>
      predictionVerrNoJ α f χ row N flow.Φ s n i j Z C0 k)
      (productLaw (lawN N) s N) :=
    m2_integrable_predictionVerrNoJ_gen hbase hframe hχ hrow hα hα2 hs hN i j C0
  have hsum : Integrable (fun Z : Config N =>
      ∑ k ∈ predictionIndexSet i j,
        predictionVerrNoJ α f χ row N flow.Φ s n i j Z C0 k)
      (productLaw (lawN N) s N) :=
    integrable_finset_sum' (predictionIndexSet i j) hint
  have heq : (fun Z : Config N =>
      predictionRowMean (predictionIndexSet i j)
        (fun k => predictionVerrNoJ α f χ row N flow.Φ s n i j Z C0 k)) =
      fun Z : Config N =>
        (1 / (N : ℝ)) * ∑ k ∈ predictionIndexSet i j,
          predictionVerrNoJ α f χ row N flow.Φ s n i j Z C0 k := rfl
  rw [heq]
  exact hsum.const_mul _

lemma m2_integrable_weighted_noIJ_gen {lawN : ℕ → ℝ → Phase → ℝ} {lawD : ℝ → Phase → ℝ}
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {flow : IndependentVlasovFlow α T f} {n : ℕ} {s : ℝ}
    (hbase : GPack α T f lawN lawD) (hframe : IsVlasovFrame α T f flow.Φ)
    (hχ : SmoothCutoff χ) (hrow : IsSignScaleRow row)
    (hα : IsRieszExponent α) (hα2 : α ≤ 2)
    (hs : s ∈ Set.Icc (0 : ℝ) T) {N : ℕ} (hN : 1 ≤ N)
    (i j : Fin N) (C0 : ℝ) (hij : i ≠ j) :
    Integrable (fun Z : Config N =>
      ∑ k ∈ predictionIndexSet i j,
        RieszChaos.ProofsB.S10.predictionJ row N (signB row N) flow.Φ s i k Z *
          m2VerrNoIJ α f χ row N flow.Φ s n i j Z C0 k)
      (productLaw (lawN N) s N) := by
  classical
  refine integrable_finset_sum' (predictionIndexSet i j) fun k hk => ?_
  have hV := m2VerrNoIJ_integrable_gen (n := n) hbase hframe hχ hrow
    hα hα2 hs hN i j C0 hij k hk
  have hJmeas : Measurable (fun Z : Config N =>
      RieszChaos.ProofsB.S10.predictionJ row N (signB row N) flow.Φ s i k Z) := by
    have := measurable_predictionJMatrix_entry flow s row N hN (signB_pos' row hN) i k
    simpa [predictionJMatrix] using this
  have hJbd : ∀ Z : Config N, ‖RieszChaos.ProofsB.S10.predictionJ row N
      (signB row N) flow.Φ s i k Z‖ ≤
      65 * (signH row N / (N : ℝ)) *
        (signH row N * (1 + (signB row N) ^ (-3 + (row.d : ℝ)))) := by
    intro Z
    have hbd := RieszChaos.ProofsB.S11.m2_predictionJMatrix_bound_gen (flow := flow)
      (s := s) hframe hrow hN (Or.inl rfl) hs i k Z
    have hnn := RieszChaos.ProofsB.S10.predictionJ_nonneg hrow hN (Or.inl rfl)
      flow.Φ s i k Z
    have habs : |RieszChaos.ProofsB.S10.predictionJ row N (signB row N)
        flow.Φ s i k Z| ≤ 65 * (signH row N / (N : ℝ)) *
          (signH row N * (1 + (signB row N) ^ (-3 + (row.d : ℝ)))) := by
      simpa [predictionJMatrix] using hbd
    simpa [Real.norm_eq_abs, abs_of_nonneg hnn] using habs
  have hprod := hV.bdd_mul hJmeas.aestronglyMeasurable (Eventually.of_forall hJbd)
  refine hprod.congr (Eventually.of_forall fun Z => ?_)
  ring

lemma m2_integrable_iForce_gen {lawN : ℕ → ℝ → Phase → ℝ} {lawD : ℝ → Phase → ℝ}
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {flow : IndependentVlasovFlow α T f} {n : ℕ} {s : ℝ}
    (hbase : GPack α T f lawN lawD) (hframe : IsVlasovFrame α T f flow.Φ)
    (hχ : SmoothCutoff χ) (hrow : IsSignScaleRow row)
    (hα : IsRieszExponent α) (hd : (row.d : ℝ) ≤ 2 - α) (hα2 : α ≤ 2)
    (hs : s ∈ Set.Icc (0 : ℝ) T) {N : ℕ} (hN : 1 ≤ N)
    (i j : Fin N) (C0 : ℝ) (hC0 : 0 ≤ C0) :
    Integrable (fun Z : Config N =>
      ∑ k ∈ predictionIndexSet i j,
        RieszChaos.ProofsB.S10.predictionJ row N (signB row N) flow.Φ s i k Z *
          bareLin row N flow.Φ s n i j Z C0 (m2ForceVI α N i Z) k)
      (productLaw (lawN N) s N) := by
  classical
  have hsprof : s ∈ profileTimeInterval T := profileTimeInterval_subset hs
  haveI : IsProbabilityMeasure (vlasovMeasure (lawN N) s) :=
    isProbabilityMeasure_oneParticleMeasure_of_base_gen hbase hframe hs
  have hprob : IsProbabilityMeasure (productLaw (lawN N) s N) := by
    rw [productLaw_eq_pi_gen (lawN := lawN)]; infer_instance
  haveI : IsProbabilityMeasure (productLaw (lawN N) s N) := hprob
  refine integrable_finset_sum' (predictionIndexSet i j) fun k hk => ?_
  have hJmeas : Measurable (fun Z : Config N =>
      RieszChaos.ProofsB.S10.predictionJ row N (signB row N) flow.Φ s i k Z) := by
    have := measurable_predictionJMatrix_entry flow s row N hN (signB_pos' row hN) i k
    simpa [predictionJMatrix] using this
  have hJbd : ∀ Z : Config N, ‖RieszChaos.ProofsB.S10.predictionJ row N
      (signB row N) flow.Φ s i k Z‖ ≤ m2CJ row N (signB row N) := by
    intro Z
    have hbd := RieszChaos.ProofsB.S11.m2_predictionJMatrix_bound_gen (flow := flow)
      (s := s) hframe hrow hN (Or.inl rfl) hs i k Z
    have hnn := RieszChaos.ProofsB.S10.predictionJ_nonneg hrow hN (Or.inl rfl)
      flow.Φ s i k Z
    have habs : |RieszChaos.ProofsB.S10.predictionJ row N (signB row N)
        flow.Φ s i k Z| ≤ m2CJ row N (signB row N) := by
      simpa [m2CJ, predictionJMatrix] using hbd
    simpa [Real.norm_eq_abs, abs_of_nonneg hnn] using habs
  
  
  have hpairInt : ∀ p : Fin N, Integrable (fun Z : Config N =>
      wbpKPair α (Z p) (Z i)) (productLaw (lawN N) s N) := by
    intro p
    have hKint : Integrable (Function.uncurry (wbpKPair α))
        ((vlasovMeasure (lawN N) s).prod (vlasovMeasure (lawN N) s)) :=
      wbpKPair_pair_integrable_gen hbase hα hα2 hsprof
    by_cases hpi : p = i
    · subst hpi
      have hzero : (fun Z : Config N => wbpKPair α (Z p) (Z p)) = fun _ => 0 := by
        funext Z
        unfold wbpKPair
        have h : position (Z p) - position (Z p) = 0 := sub_self _
        rw [h, rieszKernel_zero, norm_zero]
      rw [hzero]
      exact integrable_zero _ _ _
    · have h := integrable_pair_eval_of_integrable (μ := vlasovMeasure (lawN N) s)
        (measurable_wbpKPair_uncurry α) hKint hpi
      rw [productLaw_eq_pi_gen (lawN := lawN)]
      exact h
  have hbasisInt : ∀ p : Fin N, Integrable (fun Z : Config N =>
      bareLin row N flow.Φ s n i j Z C0
        (fun q => if q = p then (1 : ℝ) else 0) k) (productLaw (lawN N) s N) := by
    intro p
    refine Integrable.of_bound
      (measurable_bareLin_basis flow row s n i j C0 p k).aestronglyMeasurable
      (m2BareConst row N n C0) (Eventually.of_forall fun Z => ?_)
    have hnn := bareLin_nonneg row flow.Φ s n i j Z hN hrow hC0
      (v := fun q => if q = p then (1 : ℝ) else 0)
      (fun q => by split_ifs <;> norm_num) hk
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    exact bareLin_basis_le_gen hbase hframe hχ hrow hα hd hs hC0 hN Z p hk
  have hforceInt : Integrable (fun Z : Config N =>
      bareLin row N flow.Φ s n i j Z C0 (m2ForceVI α N i Z) k) (productLaw (lawN N) s N) := by
    have heq : (fun Z : Config N =>
        bareLin row N flow.Φ s n i j Z C0 (m2ForceVI α N i Z) k) =
        fun Z : Config N =>
          ∑ p : Fin N, m2ForceVI α N i Z p *
            bareLin row N flow.Φ s n i j Z C0
              (fun q => if q = p then (1 : ℝ) else 0) k := by
      funext Z
      exact bareLin_eq_sum_basis row flow.Φ s n i j Z C0 (m2ForceVI α N i Z) k
    rw [heq]
    refine integrable_finset_sum' Finset.univ fun p _ => ?_
    have hw : Integrable (fun Z : Config N => m2ForceVI α N i Z p)
        (productLaw (lawN N) s N) := (hpairInt p).const_mul (1 / (N : ℝ))
    have hprod := hw.bdd_mul (measurable_bareLin_basis flow row s n i j C0 p k).aestronglyMeasurable
      (Eventually.of_forall fun Z => by
        rw [Real.norm_eq_abs, abs_of_nonneg (bareLin_nonneg row flow.Φ s n i j Z hN hrow
          hC0 (v := fun q => if q = p then (1 : ℝ) else 0)
          (fun q => by split_ifs <;> norm_num) hk)]
        exact bareLin_basis_le_gen hbase hframe hχ hrow hα hd hs hC0 hN Z p hk)
    refine hprod.congr (Eventually.of_forall fun Z => ?_)
    ring
  have hprod := hforceInt.bdd_mul hJmeas.aestronglyMeasurable (Eventually.of_forall hJbd)
  refine hprod.congr (Eventually.of_forall fun Z => ?_)
  ring

end RieszChaos.ProofsB.S11.M2
