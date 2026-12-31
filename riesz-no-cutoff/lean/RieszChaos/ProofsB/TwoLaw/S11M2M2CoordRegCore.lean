module

public import RieszChaos.ProofsB.TwoLaw.TwoLawBase
public import RieszChaos.ProofsB.S11.M2.M2CoordRegCore
public import RieszChaos.ProofsB.TwoLaw.ProofsCentring
public import RieszChaos.ProofsB.TwoLaw.S10S10RowWbp
public import RieszChaos.ProofsB.TwoLaw.S10S10RowWbpAux
public import RieszChaos.ProofsB.TwoLaw.S11FieldsTinySupport
public import RieszChaos.ProofsB.TwoLaw.S3GoodMeasure

/-! Version for two laws of
`RieszChaos.ProofsB.S11.M2.M2CoordRegCore`:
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

lemma m2DeltaNoIJ_measurable_norm_gen
    {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hbase : GPath α T f) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T)
    (N : ℕ) (i j k : Fin N) :
    Measurable (fun Z : Config N => ‖m2DeltaNoIJ α f s N i j k Z‖) := by
  have hsprof : s ∈ profileTimeInterval T := profileTimeInterval_subset hs
  have hpos : ∀ l : Fin N, Measurable (fun Z : Config N => position (Z l)) :=
    fun l => measurable_fst.comp (measurable_pi_apply l)
  have hfield : Measurable (fun Z : Config N =>
      rieszField α f s (position (Z k))) :=
    (RieszChaos.Proofs.pr_field_measurable_gen hbase hsprof).comp (hpos k)
  have hterm : ∀ l : Fin N, Measurable (fun Z : Config N =>
      rieszKernel α (position (Z k) - position (Z l))) := fun l =>
    (RieszChaos.Proofs.pr_rieszKernel_measurable α).comp ((hpos k).sub (hpos l))
  have hsum : Measurable (fun Z : Config N =>
      ∑ l ∈ ((Finset.univ.erase k).erase j).erase i,
        rieszKernel α (position (Z k) - position (Z l))) :=
    Finset.measurable_sum _ fun l _ => hterm l
  have hdelta : Measurable (fun Z : Config N => m2DeltaNoIJ α f s N i j k Z) := by
    unfold m2DeltaNoIJ
    exact (hsum.const_smul ((1 / (N : ℝ)) : ℝ)).sub hfield
  exact hdelta.norm

lemma m2DeltaNoIJ_integrable_gen {lawN : ℕ → ℝ → Phase → ℝ} {lawD : ℝ → Phase → ℝ}
    {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hbase : GPack α T f lawN lawD) (hα : IsRieszExponent α) (hα2 : α ≤ 2)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T) (N : ℕ) (i j k : Fin N)
    (hki : k ≠ i) (hkj : k ≠ j) (hij : i ≠ j) :
    Integrable (fun Z : Config N => ‖m2DeltaNoIJ α f s N i j k Z‖)
      (productLaw (lawN N) s N) := by
  have hsprof : s ∈ profileTimeInterval T := profileTimeInterval_subset hs
  have hprob_v : IsProbabilityMeasure (vlasovMeasure (lawN N) s) :=
    isProbabilityMeasure_vlasovMeasure_of_base_gen hbase hsprof
  haveI : IsProbabilityMeasure (vlasovMeasure (lawN N) s) := hprob_v
  have hprob : IsProbabilityMeasure (productLaw (lawN N) s N) := by
    rw [productLaw_eq_pi_gen (lawN := lawN)]
    infer_instance
  haveI : IsProbabilityMeasure (productLaw (lawN N) s N) := hprob
  obtain ⟨CΔ, hCΔ0, hΔunif⟩ := m2_predictionDelta_L1_uniform_gen hbase hα hα2
  have hΔfull : Integrable (fun Z : Config N => ‖predictionDelta α f s N Z k‖)
      (productLaw (lawN N) s N) := (hΔunif s hsprof N k hs).1
  have hKint : Integrable (Function.uncurry (wbpKPair α))
      ((vlasovMeasure (lawN N) s).prod (vlasovMeasure (lawN N) s)) :=
    wbpKPair_pair_integrable_gen hbase hα hα2 hsprof
  have hpair1 : Integrable (fun Z : Config N => wbpKPair α (Z k) (Z i))
      (productLaw (lawN N) s N) := by
    have h := integrable_pair_eval_of_integrable (μ := vlasovMeasure (lawN N) s)
      (measurable_wbpKPair_uncurry α) hKint hki
    rw [productLaw_eq_pi_gen (lawN := lawN)]
    simpa only using h
  have hpair2 : Integrable (fun Z : Config N => wbpKPair α (Z k) (Z j))
      (productLaw (lawN N) s N) := by
    have h := integrable_pair_eval_of_integrable (μ := vlasovMeasure (lawN N) s)
      (measurable_wbpKPair_uncurry α) hKint hkj
    rw [productLaw_eq_pi_gen (lawN := lawN)]
    simpa only using h
  have hbound : Integrable (fun Z : Config N =>
      ‖predictionDelta α f s N Z k‖ +
        ((1 / (N : ℝ)) * wbpKPair α (Z k) (Z i) +
          (1 / (N : ℝ)) * wbpKPair α (Z k) (Z j))) (productLaw (lawN N) s N) :=
    hΔfull.add ((hpair1.const_mul _).add (hpair2.const_mul _))
  have hmeas : AEStronglyMeasurable
      (fun Z : Config N => ‖m2DeltaNoIJ α f s N i j k Z‖) (productLaw (lawN N) s N) :=
    (m2DeltaNoIJ_measurable_norm_gen hbase.toGPath hs N i j k).aestronglyMeasurable
  refine Integrable.mono' hbound hmeas (Eventually.of_forall fun Z => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
  exact m2DeltaNoIJ_norm_le_full_add (α := α) (f := f) s N i j k Z hki hkj hij

lemma m2VerrNoIJ_measurable_gen
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {flow : IndependentVlasovFlow α T f} {n : ℕ} {s : ℝ}
    (hbase : GPath α T f) (hχ : SmoothCutoff χ)
    (hrow : IsSignScaleRow row) {N : ℕ} (hN : 1 ≤ N)
    (hs : s ∈ Set.Icc (0 : ℝ) T) (i j : Fin N) (C0 : ℝ)
    (k : Fin N) :
    Measurable (fun Z : Config N =>
      m2VerrNoIJ α f χ row N flow.Φ s n i j Z C0 k) := by
  classical
  let I := predictionIndexSet i j
  let J0 : Config N → Fin N → Fin N → ℝ :=
    fun Z => predictionJMatrix row N (signB row N) flow.Φ s Z
  let J1 : Config N → Fin N → Fin N → ℝ :=
    fun Z => predictionJMatrix row N (signBPrime row N) flow.Φ s Z
  let Wb : Config N → Fin N → ℝ := fun Z p =>
    m2WNoIJ α χ row N (signB row N) i j p Z
  let Wbp : Config N → Fin N → ℝ := fun Z p =>
    m2WNoIJ α χ row N (signBPrime row N) i j p Z
  let D : Config N → Fin N → ℝ := fun Z p =>
    ‖m2DeltaNoIJ α f s N i j p Z‖
  have hJ0 : ∀ a b, Measurable (fun Z : Config N => J0 Z a b) := fun a b =>
    measurable_predictionJMatrix_entry flow s row N hN (signB_pos' row hN) a b
  have hJ1 : ∀ a b, Measurable (fun Z : Config N => J1 Z a b) := fun a b =>
    measurable_predictionJMatrix_entry flow s row N hN (signBPrime_pos' row hN) a b
  have hWb : ∀ p : Fin N, Measurable (fun Z : Config N => Wb Z p) := fun p =>
    m2WNoIJ_measurable hχ row N (signB row N) i j p
  have hWbp : ∀ p : Fin N, Measurable (fun Z : Config N => Wbp Z p) := fun p =>
    m2WNoIJ_measurable hχ row N (signBPrime row N) i j p
  have hD : ∀ p : Fin N, Measurable (fun Z : Config N => D Z p) := fun p =>
    m2DeltaNoIJ_measurable_norm_gen hbase hs N i j p
  have hpowWb : ∀ r : ℕ, ∀ q : Fin N, Measurable (fun Z : Config N =>
      predictionBStarPow (J0 Z) I r (Wb Z) q) := fun r =>
    m2_measurable_BStarPow (I := I) (J := J0) (v := Wb) hJ0 hWb r
  have hsumM : ∀ p : Fin N, Measurable (fun Z : Config N =>
      ∑ r ∈ Finset.range (n - 1),
        predictionBStarPow (J0 Z) I r (Wb Z) p) := fun p =>
    Finset.measurable_sum _ fun r _ => hpowWb r p
  have hB1 := m2_measurable_BStar (I := I) (J := J1)
    (v := fun Z p => ∑ r ∈ Finset.range (n - 1),
      predictionBStarPow (J0 Z) I r (Wb Z) p) hJ1 hsumM k
  have hpowD := m2_measurable_BStarPow (I := I) (J := J0) (v := D) hJ0 hD (n - 1)
  have hBt := m2_measurable_BStar (I := I) (J := J1)
    (v := fun Z p => predictionBStarPow (J0 Z) I (n - 1) (D Z) p)
    hJ1 (fun p => hpowD p) k
  have hfull : Measurable (fun Z : Config N =>
      Wbp Z k + predictionBStar (J1 Z) I
          (fun p => ∑ r ∈ Finset.range (n - 1),
            predictionBStarPow (J0 Z) I r (Wb Z) p) k +
        C0 * predictionBStar (J1 Z) I
          (predictionBStarPow (J0 Z) I (n - 1) (D Z)) k) :=
    ((hWbp k).add hB1).add (hBt.const_mul C0)
  exact hfull

end RieszChaos.ProofsB.S11.M2
