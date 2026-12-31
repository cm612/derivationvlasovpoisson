module

public import RieszChaos.ProofsB.TwoLaw.TwoLawBase
public import RieszChaos.ProofsB.S11.Fields.SoftSupport
public import RieszChaos.ProofsB.TwoLaw.ProofsCentring
public import RieszChaos.ProofsB.TwoLaw.S10S10RowWbp
public import RieszChaos.ProofsB.TwoLaw.S10S10RowWbpAux
public import RieszChaos.ProofsB.TwoLaw.S11FieldsTinySupport
public import RieszChaos.ProofsB.TwoLaw.S3GoodMeasure

/-! Version for two laws of
`RieszChaos.ProofsB.S11.Fields.SoftSupport`:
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

lemma m2_measurable_predictionDeltaNoJ_norm_gen
    {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hbase : GPath α T f) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T)
    (N : ℕ) (j k : Fin N) :
    Measurable (fun Z : Config N => ‖predictionDeltaNoJ α f s N j Z k‖) := by
  have hsprof : s ∈ profileTimeInterval T := profileTimeInterval_subset hs
  have hpos : Measurable (fun Z : Config N => position (Z k)) :=
    measurable_fst.comp (measurable_pi_apply k)
  have hfield : Measurable (fun Z : Config N =>
      rieszField α f s (position (Z k))) :=
    (RieszChaos.Proofs.pr_field_measurable_gen hbase hsprof).comp hpos
  have hdelta : Measurable (fun Z : Config N => predictionDeltaNoJ α f s N j Z k) := by
    unfold predictionDeltaNoJ
    exact (m2_measurable_newtonAccelNoJ N j k).sub hfield
  exact hdelta.norm

lemma m2_integrable_predictionDeltaNoJ_norm_gen {lawN : ℕ → ℝ → Phase → ℝ} {lawD : ℝ → Phase → ℝ}
    {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hbase : GPack α T f lawN lawD) (hα : IsRieszExponent α) (hα2 : α ≤ 2)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T)
    (N : ℕ) (j k : Fin N) (hk : k ≠ j) :
    Integrable (fun Z : Config N => ‖predictionDeltaNoJ α f s N j Z k‖)
      (productLaw (lawN N) s N) := by
  have hsprof : s ∈ profileTimeInterval T := profileTimeInterval_subset hs
  have hprob_v : IsProbabilityMeasure (vlasovMeasure (lawN N) s) :=
    isProbabilityMeasure_vlasovMeasure_of_base_gen hbase hsprof
  haveI : IsProbabilityMeasure (vlasovMeasure (lawN N) s) := hprob_v
  have hprob : IsProbabilityMeasure (productLaw (lawN N) s N) := by
    rw [productLaw_eq_pi_gen (lawN := lawN)]
    infer_instance
  haveI : IsProbabilityMeasure (productLaw (lawN N) s N) := hprob
  have hNpos : (0 : ℝ) < (N : ℝ) := by
    have := k.isLt
    exact_mod_cast (show 0 < N by omega)
  obtain ⟨CΔ, hCΔ0, hΔunif⟩ := m2_predictionDelta_L1_uniform_gen hbase hα hα2
  have hΔfull : Integrable (fun Z : Config N => ‖predictionDelta α f s N Z k‖)
      (productLaw (lawN N) s N) := (hΔunif s hsprof N k hs).1
  have hKint : Integrable (Function.uncurry (wbpKPair α))
      ((vlasovMeasure (lawN N) s).prod (vlasovMeasure (lawN N) s)) :=
    wbpKPair_pair_integrable_gen hbase hα hα2 hsprof
  have hpair : Integrable (fun Z : Config N => wbpKPair α (Z k) (Z j))
      (productLaw (lawN N) s N) := by
    have h := integrable_pair_eval_of_integrable (μ := vlasovMeasure (lawN N) s)
      (measurable_wbpKPair_uncurry α) hKint hk
    rw [productLaw_eq_pi_gen (lawN := lawN)]
    simpa only using h
  have hboundfun : Integrable (fun Z : Config N =>
      ‖predictionDelta α f s N Z k‖ + (1 / (N : ℝ)) * wbpKPair α (Z k) (Z j))
      (productLaw (lawN N) s N) :=
    hΔfull.add (hpair.const_mul _)
  have hmeas : AEStronglyMeasurable
      (fun Z : Config N => ‖predictionDeltaNoJ α f s N j Z k‖)
      (productLaw (lawN N) s N) :=
    (m2_measurable_predictionDeltaNoJ_norm_gen hbase.toGPath hs N j k).aestronglyMeasurable
  have hbd : ∀ Z : Config N,
      ‖predictionDeltaNoJ α f s N j Z k‖ ≤
        ‖predictionDelta α f s N Z k‖ + (1 / (N : ℝ)) * wbpKPair α (Z k) (Z j) := by
    intro Z
    have hEq := m2_predictionDelta_eq_noJ_add (α := α) (f := f) s N j Z k hk
    have hsub : predictionDeltaNoJ α f s N j Z k =
        predictionDelta α f s N Z k -
          (1 / (N : ℝ)) • rieszKernel α (position (Z k) - position (Z j)) := by
      rw [hEq]
      abel
    rw [hsub]
    have hnorm : ‖(1 / (N : ℝ)) • rieszKernel α (position (Z k) - position (Z j))‖ =
        (1 / (N : ℝ)) * wbpKPair α (Z k) (Z j) := by
      unfold wbpKPair
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    calc ‖predictionDelta α f s N Z k -
            (1 / (N : ℝ)) • rieszKernel α (position (Z k) - position (Z j))‖
        ≤ ‖predictionDelta α f s N Z k‖ +
            ‖(1 / (N : ℝ)) • rieszKernel α (position (Z k) - position (Z j))‖ :=
          norm_sub_le _ _
      _ = ‖predictionDelta α f s N Z k‖ +
            (1 / (N : ℝ)) * wbpKPair α (Z k) (Z j) := by rw [hnorm]
  refine Integrable.mono' hboundfun hmeas (Eventually.of_forall fun Z => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
  exact hbd Z

end RieszChaos.ProofsB.S11
