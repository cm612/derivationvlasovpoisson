module

public import RieszChaos.ProofsB.TwoLaw.TwoLawBase
public import RieszChaos.ProofsB.S11.Fields.TinySupport
public import RieszChaos.ProofsB.TwoLaw.ProofsCentring
public import RieszChaos.ProofsB.TwoLaw.S10S10RowWbp
public import RieszChaos.ProofsB.TwoLaw.S10S10RowWbpAux
public import RieszChaos.ProofsB.TwoLaw.S3GoodMeasure

/-! Version for two laws of
`RieszChaos.ProofsB.S11.Fields.TinySupport`:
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

noncomputable def m2ProfileFieldBound_gen {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hbase : GPath α T f) : ℝ :=
  Classical.choose hbase.field_boundedLipschitz.bounded

lemma m2ProfileFieldBound_nonneg_gen {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hbase : GPath α T f) : 0 ≤ m2ProfileFieldBound_gen hbase :=
  (Classical.choose_spec hbase.field_boundedLipschitz.bounded).1

lemma m2_norm_rieszField_le_profileFieldBound_gen {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hbase : GPath α T f) {t : ℝ} (ht : t ∈ profileTimeInterval T) (x : Pos) :
    ‖rieszField α f t x‖ ≤ m2ProfileFieldBound_gen hbase := by
  have h := (Classical.choose_spec hbase.field_boundedLipschitz.bounded).2
    t ht (x, (0 : Pos))
  simpa [m2ProfileFieldBound_gen, position] using h

lemma m2_measurable_predictionDelta_norm_gen
    {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hbase : GPath α T f) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T)
    (N : ℕ) (k : Fin N) :
    Measurable (fun Z : Config N => ‖predictionDelta α f s N Z k‖) := by
  have hsprof : s ∈ profileTimeInterval T := profileTimeInterval_subset hs
  have hpos : Measurable (fun Z : Config N => position (Z k)) :=
    measurable_fst.comp (measurable_pi_apply k)
  have hfield : Measurable (fun Z : Config N =>
      rieszField α f s (position (Z k))) :=
    (RieszChaos.Proofs.pr_field_measurable_gen hbase hsprof).comp hpos
  have hdelta : Measurable (fun Z : Config N => predictionDelta α f s N Z k) := by
    unfold predictionDelta
    exact (m2_measurable_newtonAccel N k).sub hfield
  exact hdelta.norm

theorem m2_predictionDelta_L1_uniform_gen {lawN : ℕ → ℝ → Phase → ℝ} {lawD : ℝ → Phase → ℝ}
    {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hbase : GPack α T f lawN lawD) (hα : IsRieszExponent α) (hα2 : α ≤ 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ profileTimeInterval T,
      ∀ (N : ℕ) (k : Fin N) (hs : s ∈ Set.Icc (0 : ℝ) T),
        Integrable (fun Z : Config N => ‖predictionDelta α f s N Z k‖)
            (productLaw (lawN N) s N) ∧
          (∫ Z : Config N, ‖predictionDelta α f s N Z k‖ ∂(productLaw (lawN N) s N)) ≤ C := by
  obtain ⟨J, hJ0, hJ⟩ := exists_uniform_wbpKPair_pair_integral_le_gen hbase hα hα2
  let Cf : ℝ := m2ProfileFieldBound_gen hbase.toGPath
  have hCf0 : 0 ≤ Cf := m2ProfileFieldBound_nonneg_gen hbase.toGPath
  let C : ℝ := J + Cf
  have hC0 : 0 ≤ C := add_nonneg hJ0 hCf0
  refine ⟨C, hC0, ?_⟩
  intro s hsprof N k hs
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
  have hKint : Integrable (Function.uncurry (wbpKPair α))
      ((vlasovMeasure (lawN N) s).prod (vlasovMeasure (lawN N) s)) :=
    wbpKPair_pair_integrable_gen hbase hα hα2 hsprof
  have hKmeas : Measurable (Function.uncurry (wbpKPair α)) :=
    measurable_wbpKPair_uncurry α
  have hpairInt : ∀ l ∈ Finset.univ.erase k,
      Integrable (fun Z : Config N => wbpKPair α (Z k) (Z l)) (productLaw (lawN N) s N) := by
    intro l hl
    have hkl : k ≠ l := (Finset.mem_erase.mp hl).1.symm
    have h := integrable_pair_eval_of_integrable (μ := vlasovMeasure (lawN N) s)
      hKmeas hKint hkl
    rw [productLaw_eq_pi_gen (lawN := lawN)]
    simpa only using h
  have hsumInt : Integrable (fun Z : Config N =>
      ∑ l ∈ Finset.univ.erase k, wbpKPair α (Z k) (Z l)) (productLaw (lawN N) s N) := by
    classical
    exact integrable_finset_sum' _ hpairInt
  have haccInt : Integrable (fun Z : Config N =>
      (1 / (N : ℝ)) * ∑ l ∈ Finset.univ.erase k, wbpKPair α (Z k) (Z l))
      (productLaw (lawN N) s N) := hsumInt.const_mul _
  have hgInt : Integrable (fun Z : Config N =>
      (1 / (N : ℝ)) * ∑ l ∈ Finset.univ.erase k, wbpKPair α (Z k) (Z l) + Cf)
      (productLaw (lawN N) s N) := haccInt.add (integrable_const Cf)
  have hbound : ∀ Z : Config N,
      ‖predictionDelta α f s N Z k‖ ≤
        (1 / (N : ℝ)) * ∑ l ∈ Finset.univ.erase k, wbpKPair α (Z k) (Z l) + Cf := by
    intro Z
    unfold predictionDelta
    have hacc : ‖(1 / (N : ℝ)) • (∑ l ∈ Finset.univ.erase k,
        rieszKernel α (position (Z k) - position (Z l)))‖ ≤
        (1 / (N : ℝ)) * ∑ l ∈ Finset.univ.erase k, wbpKPair α (Z k) (Z l) := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      calc ‖∑ l ∈ Finset.univ.erase k,
            rieszKernel α (position (Z k) - position (Z l))‖
          ≤ ∑ l ∈ Finset.univ.erase k,
              ‖rieszKernel α (position (Z k) - position (Z l))‖ :=
            norm_sum_le _ _
        _ = ∑ l ∈ Finset.univ.erase k, wbpKPair α (Z k) (Z l) := by
            rfl
    have hfield : ‖rieszField α f s (position (Z k))‖ ≤ Cf :=
      m2_norm_rieszField_le_profileFieldBound_gen hbase.toGPath hsprof (position (Z k))
    calc ‖(1 / (N : ℝ)) • (∑ l ∈ Finset.univ.erase k,
            rieszKernel α (position (Z k) - position (Z l))) -
            rieszField α f s (position (Z k))‖
        ≤ ‖(1 / (N : ℝ)) • (∑ l ∈ Finset.univ.erase k,
            rieszKernel α (position (Z k) - position (Z l)))‖ +
            ‖rieszField α f s (position (Z k))‖ := norm_sub_le _ _
      _ ≤ (1 / (N : ℝ)) * ∑ l ∈ Finset.univ.erase k,
            wbpKPair α (Z k) (Z l) + Cf := add_le_add hacc hfield
  have hgnn : ∀ Z : Config N,
      0 ≤ (1 / (N : ℝ)) * ∑ l ∈ Finset.univ.erase k,
          wbpKPair α (Z k) (Z l) + Cf := by
    intro Z
    refine add_nonneg (mul_nonneg (by positivity) ?_) hCf0
    exact Finset.sum_nonneg fun l _ => by
      unfold wbpKPair
      exact norm_nonneg _
  have hmeas : AEStronglyMeasurable (fun Z : Config N =>
      ‖predictionDelta α f s N Z k‖) (productLaw (lawN N) s N) :=
    (m2_measurable_predictionDelta_norm_gen hbase.toGPath hs N k).aestronglyMeasurable
  have hint : Integrable (fun Z : Config N =>
      ‖predictionDelta α f s N Z k‖) (productLaw (lawN N) s N) := by
    refine Integrable.mono' hgInt hmeas (Filter.Eventually.of_forall fun Z => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
    exact hbound Z
  refine ⟨hint, ?_⟩
  have hmono : (∫ Z : Config N, ‖predictionDelta α f s N Z k‖ ∂(productLaw (lawN N) s N)) ≤
      ∫ Z : Config N,
        ((1 / (N : ℝ)) * ∑ l ∈ Finset.univ.erase k, wbpKPair α (Z k) (Z l) + Cf)
        ∂(productLaw (lawN N) s N) :=
    integral_mono hint hgInt hbound
  have hpairs : ∀ l ∈ Finset.univ.erase k,
      (∫ Z : Config N, wbpKPair α (Z k) (Z l) ∂(productLaw (lawN N) s N)) ≤ J := by
    intro l hl
    have hkl : k ≠ l := (Finset.mem_erase.mp hl).1.symm
    have heq := integral_pair_eval_of_integrable (μ := vlasovMeasure (lawN N) s)
      hKmeas hKint hkl
    rw [← productLaw_eq_pi_gen (lawN := lawN)] at heq
    rw [heq]
    exact hJ s hsprof N
  have hsum_le : (∑ l ∈ Finset.univ.erase k,
      ∫ Z : Config N, wbpKPair α (Z k) (Z l) ∂(productLaw (lawN N) s N)) ≤
      ((Finset.univ.erase k).card : ℝ) * J := by
    calc (∑ l ∈ Finset.univ.erase k,
          ∫ Z : Config N, wbpKPair α (Z k) (Z l) ∂(productLaw (lawN N) s N))
        ≤ ∑ l ∈ Finset.univ.erase k, J := Finset.sum_le_sum hpairs
      _ = ((Finset.univ.erase k).card : ℝ) * J := by
          rw [Finset.sum_const, nsmul_eq_mul]
  have hcard : ((Finset.univ.erase k).card : ℝ) ≤ (N : ℝ) := by
    have h := Finset.card_erase_le (s := (Finset.univ : Finset (Fin N))) (a := k)
    have h' : (Finset.univ.erase k).card ≤ N := by
      simpa using h
    exact_mod_cast h'
  have hcSum : (∫ Z : Config N,
      (1 / (N : ℝ)) * ∑ l ∈ Finset.univ.erase k, wbpKPair α (Z k) (Z l)
      ∂(productLaw (lawN N) s N)) ≤ J := by
    rw [integral_const_mul]
    have hsumInt' : (∫ Z : Config N,
        ∑ l ∈ Finset.univ.erase k, wbpKPair α (Z k) (Z l) ∂(productLaw (lawN N) s N)) =
        ∑ l ∈ Finset.univ.erase k,
          ∫ Z : Config N, wbpKPair α (Z k) (Z l) ∂(productLaw (lawN N) s N) :=
      integral_finsetSum _ hpairInt
    rw [hsumInt']
    calc (1 / (N : ℝ)) * ∑ l ∈ Finset.univ.erase k,
          ∫ Z : Config N, wbpKPair α (Z k) (Z l) ∂(productLaw (lawN N) s N)
        ≤ (1 / (N : ℝ)) * (((Finset.univ.erase k).card : ℝ) * J) :=
          mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ ≤ (1 / (N : ℝ)) * ((N : ℝ) * J) := by
          gcongr
      _ = J := by field_simp [hNpos.ne']
  have hval : (∫ Z : Config N,
      ((1 / (N : ℝ)) * ∑ l ∈ Finset.univ.erase k, wbpKPair α (Z k) (Z l) + Cf)
      ∂(productLaw (lawN N) s N)) =
      Cf + (∫ Z : Config N, (1 / (N : ℝ)) *
        ∑ l ∈ Finset.univ.erase k, wbpKPair α (Z k) (Z l) ∂(productLaw (lawN N) s N)) := by
    have hconstInt : (∫ _Z : Config N, Cf ∂(productLaw (lawN N) s N)) = Cf := by simp
    rw [integral_add haccInt (integrable_const Cf), hconstInt, add_comm]
  calc (∫ Z : Config N, ‖predictionDelta α f s N Z k‖ ∂(productLaw (lawN N) s N))
      ≤ ∫ Z : Config N,
          ((1 / (N : ℝ)) * ∑ l ∈ Finset.univ.erase k,
            wbpKPair α (Z k) (Z l) + Cf) ∂(productLaw (lawN N) s N) := hmono
    _ = Cf + (∫ Z : Config N, (1 / (N : ℝ)) *
          ∑ l ∈ Finset.univ.erase k, wbpKPair α (Z k) (Z l) ∂(productLaw (lawN N) s N)) := hval
    _ ≤ Cf + J := by gcongr
    _ = C := by dsimp [C]; ring

end RieszChaos.ProofsB.S11
