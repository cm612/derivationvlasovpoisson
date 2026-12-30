module

public import RieszChaos.ProofsB.S11Inputs
public import RieszChaos.ProofsB.S10.S10RowWbp
public import RieszChaos.ProofsB.S10.S10RowWbpAux
public import RieszChaos.ProofsB.S10.R0.S10RowsR0Aux
public import RieszChaos.ProofsB.S4.S4GoodMeas
public import RieszChaos.ProofsB.S11Scale
public import RieszChaos.ProofsB.S3.GoodMainArithmetic

/-!
# m2 support: measurability and integrability of `predictionDelta`

These auxiliary lemmas are used in the unconditional proof of the
`tiny_regular` and `tiny_delta` fields of `S11Input`/`S11InputC`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped BigOperators Topology ENNReal

namespace RieszChaos.ProofsB.S11

open RieszChaos
open RieszChaos.ProofsB.S10

/-! ## Measurability of `derivFactor ∘ predRelPos` -/

lemma m2_measurable_truncKernel (row : ScalesRow) (N : ℕ) (hN : 1 ≤ N) (lval : ℝ) :
    Measurable (fun Y : Pos => truncKernel row N lval Y) := by
  classical
  have hApos : 0 < signA row N := lengthScale_pos (row.a : ℝ) hN
  have hpow_cont : Continuous (fun Y : Pos =>
      (signA row N + ‖Y‖) ^ (-lval + (row.d : ℝ))) := by
    have hbase : Continuous (fun Y : Pos => signA row N + ‖Y‖) :=
      continuous_const.add continuous_norm
    refine hbase.rpow_const ?_
    intro Y
    left
    have hnorm : 0 ≤ ‖Y‖ := norm_nonneg Y
    linarith
  have hset : MeasurableSet {Y : Pos | ‖Y‖ ≤ 2 * signRstar row N} :=
    measurableSet_le continuous_norm.measurable measurable_const
  have hind : Measurable (fun Y : Pos =>
      if ‖Y‖ ≤ 2 * signRstar row N then (1 : ℝ) else 0) :=
    Measurable.ite hset measurable_const measurable_const
  have hprod : Measurable ((fun Y : Pos =>
      (signA row N + ‖Y‖) ^ (-lval + (row.d : ℝ))) *
        fun Y : Pos => if ‖Y‖ ≤ 2 * signRstar row N then (1 : ℝ) else 0) :=
    hpow_cont.measurable.mul hind
  convert hprod using 1
  ext Y
  simp [truncKernel]

lemma m2_measurable_derivFactor (row : ScalesRow) (N : ℕ) (hN : 1 ≤ N) (u : ℝ) :
    Measurable (fun Y : Pos => derivFactor row N u Y) := by
  unfold derivFactor
  exact (measurable_const.mul (m2_measurable_truncKernel row N hN 3)).add
    (m2_measurable_truncKernel row N hN 2)

lemma m2_measurable_D
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {flow : IndependentVlasovFlow α T f} {n : ℕ} {s : ℝ}
    (hχ : SmoothCutoff χ) :
    ∀ (N : ℕ) (i j : Fin N) (u : ℝ),
      Measurable (fun Z : Config N =>
        derivFactor row N u (predRelPos χ row flow n s N i j u Z)) := by
  intro N i j u
  have hN : 1 ≤ N := by have := i.isLt; omega
  have hpred_i : Measurable (fun Z : Config N =>
      position (predictedPath α χ row flow.Φ n s N i j i u Z)) := by
    have h := measurable_predictedPath (α := α) (χ := χ) hχ row
      flow.measurable n s N i j i
    have hcomp := h.comp (measurable_const.prodMk measurable_id :
      Measurable (fun Z : Config N => ((u : ℝ), Z)))
    exact continuous_position_phase.measurable.comp hcomp
  have hpred_j : Measurable (fun Z : Config N =>
      position (predictedPath α χ row flow.Φ n s N i j j u Z)) := by
    have h := measurable_predictedPath (α := α) (χ := χ) hχ row
      flow.measurable n s N i j j
    have hcomp := h.comp (measurable_const.prodMk measurable_id :
      Measurable (fun Z : Config N => ((u : ℝ), Z)))
    exact continuous_position_phase.measurable.comp hcomp
  have hY : Measurable (fun Z : Config N =>
      position (predictedPath α χ row flow.Φ n s N i j i u Z) -
        position (predictedPath α χ row flow.Φ n s N i j j u Z)) :=
    hpred_i.sub hpred_j
  exact (m2_measurable_derivFactor row N hN u).comp hY

/-! ## The field bound and integrability of `|Δ_k|` -/

/-- Uniform bound on the Riesz field from the base profile. -/
noncomputable def m2ProfileFieldBound {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hbase : BaseProfile α T f) : ℝ :=
  Classical.choose hbase.field_boundedLipschitz.bounded

lemma m2ProfileFieldBound_nonneg {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hbase : BaseProfile α T f) : 0 ≤ m2ProfileFieldBound hbase :=
  (Classical.choose_spec hbase.field_boundedLipschitz.bounded).1

lemma m2_norm_rieszField_le_profileFieldBound {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hbase : BaseProfile α T f) {t : ℝ} (ht : t ∈ profileTimeInterval T) (x : Pos) :
    ‖rieszField α f t x‖ ≤ m2ProfileFieldBound hbase := by
  have h := (Classical.choose_spec hbase.field_boundedLipschitz.bounded).2
    t ht (x, (0 : Pos))
  simpa [m2ProfileFieldBound, position] using h

lemma m2_measurable_newtonAccel {α : ℝ} (N : ℕ) (k : Fin N) :
    Measurable (fun Z : Config N => newtonAccel α N Z k) := by
  unfold newtonAccel
  have hpos : ∀ l : Fin N, Measurable (fun Z : Config N => position (Z l)) :=
    fun l => measurable_fst.comp (measurable_pi_apply l)
  have hterm : ∀ j : Fin N, Measurable (fun Z : Config N =>
      rieszKernel α (position (Z k) - position (Z j))) := by
    intro j
    exact (RieszChaos.Proofs.pr_rieszKernel_measurable α).comp
      ((hpos k).sub (hpos j))
  have hsum : Measurable (fun Z : Config N =>
      ∑ j ∈ Finset.univ.erase k,
        rieszKernel α (position (Z k) - position (Z j))) :=
    Finset.measurable_sum _ fun j _ => hterm j
  exact hsum.const_smul ((1 / (N : ℝ)) : ℝ)

lemma m2_measurable_predictionDelta_norm
    {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hbase : BaseProfile α T f) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T)
    (N : ℕ) (k : Fin N) :
    Measurable (fun Z : Config N => ‖predictionDelta α f s N Z k‖) := by
  have hsprof : s ∈ profileTimeInterval T := profileTimeInterval_subset hs
  have hpos : Measurable (fun Z : Config N => position (Z k)) :=
    measurable_fst.comp (measurable_pi_apply k)
  have hfield : Measurable (fun Z : Config N =>
      rieszField α f s (position (Z k))) :=
    (RieszChaos.Proofs.pr_field_measurable hbase.toC2 hsprof).comp hpos
  have hdelta : Measurable (fun Z : Config N => predictionDelta α f s N Z k) := by
    unfold predictionDelta
    exact (m2_measurable_newtonAccel N k).sub hfield
  exact hdelta.norm

/-- Uniform `L¹` bound and integrability of the initial discrepancy
`|Δ_k|` under the product law. -/
theorem m2_predictionDelta_L1_uniform
    {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hbase : BaseProfile α T f) (hα : IsRieszExponent α) (hα2 : α ≤ 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ profileTimeInterval T,
      ∀ (N : ℕ) (k : Fin N) (hs : s ∈ Set.Icc (0 : ℝ) T),
        Integrable (fun Z : Config N => ‖predictionDelta α f s N Z k‖)
            (productLaw f s N) ∧
          (∫ Z : Config N, ‖predictionDelta α f s N Z k‖ ∂(productLaw f s N)) ≤ C := by
  obtain ⟨J, hJ0, hJ⟩ := exists_uniform_wbpKPair_pair_integral_le hbase hα hα2
  let Cf : ℝ := m2ProfileFieldBound hbase
  have hCf0 : 0 ≤ Cf := m2ProfileFieldBound_nonneg hbase
  let C : ℝ := J + Cf
  have hC0 : 0 ≤ C := add_nonneg hJ0 hCf0
  refine ⟨C, hC0, ?_⟩
  intro s hsprof N k hs
  have hprob_v : IsProbabilityMeasure (vlasovMeasure f s) :=
    isProbabilityMeasure_vlasovMeasure_of_base hbase hsprof
  haveI : IsProbabilityMeasure (vlasovMeasure f s) := hprob_v
  have hprob : IsProbabilityMeasure (productLaw f s N) := by
    rw [productLaw_eq_pi]
    infer_instance
  haveI : IsProbabilityMeasure (productLaw f s N) := hprob
  have hNpos : (0 : ℝ) < (N : ℝ) := by
    have := k.isLt
    exact_mod_cast (show 0 < N by omega)
  have hKint : Integrable (Function.uncurry (wbpKPair α))
      ((vlasovMeasure f s).prod (vlasovMeasure f s)) :=
    wbpKPair_pair_integrable hbase hα hα2 hsprof
  have hKmeas : Measurable (Function.uncurry (wbpKPair α)) :=
    measurable_wbpKPair_uncurry α
  have hpairInt : ∀ l ∈ Finset.univ.erase k,
      Integrable (fun Z : Config N => wbpKPair α (Z k) (Z l)) (productLaw f s N) := by
    intro l hl
    have hkl : k ≠ l := (Finset.mem_erase.mp hl).1.symm
    have h := integrable_pair_eval_of_integrable (μ := vlasovMeasure f s)
      hKmeas hKint hkl
    rw [productLaw_eq_pi]
    simpa only using h
  have hsumInt : Integrable (fun Z : Config N =>
      ∑ l ∈ Finset.univ.erase k, wbpKPair α (Z k) (Z l)) (productLaw f s N) := by
    classical
    exact integrable_finset_sum' _ hpairInt
  have haccInt : Integrable (fun Z : Config N =>
      (1 / (N : ℝ)) * ∑ l ∈ Finset.univ.erase k, wbpKPair α (Z k) (Z l))
      (productLaw f s N) := hsumInt.const_mul _
  have hgInt : Integrable (fun Z : Config N =>
      (1 / (N : ℝ)) * ∑ l ∈ Finset.univ.erase k, wbpKPair α (Z k) (Z l) + Cf)
      (productLaw f s N) := haccInt.add (integrable_const Cf)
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
      m2_norm_rieszField_le_profileFieldBound hbase hsprof (position (Z k))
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
      ‖predictionDelta α f s N Z k‖) (productLaw f s N) :=
    (m2_measurable_predictionDelta_norm hbase hs N k).aestronglyMeasurable
  have hint : Integrable (fun Z : Config N =>
      ‖predictionDelta α f s N Z k‖) (productLaw f s N) := by
    refine Integrable.mono' hgInt hmeas (Filter.Eventually.of_forall fun Z => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
    exact hbound Z
  refine ⟨hint, ?_⟩
  have hmono : (∫ Z : Config N, ‖predictionDelta α f s N Z k‖ ∂(productLaw f s N)) ≤
      ∫ Z : Config N,
        ((1 / (N : ℝ)) * ∑ l ∈ Finset.univ.erase k, wbpKPair α (Z k) (Z l) + Cf)
        ∂(productLaw f s N) :=
    integral_mono hint hgInt hbound
  have hpairs : ∀ l ∈ Finset.univ.erase k,
      (∫ Z : Config N, wbpKPair α (Z k) (Z l) ∂(productLaw f s N)) ≤ J := by
    intro l hl
    have hkl : k ≠ l := (Finset.mem_erase.mp hl).1.symm
    have heq := integral_pair_eval_of_integrable (μ := vlasovMeasure f s)
      hKmeas hKint hkl
    rw [← productLaw_eq_pi] at heq
    rw [heq]
    exact hJ s hsprof
  have hsum_le : (∑ l ∈ Finset.univ.erase k,
      ∫ Z : Config N, wbpKPair α (Z k) (Z l) ∂(productLaw f s N)) ≤
      ((Finset.univ.erase k).card : ℝ) * J := by
    calc (∑ l ∈ Finset.univ.erase k,
          ∫ Z : Config N, wbpKPair α (Z k) (Z l) ∂(productLaw f s N))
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
      ∂(productLaw f s N)) ≤ J := by
    rw [integral_const_mul]
    have hsumInt' : (∫ Z : Config N,
        ∑ l ∈ Finset.univ.erase k, wbpKPair α (Z k) (Z l) ∂(productLaw f s N)) =
        ∑ l ∈ Finset.univ.erase k,
          ∫ Z : Config N, wbpKPair α (Z k) (Z l) ∂(productLaw f s N) :=
      integral_finsetSum _ hpairInt
    rw [hsumInt']
    calc (1 / (N : ℝ)) * ∑ l ∈ Finset.univ.erase k,
          ∫ Z : Config N, wbpKPair α (Z k) (Z l) ∂(productLaw f s N)
        ≤ (1 / (N : ℝ)) * (((Finset.univ.erase k).card : ℝ) * J) :=
          mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ ≤ (1 / (N : ℝ)) * ((N : ℝ) * J) := by
          gcongr
      _ = J := by field_simp [hNpos.ne']
  have hval : (∫ Z : Config N,
      ((1 / (N : ℝ)) * ∑ l ∈ Finset.univ.erase k, wbpKPair α (Z k) (Z l) + Cf)
      ∂(productLaw f s N)) =
      Cf + (∫ Z : Config N, (1 / (N : ℝ)) *
        ∑ l ∈ Finset.univ.erase k, wbpKPair α (Z k) (Z l) ∂(productLaw f s N)) := by
    have hconstInt : (∫ _Z : Config N, Cf ∂(productLaw f s N)) = Cf := by simp
    rw [integral_add haccInt (integrable_const Cf), hconstInt, add_comm]
  calc (∫ Z : Config N, ‖predictionDelta α f s N Z k‖ ∂(productLaw f s N))
      ≤ ∫ Z : Config N,
          ((1 / (N : ℝ)) * ∑ l ∈ Finset.univ.erase k,
            wbpKPair α (Z k) (Z l) + Cf) ∂(productLaw f s N) := hmono
    _ = Cf + (∫ Z : Config N, (1 / (N : ℝ)) *
          ∑ l ∈ Finset.univ.erase k, wbpKPair α (Z k) (Z l) ∂(productLaw f s N)) := hval
    _ ≤ Cf + J := by gcongr
    _ = C := by dsimp [C]; ring

end RieszChaos.ProofsB.S11
