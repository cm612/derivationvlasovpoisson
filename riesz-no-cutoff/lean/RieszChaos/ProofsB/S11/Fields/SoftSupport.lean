module

public import RieszChaos.ProofsB.S11.Fields.TinySupport
public import RieszChaos.ProofsB.S10.R0.S10RowsR0Integrable
public import RieszChaos.ProofsB.S11Inputs
public import RieszChaos.ProofsB.S11Scale

/-!
# m2 support for `soft_regular`: measurability, integrability and `j`-invariance
of `predictionVerrSoft` and `softJ`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped BigOperators Topology ENNReal

namespace RieszChaos.ProofsB.S11

open RieszChaos
open RieszChaos.ProofsB.S10

/-! ## Generic update invariance -/

lemma m2_predictionJMatrix_update_of_ne
    {N : ℕ} (row : ScalesRow) (lval : ℝ)
    (Φ : ℝ → ℝ → Phase → Phase) (s : ℝ) (j : Fin N) (W : Config N) (z : Phase)
    {k p : Fin N} (hk : k ≠ j) (hp : p ≠ j) :
    predictionJMatrix row N lval Φ s (Function.update W j z) k p =
      predictionJMatrix row N lval Φ s W k p := by
  unfold predictionJMatrix RieszChaos.ProofsB.S10.predictionJ
  by_cases hkp : k = p
  · simp [hkp]
  · simp only [ite_eq_right hkp]
    rw [Function.update_of_ne hk, Function.update_of_ne hp]

lemma m2_predictionBStar_update_of_ne
    {N : ℕ} {I : Finset (Fin N)} {j : Fin N} (W : Config N) (z : Phase)
    {J : Config N → Fin N → Fin N → ℝ} {v : Config N → Fin N → ℝ}
    (hJ : ∀ k p, k ∈ I → p ∈ I →
      J (Function.update W j z) k p = J W k p)
    (hv : ∀ p, p ∈ I → v (Function.update W j z) p = v W p)
    {k : Fin N} (hk : k ∈ I) :
    predictionBStar (J (Function.update W j z)) I (v (Function.update W j z)) k =
      predictionBStar (J W) I (v W) k := by
  unfold predictionBStar
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [hJ k p hk hp, hv k hk, hv p hp]

lemma m2_predictionBStarPow_update_of_ne
    {N : ℕ} {I : Finset (Fin N)} {j : Fin N} (W : Config N) (z : Phase)
    {J : Config N → Fin N → Fin N → ℝ} {v : Config N → Fin N → ℝ}
    (hJ : ∀ k p, k ∈ I → p ∈ I →
      J (Function.update W j z) k p = J W k p)
    (hv : ∀ p, p ∈ I → v (Function.update W j z) p = v W p)
    (r : ℕ) :
    ∀ k, k ∈ I →
      predictionBStarPow (J (Function.update W j z)) I r
          (v (Function.update W j z)) k =
        predictionBStarPow (J W) I r (v W) k := by
  induction r with
  | zero =>
      intro k hk
      simpa [predictionBStarPow] using hv k hk
  | succ r ih =>
      intro k hk
      let v' : Config N → Fin N → ℝ := fun Z =>
        predictionBStarPow (J Z) I r (v Z)
      have hv' : ∀ p, p ∈ I →
          v' (Function.update W j z) p = v' W p :=
        fun p hp => ih p hp
      have hb := m2_predictionBStar_update_of_ne (I := I) (J := J) (v := v')
        W z hJ hv' hk
      simpa [v', predictionBStarPow] using hb

/-! ## Generic measurability and integrability through `B^*` -/

lemma m2_measurable_BStar
    {N : ℕ} (I : Finset (Fin N))
    {J : Config N → Fin N → Fin N → ℝ} {v : Config N → Fin N → ℝ}
    (hJ : ∀ a b, Measurable (fun Z : Config N => J Z a b))
    (hv : ∀ p, Measurable (fun Z : Config N => v Z p))
    (k : Fin N) :
    Measurable (fun Z : Config N =>
      predictionBStar (J Z) I (fun p => v Z p) k) := by
  unfold predictionBStar
  exact Finset.measurable_sum _ fun p _ =>
    (hJ k p).mul ((hv k).add (hv p))

lemma m2_integrable_BStar
    {N : ℕ} {μ : Measure (Config N)} (I : Finset (Fin N))
    {J : Config N → Fin N → Fin N → ℝ} {v : Config N → Fin N → ℝ}
    (hJmeas : ∀ a b, Measurable (fun Z : Config N => J Z a b))
    (Cj : ℝ) (hCj0 : 0 ≤ Cj)
    (hJbd : ∀ a b (Z : Config N), ‖J Z a b‖ ≤ Cj)
    (hv : ∀ p, p ∈ I → Integrable (fun Z : Config N => v Z p) μ)
    {k : Fin N} (hk : k ∈ I) :
    Integrable (fun Z : Config N =>
      predictionBStar (J Z) I (fun p => v Z p) k) μ := by
  unfold predictionBStar
  refine integrable_finset_sum' I fun p hp => ?_
  have hsumInt : Integrable (fun Z : Config N => v Z k + v Z p) μ :=
    (hv k hk).add (hv p hp)
  have hprod := hsumInt.bdd_mul (hJmeas k p).aestronglyMeasurable
    (Eventually.of_forall fun Z => hJbd k p Z)
  refine hprod.congr (Eventually.of_forall fun Z => ?_)
  ring

lemma m2_measurable_BStarPow
    {N : ℕ} (I : Finset (Fin N))
    {J : Config N → Fin N → Fin N → ℝ} {v : Config N → Fin N → ℝ}
    (hJ : ∀ a b, Measurable (fun Z : Config N => J Z a b))
    (hv : ∀ p, Measurable (fun Z : Config N => v Z p))
    (r : ℕ) :
    ∀ k : Fin N, Measurable (fun Z : Config N =>
      predictionBStarPow (J Z) I r (fun p => v Z p) k) := by
  induction r with
  | zero =>
      intro k
      simpa [predictionBStarPow] using hv k
  | succ r ih =>
      intro k
      let v' : Config N → Fin N → ℝ := fun Z p =>
        predictionBStarPow (J Z) I r (fun q => v Z q) p
      have hv' : ∀ p, Measurable (fun Z : Config N => v' Z p) := fun p => ih p
      have h := m2_measurable_BStar (I := I) (J := J) (v := v') hJ hv' k
      simpa [v', predictionBStarPow] using h

lemma m2_integrable_BStarPow
    {N : ℕ} {μ : Measure (Config N)} (I : Finset (Fin N))
    {J : Config N → Fin N → Fin N → ℝ} {v : Config N → Fin N → ℝ}
    (hJmeas : ∀ a b, Measurable (fun Z : Config N => J Z a b))
    (Cj : ℝ) (hCj0 : 0 ≤ Cj)
    (hJbd : ∀ a b (Z : Config N), ‖J Z a b‖ ≤ Cj)
    (hv : ∀ p, p ∈ I → Integrable (fun Z : Config N => v Z p) μ)
    (r : ℕ) :
    ∀ k, k ∈ I → Integrable (fun Z : Config N =>
      predictionBStarPow (J Z) I r (fun p => v Z p) k) μ := by
  induction r with
  | zero =>
      intro k hk
      simpa [predictionBStarPow] using hv k hk
  | succ r ih =>
      intro k hk
      let v' : Config N → Fin N → ℝ := fun Z p =>
        predictionBStarPow (J Z) I r (fun q => v Z q) p
      have hv' : ∀ p, p ∈ I → Integrable (fun Z : Config N => v' Z p) μ :=
        fun p hp => ih p hp
      have h := m2_integrable_BStar (I := I) (J := J) (v := v')
        hJmeas Cj hCj0 hJbd hv' hk
      simpa [v', predictionBStarPow] using h

/-! ## The `j`-omitted potential and its invariance -/

lemma m2_predictionDelta_eq_noJ_add
    {α : ℝ} {f : ℝ → Phase → ℝ} (s : ℝ) (N : ℕ)
    (j : Fin N) (Z : Config N) (k : Fin N) (hk : k ≠ j) :
    predictionDelta α f s N Z k =
      predictionDeltaNoJ α f s N j Z k +
        (1 / (N : ℝ)) • rieszKernel α (position (Z k) - position (Z j)) := by
  unfold predictionDelta predictionDeltaNoJ newtonAccelNoJ newtonAccel
  have hmem : j ∈ Finset.univ.erase k := by
    rw [Finset.mem_erase]
    exact ⟨hk.symm, Finset.mem_univ j⟩
  have hsplit : (∑ l ∈ Finset.univ.erase k,
        rieszKernel α (position (Z k) - position (Z l))) =
      rieszKernel α (position (Z k) - position (Z j)) +
        ∑ l ∈ (Finset.univ.erase k).erase j,
          rieszKernel α (position (Z k) - position (Z l)) := by
    rw [← Finset.add_sum_erase _ _ hmem]
  rw [hsplit, smul_add]
  abel

lemma m2_measurable_newtonAccelNoJ {α : ℝ} (N : ℕ) (j k : Fin N) :
    Measurable (fun Z : Config N => newtonAccelNoJ α N j Z k) := by
  unfold newtonAccelNoJ
  have hpos : ∀ l : Fin N, Measurable (fun Z : Config N => position (Z l)) :=
    fun l => measurable_fst.comp (measurable_pi_apply l)
  have hterm : ∀ l : Fin N, Measurable (fun Z : Config N =>
      rieszKernel α (position (Z k) - position (Z l))) := by
    intro l
    exact (RieszChaos.Proofs.pr_rieszKernel_measurable α).comp
      ((hpos k).sub (hpos l))
  have hsum : Measurable (fun Z : Config N =>
      ∑ l ∈ (Finset.univ.erase k).erase j,
        rieszKernel α (position (Z k) - position (Z l))) :=
    Finset.measurable_sum _ fun l _ => hterm l
  exact hsum.const_smul ((1 / (N : ℝ)) : ℝ)

lemma m2_measurable_predictionDeltaNoJ_norm
    {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hbase : BaseProfile α T f) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T)
    (N : ℕ) (j k : Fin N) :
    Measurable (fun Z : Config N => ‖predictionDeltaNoJ α f s N j Z k‖) := by
  have hsprof : s ∈ profileTimeInterval T := profileTimeInterval_subset hs
  have hpos : Measurable (fun Z : Config N => position (Z k)) :=
    measurable_fst.comp (measurable_pi_apply k)
  have hfield : Measurable (fun Z : Config N =>
      rieszField α f s (position (Z k))) :=
    (RieszChaos.Proofs.pr_field_measurable hbase.toC2 hsprof).comp hpos
  have hdelta : Measurable (fun Z : Config N => predictionDeltaNoJ α f s N j Z k) := by
    unfold predictionDeltaNoJ
    exact (m2_measurable_newtonAccelNoJ N j k).sub hfield
  exact hdelta.norm

lemma m2_integrable_predictionDeltaNoJ_norm
    {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hbase : BaseProfile α T f) (hα : IsRieszExponent α) (hα2 : α ≤ 2)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T)
    (N : ℕ) (j k : Fin N) (hk : k ≠ j) :
    Integrable (fun Z : Config N => ‖predictionDeltaNoJ α f s N j Z k‖)
      (productLaw f s N) := by
  have hsprof : s ∈ profileTimeInterval T := profileTimeInterval_subset hs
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
  obtain ⟨CΔ, hCΔ0, hΔunif⟩ := m2_predictionDelta_L1_uniform hbase hα hα2
  have hΔfull : Integrable (fun Z : Config N => ‖predictionDelta α f s N Z k‖)
      (productLaw f s N) := (hΔunif s hsprof N k hs).1
  have hKint : Integrable (Function.uncurry (wbpKPair α))
      ((vlasovMeasure f s).prod (vlasovMeasure f s)) :=
    wbpKPair_pair_integrable hbase hα hα2 hsprof
  have hpair : Integrable (fun Z : Config N => wbpKPair α (Z k) (Z j))
      (productLaw f s N) := by
    have h := integrable_pair_eval_of_integrable (μ := vlasovMeasure f s)
      (measurable_wbpKPair_uncurry α) hKint hk
    rw [productLaw_eq_pi]
    simpa only using h
  have hboundfun : Integrable (fun Z : Config N =>
      ‖predictionDelta α f s N Z k‖ + (1 / (N : ℝ)) * wbpKPair α (Z k) (Z j))
      (productLaw f s N) :=
    hΔfull.add (hpair.const_mul _)
  have hmeas : AEStronglyMeasurable
      (fun Z : Config N => ‖predictionDeltaNoJ α f s N j Z k‖)
      (productLaw f s N) :=
    (m2_measurable_predictionDeltaNoJ_norm hbase hs N j k).aestronglyMeasurable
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
