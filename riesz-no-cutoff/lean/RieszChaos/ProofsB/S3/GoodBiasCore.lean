module

public import RieszChaos.ProofsB.S3.GoodForceBounds
public import RieszChaos.Proofs.BeApplyCent

/-!
# Bias bound for the conditional mean of the integrated force

Comparison of `|I| • predictionForcePairMean` with the field integral
`∫_0^u E_{s+r}(X_i^0(r)) dr`, using the S2 conditional mean
`E_k |Q_l - K| ≲ l^{1+d}`, the deterministic cap
`∫_0^u |Q_l| ≲ l^{-1+d}`, and `be_E_eq`.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology InnerProductSpace BigOperators ENNReal

namespace RieszChaos

lemma card_predictionOmitIndex_le_three {N : ℕ} (i j k : Fin N) :
    N ≤ (predictionOmitIndex i j k).card + 3 := by
  classical
  have hEq : predictionOmitIndex i j k = ((Finset.univ.erase i).erase j).erase k := by
    ext l
    simp [predictionOmitIndex]
    tauto
  rw [hEq]
  have h1 : (Finset.univ : Finset (Fin N)).card ≤ (Finset.univ.erase i).card + 1 := by
    by_cases hi : i ∈ (Finset.univ : Finset (Fin N))
    · rw [Finset.card_erase_of_mem hi, Finset.card_univ, Fintype.card_fin]
      have := i.isLt
      omega
    · simp [Finset.erase_eq_of_notMem hi]
  have h2 : (Finset.univ.erase i).card ≤ ((Finset.univ.erase i).erase j).card + 1 := by
    by_cases hj : j ∈ Finset.univ.erase i
    · rw [Finset.card_erase_of_mem hj]; omega
    · simp [Finset.erase_eq_of_notMem hj]
  have h3 : ((Finset.univ.erase i).erase j).card ≤
      (((Finset.univ.erase i).erase j).erase k).card + 1 := by
    by_cases hk : k ∈ (Finset.univ.erase i).erase j
    · rw [Finset.card_erase_of_mem hk]; omega
    · simp [Finset.erase_eq_of_notMem hk]
  simp only [Finset.card_univ, Fintype.card_fin] at h1
  omega

lemma card_predictionOmitIndex_le_univ {N : ℕ} (i j k : Fin N) :
    (predictionOmitIndex i j k).card ≤ N :=
  le_trans (Finset.card_le_univ _) (by simp)

lemma predictionOmitIndex_coeff_abs_le {N : ℕ} (i j k : Fin N) (hN : 1 ≤ N) :
    |((predictionOmitIndex i j k).card : ℝ) / (N : ℝ) - 1| ≤ 3 / (N : ℝ) := by
  have h1 := card_predictionOmitIndex_le_three i j k
  have h2 := card_predictionOmitIndex_le_univ i j k
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hle1 : ((predictionOmitIndex i j k).card : ℝ) ≤ N := by exact_mod_cast h2
  have hle2 : (N : ℝ) ≤ (predictionOmitIndex i j k).card + 3 := by exact_mod_cast h1
  have hdiff_nonneg : 0 ≤ (N : ℝ) - (predictionOmitIndex i j k).card := by linarith
  have hdiff_le : (N : ℝ) - (predictionOmitIndex i j k).card ≤ 3 := by linarith
  rw [show ((predictionOmitIndex i j k).card : ℝ) / (N : ℝ) - 1 =
      -(((N : ℝ) - (predictionOmitIndex i j k).card) / (N : ℝ)) by
    field_simp [ne_of_gt hNpos]; ring]
  rw [abs_neg, abs_of_nonneg (div_nonneg hdiff_nonneg hNpos.le)]
  exact div_le_div_of_nonneg_right hdiff_le hNpos.le

lemma measurable_predictionQ_relative_phase (α : ℝ) {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    (row : ScalesRow) (N : ℕ) (lval : ℝ)
    {T : ℝ} {f : ℝ → Phase → ℝ} (flow : IndependentVlasovFlow α T f) (s : ℝ) (z : Phase) :
    Measurable (fun p : ℝ × Phase =>
      predictionQ α χ row N lval
        (position (independentRel flow.Φ s p.1 z p.2))
        (velocity (independentRel flow.Φ s p.1 z p.2))) := by
  have hleft : Measurable (fun p : ℝ × Phase => flow.Φ (s + p.1) s z) := by
    have hm : Measurable (fun p : ℝ × Phase => ((s + p.1, s), z)) :=
      ((measurable_const.add measurable_fst).prodMk measurable_const).prodMk measurable_const
    exact flow.measurable.comp hm
  have hright : Measurable (fun p : ℝ × Phase => flow.Φ (s + p.1) s p.2) := by
    have hm : Measurable (fun p : ℝ × Phase => ((s + p.1, s), p.2)) :=
      ((measurable_const.add measurable_fst).prodMk measurable_const).prodMk measurable_snd
    exact flow.measurable.comp hm
  have hrel : Measurable (fun p : ℝ × Phase =>
      independentRel flow.Φ s p.1 z p.2) := hleft.sub hright
  have hpair : Measurable (fun p : ℝ × Phase =>
      (position (independentRel flow.Φ s p.1 z p.2),
       velocity (independentRel flow.Φ s p.1 z p.2))) :=
    (measurable_fst.comp hrel).prodMk (measurable_snd.comp hrel)
  exact (measurable_predictionQ (α := α) hχ row N lval).comp hpair

set_option maxHeartbeats 600000 in
/-- Representation of the conditional mean of one integrated force
summand as a time integral of the spatial conditional mean. -/
lemma predictionForcePairMean_eq_time_integral {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hbase : BaseProfile α T f) (flow : IndependentVlasovFlow α T f)
    (hframe : IsVlasovFrame α T f flow.Φ) (hT : 0 < T)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) (row : ScalesRow) (hrow : IsSignScaleRow row)
    {N : ℕ} (hN : 1 ≤ N) {lval : ℝ} (hl : 0 < lval)
    {s u : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T)
    (hu : u ∈ Set.Icc (0 : ℝ) (signH row N))
    {C_Q : ℝ} (hCQ : 0 ≤ C_Q)
    (hQb : ∀ Y W : Pos, ‖predictionQ α χ row N lval Y W‖ ≤ C_Q * lval ^ (-2 : ℝ))
    (z : Phase) :
    predictionForcePairMean α χ row N lval flow.Φ s u (vlasovMeasure f s) z =
      (1 / (N : ℝ)) • ∫ r in (0 : ℝ)..u,
        ∫ y : Phase, predictionQ α χ row N lval
          (position (independentPath flow.Φ s r z) - position y)
          (velocity (independentPath flow.Φ s r z) - velocity y)
          ∂(vlasovMeasure f (s + r)) := by
  have hhpos : 0 < signH row N := signH_pos row hN
  have hh1 : signH row N ≤ 1 := signH_le_one (row := row) hrow hN
  have hsprof : s ∈ profileTimeInterval T := profileTimeInterval_subset hs
  haveI hprob : IsProbabilityMeasure (vlasovMeasure f s) :=
    hbase.isProbabilityMeasure_vlasovMeasure hframe hsprof
  haveI hfin : IsFiniteMeasure (vlasovMeasure f s) :=
    ⟨by rw [measure_univ]; exact ENNReal.one_lt_top⟩
  let Qrel : ℝ → Phase → Pos := fun r z' =>
    predictionQ α χ row N lval
      (position (independentRel flow.Φ s r z z'))
      (velocity (independentRel flow.Φ s r z z'))
  have hQmeas : Measurable (fun p : ℝ × Phase => Qrel p.1 p.2) := by
    simpa [Qrel] using measurable_predictionQ_relative_phase α hχ row N lval flow s z
  have hInt : Integrable (Function.uncurry Qrel)
      ((volume.restrict (Set.uIoc (0 : ℝ) u)).prod (vlasovMeasure f s)) := by
    have hvol : IsFiniteMeasure (volume.restrict (Set.uIoc (0 : ℝ) u)) := by
      rw [Set.uIoc_of_le hu.1]
      exact Real.isFiniteMeasure_restrict_Ioc (0 : ℝ) u
    haveI hprod : IsFiniteMeasure
        ((volume.restrict (Set.uIoc (0 : ℝ) u)).prod (vlasovMeasure f s)) := by
      infer_instance
    refine Integrable.of_bound hQmeas.aestronglyMeasurable (C_Q * lval ^ (-2 : ℝ)) ?_
    filter_upwards with q
    change ‖Qrel q.1 q.2‖ ≤ C_Q * lval ^ (-2 : ℝ)
    exact hQb _ _
  have hswap := intervalIntegral_integral_swap (f := Qrel) hInt
  -- pull out the `1/N` factor
  have hpull : predictionForcePairMean α χ row N lval flow.Φ s u (vlasovMeasure f s) z =
      (1 / (N : ℝ)) • ∫ z' : Phase, (∫ r in (0 : ℝ)..u, Qrel r z') ∂(vlasovMeasure f s) := by
    unfold predictionForcePairMean predictionForcePair
    rw [integral_smul]
  rw [hpull, ← hswap]
  congr 1
  apply intervalIntegral.integral_congr
  intro r hr
  rw [Set.uIcc_of_le hu.1] at hr
  have hr1 : r ≤ 1 := le_trans (le_trans hr.2 hu.2) hh1
  have hsu : s + r ∈ profileTimeInterval T :=
    s_add_mem_profileTimeInterval hs ⟨hr.1, hr1⟩
  let ψ : Phase := independentPath flow.Φ s r z
  have hψ : ψ = flow.Φ (s + r) s z := rfl
  let g : Phase → Pos := fun y =>
    predictionQ α χ row N lval
      (position (ψ - y)) (velocity (ψ - y))
  have hgmeas : AEStronglyMeasurable g (vlasovMeasure f (s + r)) := by
    have hcont : Continuous g := by
      have hy : Continuous (fun y : Phase => ψ - y) := continuous_const.sub continuous_id
      have hpair : Continuous (fun y : Phase =>
          (position (ψ - y), velocity (ψ - y))) :=
        (continuous_fst.comp hy).prodMk (continuous_snd.comp hy)
      exact (continuous_predictionQ (α := α) hχ row N lval).comp hpair
    exact hcont.measurable.aestronglyMeasurable
  have hcomp := integral_comp_flow_ts hframe hT hsprof hsu hgmeas
  have hrew : (∫ z' : Phase, Qrel r z' ∂(vlasovMeasure f s)) =
      ∫ y : Phase, predictionQ α χ row N lval
        (position (independentPath flow.Φ s r z) - position y)
        (velocity (independentPath flow.Φ s r z) - velocity y)
        ∂(vlasovMeasure f (s + r)) := by
    have hcomp' : (∫ z' : Phase, g (flow.Φ (s + r) s z') ∂(vlasovMeasure f s)) =
        ∫ y : Phase, g y ∂(vlasovMeasure f (s + r)) := hcomp
    calc (∫ z' : Phase, Qrel r z' ∂(vlasovMeasure f s))
        = ∫ z' : Phase, g (flow.Φ (s + r) s z') ∂(vlasovMeasure f s) := by
          apply integral_congr_ae
          filter_upwards with z'
          simp [Qrel, g, ψ, independentRel, independentPath]
      _ = ∫ y : Phase, g y ∂(vlasovMeasure f (s + r)) := hcomp'
      _ = _ := rfl
  exact hrew


end RieszChaos
