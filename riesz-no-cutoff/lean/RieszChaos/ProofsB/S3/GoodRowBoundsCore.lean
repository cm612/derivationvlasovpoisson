module

public import RieszChaos.ProofsB.S3.GoodMain

/-!
# S3 row probability bounds

The two row concentration estimates behind `eq:good`: a scalar Bernstein
bound for the row sum `∑ H^l_{ik}` and a vector Bernstein bound for the
centred integrated force at a fixed offset `u`.  Both are stated for a
fixed row, radius and centre, with the deterministic numerical bounds
supplied as explicit hypotheses from `GoodMain.eventual_cond*`.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology InnerProductSpace BigOperators ENNReal

namespace RieszChaos

lemma predictionHSum_full_eq_pair (row : ScalesRow) (N : ℕ) (lval : ℝ)
    (Φ : ℝ → ℝ → Phase → Phase) (s : ℝ) (i : Fin N) (Z : Config N) :
    predictionHSum row N lval Φ s i i i Z =
      ∑ l ∈ Finset.univ.erase i, predictionHPair row N lval Φ s (Z i) (Z l) := by
  rw [predictionHSum, predictionOmitIndex_self]
  exact Finset.sum_congr rfl fun l _ => rfl

/-- Scalar Bernstein bound for the full row sum `∑_{k ≠ i} H^l_{ik}`. -/
lemma row_H_bad_prob_le {α T : ℝ} {f : ℝ → Phase → ℝ}
    {flow : IndependentVlasovFlow α T f} (hbase : BaseProfile α T f)
    (hframe : IsVlasovFrame α T f flow.Φ) (hT : 0 < T)
    (row : ScalesRow) (hrow : IsSignScaleRow row)
    {N : ℕ} (hN : 1 ≤ N) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T)
    (j : Fin 2) (i : Fin N)
    {CMmean CM : ℝ} (hCMmean : 0 ≤ CMmean) (hCM : 0 ≤ CM)
    (hM : ∀ t ∈ profileTimeInterval T, ∀ ξ : Phase,
      ∫ z : Phase, predictionM row N (predictionRadii row N j)
          (position (ξ - z)) (velocity (ξ - z)) ∂(vlasovMeasure f t)
        ≤ CMmean * (N : ℝ) ^ predEta)
    (hcapM : ∀ z z' : Phase,
      ∫ u in (0 : ℝ)..(signH row N),
          predictionM row N (predictionRadii row N j)
            (position (independentRel flow.Φ s u z z'))
            (velocity (independentRel flow.Φ s u z z'))
        ≤ CM * (predictionRadii row N j) ^ (-2 + (row.d : ℝ)))
    (h1 : CMmean * (N : ℝ) ^ predEta * (signH row N) ^ 2 ≤
      predictionTarget row N j / 8)
    (h2 : CM * (N : ℝ) ^ predDelta * (signH row N / (N : ℝ)) *
        (predictionRadii row N j) ^ (-2 + (row.d : ℝ)) ≤
      predictionTarget row N j / 16)
    (h3 : (N : ℝ) ^ predDelta * (signH row N / (N : ℝ)) ≤
      predictionTarget row N j / 16) :
    (productLaw f s N).real
      {Z : Config N | predictionTarget row N j / 2 <
        predictionHSum row N (predictionRadii row N j) flow.Φ s i i i Z}
      ≤ Real.exp (-(N : ℝ) ^ predDelta) := by
  have hsprof : s ∈ profileTimeInterval T := profileTimeInterval_subset hs
  haveI hprob : IsProbabilityMeasure (vlasovMeasure f s) :=
    hbase.isProbabilityMeasure_vlasovMeasure hframe hsprof
  have hNpos : 0 < (N : ℝ) := by exact_mod_cast hN
  have hHpos : 0 < signH row N := signH_pos row hN
  let lval : ℝ := predictionRadii row N j
  have hl : 0 < lval := predictionRadii_pos row hN j
  have hlh : lval ≤ signH row N := predictionRadii_le_signH row hrow hN j
  let b : ℝ := (signH row N / (N : ℝ)) * (CM * lval ^ (-2 + (row.d : ℝ))) +
    signH row N / (N : ℝ)
  have hb : 0 < b := by
    have h1' : 0 < signH row N / (N : ℝ) := div_pos hHpos hNpos
    have h2' : 0 ≤ (signH row N / (N : ℝ)) * (CM * lval ^ (-2 + (row.d : ℝ))) := by
      apply mul_nonneg (div_nonneg hHpos.le hNpos.le)
      exact mul_nonneg hCM (Real.rpow_nonneg hl.le _)
    dsimp [b]
    linarith
  let hpair : Phase → Phase → ℝ := fun z z' =>
    predictionHPair row N lval flow.Φ s z z'
  have hh : Measurable (Function.uncurry hpair) := by
    show Measurable (fun p : Phase × Phase =>
      predictionHPair row N lval flow.Φ s p.1 p.2)
    exact measurable_predictionHPair row N lval flow s
  have h0 : ∀ z z', hpair z z' ∈ Set.Icc (0 : ℝ) b := by
    intro z z'
    refine ⟨predictionHPair_nonneg row hN hl flow.Φ s z z', ?_⟩
    have hup : hpair z z' ≤ (signH row N / (N : ℝ)) *
        (CM * lval ^ (-2 + (row.d : ℝ))) :=
      predictionHPair_le_of_caps row hN lval flow.Φ s z z' (hcapM z z')
    have hsplit : 0 ≤ signH row N / (N : ℝ) := div_nonneg hHpos.le hNpos.le
    dsimp [b, hpair] at *
    linarith
  let t : ℝ := (N : ℝ) ^ predDelta
  have ht : 0 ≤ t := Real.rpow_nonneg hNpos.le _
  have hbern := row_bernstein_nonneg_pi (vlasovMeasure f s) i hpair b hb hh h0 t ht
  -- mean bound for the row pair
  have hmean_one : ∀ z : Phase,
      ∫ z', hpair z z' ∂(vlasovMeasure f s) ≤
        (signH row N / (N : ℝ)) * (CMmean * (N : ℝ) ^ predEta * signH row N) := by
    intro z
    exact integral_predictionHPair_le hbase flow hframe hT row hrow hN hl hlh s hs
      (predEta_pos.le) hCMmean hM z
  have hpair_sum_eq : ∀ Z : Config N,
      predictionHSum row N lval flow.Φ s i i i Z =
        ∑ l ∈ Finset.univ.erase i, hpair (Z i) (Z l) :=
    fun Z => predictionHSum_full_eq_pair row N lval flow.Φ s i Z
  -- deterministic bound of the Bernstein threshold
  have hthreshold : ∀ Z : Config N,
      2 * (((N - 1 : ℕ) : ℝ) * ∫ z', hpair (Z i) z' ∂(vlasovMeasure f s) +
          t * b) ≤ predictionTarget row N j / 2 := by
    intro Z
    have hm0 : 0 ≤ ∫ z', hpair (Z i) z' ∂(vlasovMeasure f s) :=
      integral_nonneg fun z' => predictionHPair_nonneg row hN hl flow.Φ s (Z i) z'
    have hm := hmean_one (Z i)
    have hNm1 : (((N - 1 : ℕ) : ℝ)) ≤ (N : ℝ) := by
      have : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
        rw [Nat.cast_sub hN]
        simp
      linarith
    have hmean_bound : (((N - 1 : ℕ) : ℝ)) *
        ∫ z', hpair (Z i) z' ∂(vlasovMeasure f s) ≤
        CMmean * (N : ℝ) ^ predEta * (signH row N) ^ 2 := by
      have hpair_mean_nonneg : 0 ≤ ∫ z', hpair (Z i) z' ∂(vlasovMeasure f s) := hm0
      calc (((N - 1 : ℕ) : ℝ)) * ∫ z', hpair (Z i) z' ∂(vlasovMeasure f s)
          ≤ (N : ℝ) * ∫ z', hpair (Z i) z' ∂(vlasovMeasure f s) :=
            mul_le_mul_of_nonneg_right hNm1 hm0
        _ ≤ (N : ℝ) * ((signH row N / (N : ℝ)) *
              (CMmean * (N : ℝ) ^ predEta * signH row N)) := by
            gcongr
        _ = CMmean * (N : ℝ) ^ predEta * (signH row N) ^ 2 := by
            field_simp [hNpos.ne']
    have ht_b : t * b = CM * (N : ℝ) ^ predDelta * (signH row N / (N : ℝ)) *
          lval ^ (-2 + (row.d : ℝ)) +
        (N : ℝ) ^ predDelta * (signH row N / (N : ℝ)) := by
      dsimp [t, b]
      ring
    have hterm1 : CM * (N : ℝ) ^ predDelta * (signH row N / (N : ℝ)) *
          lval ^ (-2 + (row.d : ℝ)) ≤ predictionTarget row N j / 16 := h2
    have hterm2 : (N : ℝ) ^ predDelta * (signH row N / (N : ℝ)) ≤
        predictionTarget row N j / 16 := h3
    have hmean_le := le_trans hmean_bound h1
    have htb_le : t * b ≤ predictionTarget row N j / 8 := by
      rw [ht_b]
      linarith
    have hsum_le : (((N - 1 : ℕ) : ℝ) * ∫ z', hpair (Z i) z' ∂(vlasovMeasure f s) +
        t * b) ≤ predictionTarget row N j / 4 := by
      linarith
    have := mul_le_mul_of_nonneg_left hsum_le (by norm_num : (0 : ℝ) ≤ 2)
    linarith
  -- inclusion of the bad set in the Bernstein event
  have hsub : {Z : Config N | predictionTarget row N j / 2 <
        predictionHSum row N (predictionRadii row N j) flow.Φ s i i i Z} ⊆
      {Z : Config N | 2 * (((N - 1 : ℕ) : ℝ) *
            ∫ z', hpair (Z i) z' ∂(vlasovMeasure f s) + t * b) ≤
        ∑ j ∈ Finset.univ.erase i, hpair (Z i) (Z j)} := by
    intro Z hZ
    have hZ' : predictionTarget row N j / 2 <
        ∑ l ∈ Finset.univ.erase i, hpair (Z i) (Z l) := by
      simpa [hpair, lval, predictionHSum_full_eq_pair] using hZ
    exact le_trans (hthreshold Z) hZ'.le
  have hreal := real_le_of_measure_le_ofReal (Real.exp_pos (-t)).le hbern
  haveI hprodPi : IsProbabilityMeasure (Measure.pi (fun _ : Fin N => vlasovMeasure f s)) :=
    inferInstance
  rw [productLaw_eq_pi]
  have hfin : (Measure.pi (fun _ : Fin N => vlasovMeasure f s))
      {Z : Config N | 2 * (((N - 1 : ℕ) : ℝ) *
            ∫ z', hpair (Z i) z' ∂(vlasovMeasure f s) + t * b) ≤
        ∑ j ∈ Finset.univ.erase i, hpair (Z i) (Z j)} ≠ ⊤ :=
    measure_ne_top _ _
  have hpi := measureReal_mono hsub hfin
  refine le_trans hpi ?_
  simpa [t] using hreal


end RieszChaos
