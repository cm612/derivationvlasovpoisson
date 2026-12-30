module

public import RieszChaos.ProofsB.S10.OneRow.M1DeltaPointwise

/-!
# `L^{4/3}` and `L^1` bounds of `allRTailDeltaMean`

Uses the single-discrepancy estimate of `M1DeltaPointwise` and the uniform
`L^1` and `L^{4/3}` bare-kernel pair bounds to bound the discrepancy mean
row uniformly in `N` and `i ≠ j`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal Topology

namespace RieszChaos.ProofsB.S10.M1

open RieszChaos
open RieszChaos.ProofsB
open RieszChaos.ProofsB.S10
open RieszChaos.ProofsB.S10.R1

lemma Kforce_pair_L1_le
    {α T : ℝ} {f : ℝ → Phase → ℝ} {flow : IndependentVlasovFlow α T f}
    (hbase : BaseProfile α T f) (hframe : IsVlasovFrame α T f flow.Φ)
    (hα : IsRieszExponent α) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T) :
    ∃ CK : ℝ, 0 ≤ CK ∧ ∀ (N : ℕ) (a b : Fin N), a ≠ b →
      ∫⁻ Z : Config N, ENNReal.ofReal (Kforce α (Z a) (Z b))
          ∂(productLaw f s N) ≤ ENNReal.ofReal CK := by
  obtain ⟨CK, hCK0, hCK⟩ :=
    indd_mu_kernel_bound (Φ := flow.Φ) hα hbase hframe
      (profileTimeInterval_subset hs)
  refine ⟨CK, hCK0, ?_⟩
  intro N a b hab
  have hprob : IsProbabilityMeasure (vlasovMeasure f s) :=
    isProbabilityMeasure_vlasovMeasure_of_base hbase (profileTimeInterval_subset hs)
  let F : Phase → Phase → ℝ≥0∞ := fun z c => ENNReal.ofReal (Kforce α z c)
  have hFmeas : Measurable (Function.uncurry F) := by
    have hpos : Measurable (fun p : Phase × Phase => position p.1 - position p.2) := by
      have hposproj : Measurable (fun z : Phase => position z) := measurable_fst
      exact (hposproj.comp measurable_fst).sub (hposproj.comp measurable_snd)
    have hnorm : Measurable (fun p : Phase × Phase =>
        ENNReal.ofReal ‖rieszKernel α (position p.1 - position p.2)‖) :=
      (((RieszChaos.Proofs.pr_rieszKernel_measurable _).comp hpos).norm).ennreal_ofReal
    have hEq : Function.uncurry F = fun p : Phase × Phase =>
        ENNReal.ofReal ‖rieszKernel α (position p.1 - position p.2)‖ := by
      funext p
      simp only [Function.uncurry, F, Kforce]
    rw [hEq]
    exact hnorm
  have hFA : ∀ c : Phase, ∫⁻ z : Phase, F z c ∂(vlasovMeasure f s) ≤ ENNReal.ofReal CK := by
    intro c
    have hEq : (fun z : Phase => F z c) =
        fun z : Phase => ENNReal.ofReal
          ‖rieszKernel α (position c - position z)‖ := by
      funext z
      simp only [F, Kforce]
      rw [RieszChaos.Proofs.be_K_norm_comm α (position z) (position c)]
    rw [hEq]
    exact hCK (position c)
  exact productLaw_left_le (f := f) (s := s) (N := N) (Ne.symm hab) F hFmeas hFA

/-- `L^{4/3}` lintegral bound of `allRTailDeltaMean`, uniform in `N` and
`i ≠ j`. -/
lemma allRTailDeltaMean_rpow43_lintegral_le
    {α T : ℝ} {f : ℝ → Phase → ℝ} {flow : IndependentVlasovFlow α T f}
    (hbase : BaseProfile α T f) (hframe : IsVlasovFrame α T f flow.Φ)
    (hα : IsRieszExponent α) (hα2 : α ≤ 2)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T) :
    ∃ Cd : ℝ, 0 ≤ Cd ∧ ∀ (N : ℕ) (_hN : 1 ≤ N) (i j : Fin N),
      ∫⁻ Z : Config N,
          ENNReal.ofReal
            ((allRTailDeltaMean (T := T) (f := f) α s N i j Z) ^ (4 / 3 : ℝ))
          ∂(productLaw f s N) ≤ ENNReal.ofReal Cd := by
  classical
  obtain ⟨Kr, hKr0, hKr⟩ := Kforce_rpow43_pair_le hbase hα hα2
  obtain ⟨Cfield, hCfield0, hfield⟩ :=
    indd_field_bound (Φ := flow.Φ) hα hbase hframe (profileTimeInterval_subset hs)
  refine ⟨2 ^ (1 / 3 : ℝ) * (Kr + Cfield ^ (4 / 3 : ℝ)), by positivity, ?_⟩
  intro N hN i j
  let μ := productLaw f s N
  let I := predictionIndexSet i j
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt hN)
  haveI hprob : IsProbabilityMeasure μ := by
    haveI : IsProbabilityMeasure (oneParticleMeasure (f s)) :=
      hbase.isProbabilityMeasure_vlasovMeasure hframe (profileTimeInterval_subset hs)
    exact isProbabilityMeasure_productLaw (f := f) (t := s) (N := N) inferInstance
  have hpair : ∀ a b : Fin N, a ≠ b →
      ∫⁻ Z : Config N, ENNReal.ofReal ((Kforce α (Z a) (Z b)) ^ (4 / 3 : ℝ))
          ∂μ ≤ ENNReal.ofReal Kr := by
    intro a b hab
    exact hKr s (profileTimeInterval_subset hs) N a b hab
  have hk_bound : ∀ k : Fin N,
      ∫⁻ Z : Config N,
        ENNReal.ofReal ((‖predictionDelta α f s N Z k‖) ^ (4 / 3 : ℝ)) ∂μ ≤
        ENNReal.ofReal (2 ^ (1 / 3 : ℝ) * (Kr + Cfield ^ (4 / 3 : ℝ))) := by
    intro k
    exact predictionDelta_rpow43_lintegral_le (T := T) (f := f) (flow := flow)
      (s := s) hbase hframe hs hN k hKr0 hCfield0 hfield hpair
  have hmeas_delta : ∀ k : Fin N, Measurable (fun Z : Config N =>
      ENNReal.ofReal ((‖predictionDelta α f s N Z k‖) ^ (4 / 3 : ℝ))) := by
    intro k
    have hcont : Continuous (fun x : ℝ => x ^ (4 / 3 : ℝ)) :=
      Real.continuous_rpow_const (by norm_num)
    exact (hcont.measurable.comp (measurable_predictionDelta_norm hbase hs N k)).ennreal_ofReal
  have hcardI : (I.card : ℝ) ≤ (N : ℝ) := by
    have := Finset.card_le_univ I
    simpa using (Nat.cast_le.mpr this :
      (I.card : ℝ) ≤ ((Finset.univ : Finset (Fin N)).card : ℝ))
  have hpow : (1 / (N : ℝ)) ^ (4 / 3 : ℝ) * (N : ℝ) ^ (1 / 3 : ℝ) = (N : ℝ)⁻¹ := by
    rw [one_div, Real.inv_rpow hNpos.le, ← Real.rpow_neg hNpos.le (4 / 3 : ℝ),
      ← Real.rpow_add hNpos]
    norm_num
    exact Real.rpow_neg_one _
  have hmean_pow : ∀ Z : Config N,
      (allRTailDeltaMean (T := T) (f := f) α s N i j Z) ^ (4 / 3 : ℝ) ≤
        (N : ℝ)⁻¹ * ∑ k ∈ I, (‖predictionDelta α f s N Z k‖) ^ (4 / 3 : ℝ) := by
    intro Z
    have hSnn : 0 ≤ ∑ k ∈ I, ‖predictionDelta α f s N Z k‖ :=
      Finset.sum_nonneg fun k _ => norm_nonneg _
    have h1 : (allRTailDeltaMean (T := T) (f := f) α s N i j Z) ^ (4 / 3 : ℝ) =
        (1 / (N : ℝ)) ^ (4 / 3 : ℝ) *
          (∑ k ∈ I, ‖predictionDelta α f s N Z k‖) ^ (4 / 3 : ℝ) := by
      unfold allRTailDeltaMean predictionRowMean
      rw [Real.mul_rpow (by positivity) hSnn]
    rw [h1]
    have h2 : (∑ k ∈ I, ‖predictionDelta α f s N Z k‖) ^ (4 / 3 : ℝ) ≤
        (I.card : ℝ) ^ (1 / 3 : ℝ) *
          ∑ k ∈ I, (‖predictionDelta α f s N Z k‖) ^ (4 / 3 : ℝ) :=
      rpow43_finset_sum_le I (fun k => ‖predictionDelta α f s N Z k‖)
        (fun k _ => norm_nonneg _)
    have h3 : (I.card : ℝ) ^ (1 / 3 : ℝ) ≤ (N : ℝ) ^ (1 / 3 : ℝ) :=
      Real.rpow_le_rpow (by positivity) hcardI (by norm_num)
    have hsum_nn : 0 ≤ ∑ k ∈ I, (‖predictionDelta α f s N Z k‖) ^ (4 / 3 : ℝ) :=
      Finset.sum_nonneg fun k _ => Real.rpow_nonneg (norm_nonneg _) _
    have h4 : (∑ k ∈ I, ‖predictionDelta α f s N Z k‖) ^ (4 / 3 : ℝ) ≤
        (N : ℝ) ^ (1 / 3 : ℝ) *
          ∑ k ∈ I, (‖predictionDelta α f s N Z k‖) ^ (4 / 3 : ℝ) :=
      le_trans h2 (mul_le_mul_of_nonneg_right h3 hsum_nn)
    calc (1 / (N : ℝ)) ^ (4 / 3 : ℝ) *
          (∑ k ∈ I, ‖predictionDelta α f s N Z k‖) ^ (4 / 3 : ℝ)
        ≤ (1 / (N : ℝ)) ^ (4 / 3 : ℝ) *
            ((N : ℝ) ^ (1 / 3 : ℝ) *
              ∑ k ∈ I, (‖predictionDelta α f s N Z k‖) ^ (4 / 3 : ℝ)) :=
          mul_le_mul_of_nonneg_left h4 (by positivity)
      _ = ((1 / (N : ℝ)) ^ (4 / 3 : ℝ) * (N : ℝ) ^ (1 / 3 : ℝ)) *
            ∑ k ∈ I, (‖predictionDelta α f s N Z k‖) ^ (4 / 3 : ℝ) := by ring
      _ = (N : ℝ)⁻¹ * ∑ k ∈ I, (‖predictionDelta α f s N Z k‖) ^ (4 / 3 : ℝ) := by
          rw [hpow]
  have hsum_meas : Measurable (fun Z : Config N =>
      ∑ k ∈ I, ENNReal.ofReal ((‖predictionDelta α f s N Z k‖) ^ (4 / 3 : ℝ))) :=
    Finset.measurable_sum I fun k _ => hmeas_delta k
  have hcard_inv : (N : ℝ)⁻¹ * (I.card : ℝ) ≤ 1 := by
    have : (I.card : ℝ) / (N : ℝ) ≤ 1 := (div_le_one hNpos).mpr hcardI
    simpa [div_eq_mul_inv, mul_comm] using this
  have hCd0 : 0 ≤ 2 ^ (1 / 3 : ℝ) * (Kr + Cfield ^ (4 / 3 : ℝ)) := by positivity
  calc ∫⁻ Z : Config N,
        ENNReal.ofReal
          ((allRTailDeltaMean (T := T) (f := f) α s N i j Z) ^ (4 / 3 : ℝ)) ∂μ
      ≤ ∫⁻ Z : Config N, ENNReal.ofReal
          ((N : ℝ)⁻¹ * ∑ k ∈ I, (‖predictionDelta α f s N Z k‖) ^ (4 / 3 : ℝ)) ∂μ := by
        refine lintegral_mono fun Z => ENNReal.ofReal_le_ofReal ?_
        exact hmean_pow Z
    _ = ENNReal.ofReal (N : ℝ)⁻¹ *
        ∫⁻ Z : Config N,
          ∑ k ∈ I, ENNReal.ofReal ((‖predictionDelta α f s N Z k‖) ^ (4 / 3 : ℝ)) ∂μ := by
        have hEq : (fun Z : Config N => ENNReal.ofReal
            ((N : ℝ)⁻¹ * ∑ k ∈ I, (‖predictionDelta α f s N Z k‖) ^ (4 / 3 : ℝ))) =
            fun Z => ENNReal.ofReal (N : ℝ)⁻¹ *
              ∑ k ∈ I, ENNReal.ofReal ((‖predictionDelta α f s N Z k‖) ^ (4 / 3 : ℝ)) := by
          funext Z
          rw [ENNReal.ofReal_mul (by positivity),
            ENNReal.ofReal_sum_of_nonneg
              (fun k _ => Real.rpow_nonneg (norm_nonneg _) _)]
        rw [hEq]
        exact lintegral_const_mul _ hsum_meas
    _ = ENNReal.ofReal (N : ℝ)⁻¹ *
          ∑ k ∈ I, ∫⁻ Z : Config N,
            ENNReal.ofReal ((‖predictionDelta α f s N Z k‖) ^ (4 / 3 : ℝ)) ∂μ := by
        rw [lintegral_finsetSum I (fun k _ => hmeas_delta k)]
    _ ≤ ENNReal.ofReal (N : ℝ)⁻¹ * ENNReal.ofReal
          ((I.card : ℝ) * (2 ^ (1 / 3 : ℝ) * (Kr + Cfield ^ (4 / 3 : ℝ)))) := by
        refine mul_le_mul_of_nonneg_left ?_ zero_le
        calc ∑ k ∈ I, ∫⁻ Z : Config N,
              ENNReal.ofReal ((‖predictionDelta α f s N Z k‖) ^ (4 / 3 : ℝ)) ∂μ
            ≤ ∑ _k ∈ I, ENNReal.ofReal
                (2 ^ (1 / 3 : ℝ) * (Kr + Cfield ^ (4 / 3 : ℝ))) :=
              Finset.sum_le_sum fun k _ => hk_bound k
          _ = ENNReal.ofReal ((I.card : ℝ) *
                (2 ^ (1 / 3 : ℝ) * (Kr + Cfield ^ (4 / 3 : ℝ)))) := by
              rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
                ← ENNReal.ofReal_mul (by positivity)]
    _ = ENNReal.ofReal ((N : ℝ)⁻¹ * ((I.card : ℝ) *
          (2 ^ (1 / 3 : ℝ) * (Kr + Cfield ^ (4 / 3 : ℝ))))) := by
        rw [← ENNReal.ofReal_mul (by positivity)]
    _ ≤ ENNReal.ofReal (2 ^ (1 / 3 : ℝ) * (Kr + Cfield ^ (4 / 3 : ℝ))) := by
        refine ENNReal.ofReal_le_ofReal ?_
        nlinarith [hcard_inv, hCd0]

end RieszChaos.ProofsB.S10.M1
