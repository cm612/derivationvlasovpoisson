module

public import RieszChaos.ProofsB.S5.SharpScale.SharpUnconditional

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal

namespace RieszChaos.ProofsB.S5Additive

open RieszChaos
open RieszChaos.ProofsB.S10
open RieszChaos.ProofsB.S11
/-- Unconditional row-mean bound for the `s > 0` sharp remainder
`R_p = C2 * signH * (1 + |v_p|)`: the full product-law integral of
`B_1^* (B_0^*)^{n-1} R` is eventually `≤ Cst * C2 * signH * N^{-99}`
for every pair `i, j`. -/
theorem sharpPropRemainder_rowMean_unconditional_time
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {flow : IndependentVlasovFlow α T f} {s : ℝ} {n : ℕ}
    (hα : IsRieszExponent α) (hα2 : α ≤ maxSubcriticalAlpha)
    (hbase : BaseProfile α T f) (hχ : SmoothCutoff χ)
    (hframe : IsVlasovFrame α T f flow.Φ)
    (hrow : IsSignScaleRow row)
    (hs : s ∈ Set.Icc (0 : ℝ) T) (hn : 2 ≤ n)
    (hexp : predictionA1 row + predictionKappa +
      (-predictionA0 row + predictionKappa) * ((n : ℝ) - 1) < -100) :
    ∀ C2 : ℝ, 0 ≤ C2 → ∃ Cst : ℝ, 0 ≤ Cst ∧
      ∀ᶠ N : ℕ in atTop, ∀ (i j : Fin N),
        (∫ Z : Config N,
          sharpPropRemainderMean α (row := row) flow s (n := n) i j
            (fun p => sharpRemainderTime row N C2 Z p) Z
          ∂(productLaw f s N)) ≤
          Cst * C2 * signH row N * (N : ℝ) ^ (-99 : ℝ) := by
  intro C2 hC2
  obtain ⟨M2, hM20, hM2all⟩ := exists_productLaw_sum_one_add_velocity_sq_le hbase
  obtain ⟨Mt, hMt0, hMtmoment⟩ := productLaw_timeSharp_remainder_integral_le hbase row
  let D : ℝ := 2 * (allRBadExp row * (n : ℝ)) + 200
  have hprob_ev := prediction_good_probability hα hα2 hbase hframe hχ hs D
  have htarget := eventually_target_prod_mul_le_rpow (row := row) hrow hn
    (K := 65) (C := 1) (C2 := C2) (M := Mt)
    (by norm_num) (by norm_num) hC2 hMt0 hexp
  let Cst : ℝ := Mt + (1 + 4 * 65 : ℝ) ^ n * (M2 + 1)
  have hCst0 : 0 ≤ Cst := by
    dsimp [Cst]
    have : 0 ≤ (1 + 4 * 65 : ℝ) ^ n * (M2 + 1) := by positivity
    linarith
  refine ⟨Cst, hCst0, ?_⟩
  filter_upwards [hprob_ev, htarget, eventually_ge_atTop (1 : ℕ)]
    with N hprobN htargetN hN
  intro i j
  have hsprof : s ∈ profileTimeInterval T := by
    refine ⟨hs.1, ?_⟩
    have hT := hbase.hT
    linarith [hs.2]
  have hμprob : IsProbabilityMeasure (vlasovMeasure f s) :=
    isProbabilityMeasure_vlasovMeasure_of_base hbase hsprof
  haveI := hμprob
  have hprodprob : IsProbabilityMeasure (productLaw f s N) := by
    change IsProbabilityMeasure (Measure.pi (fun _ : Fin N => vlasovMeasure f s))
    infer_instance
  let μ := productLaw f s N
  haveI : IsProbabilityMeasure μ := hprodprob
  let G : Set (Config N) := {Z | PredictionGood 1 α T f χ flow s N Z}
  have hGmeas : MeasurableSet G :=
    measurableSet_predictionGood 1 hα hbase.toC2 hχ flow hs N
  let R : Config N → Fin N → ℝ := fun Z p => sharpRemainderTime row N C2 Z p
  have hRmeas : ∀ p : Fin N, Measurable (fun Z : Config N => R Z p) :=
    fun p => measurable_sharpRemainderTime row C2 p
  have hRnn : ∀ Z : Config N, ∀ p ∈ predictionIndexSet i j, 0 ≤ R Z p :=
    fun Z p _ => sharpRemainderTime_nonneg hC2 Z p
  have hHnn : 0 ≤ signH row N := by
    unfold signH lengthScale
    exact Real.rpow_nonneg (Nat.cast_nonneg N) _
  have hfac0 : 0 ≤ C2 * signH row N := mul_nonneg hC2 hHnn
  let S0 : Config N → ℝ := fun Z => ∑ p : Fin N, (1 + ‖velocity (Z p)‖)
  let Stime : Config N → ℝ := fun Z => ∑ p : Fin N, R Z p
  have hS0_int : Integrable S0 μ :=
    integrable_productLaw_sum_one_add_velocity hbase hsprof N
  have hStime_eq : Stime = fun Z => (C2 * signH row N) * S0 Z := by
    funext Z
    unfold Stime S0 R sharpRemainderTime
    rw [Finset.mul_sum]
  have hStime_int : Integrable Stime μ := by
    rw [hStime_eq]
    exact hS0_int.const_mul (C2 * signH row N)
  have hStime_nn : ∀ Z : Config N, 0 ≤ Stime Z :=
    fun Z => Finset.sum_nonneg fun p _ => sharpRemainderTime_nonneg hC2 Z p
  have hRbound_time : ∀ Z : Config N,
      ∑ p ∈ predictionIndexSet i j, R Z p ≤ 1 * Stime Z := by
    intro Z
    rw [one_mul]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun p _ _ => sharpRemainderTime_nonneg hC2 Z p)
  have hgood_ledger := good_sharpPropRemainder_integral_le
    (α := α) (T := T) (f := f) (χ := χ) (row := row) (flow := flow)
    (s := s) (N := N) (i := i) (j := j) (n := n)
    hα hbase hχ hframe hrow hN hn hs R hRmeas hRnn hStime_int hStime_nn
    (by norm_num : (0 : ℝ) ≤ 1) hRbound_time
  have hMtime := hMtmoment s hsprof N C2 hC2
  have hMtime' : (∫ Z : Config N, Stime Z ∂μ) ≤
      C2 * signH row N * Mt * (N : ℝ) := by
    simpa [Stime, R, sharpRemainderTime, μ] using hMtime
  have hgood_ledger' : (∫ Z : Config N,
      Set.indicator G (fun _ => (1 : ℝ)) Z *
        sharpPropRemainderMean α (row := row) flow s (n := n) i j (R Z) Z ∂μ) ≤
      (2 * (65 * predictionTarget row N 1) *
        (2 * (65 * predictionTarget row N 0)) ^ (n - 1)) * 1 *
          (∫ Z : Config N, Stime Z ∂μ) := by
    simpa [μ] using hgood_ledger
  have hgood_final : (∫ Z : Config N,
      Set.indicator G (fun _ => (1 : ℝ)) Z *
        sharpPropRemainderMean α (row := row) flow s (n := n) i j (R Z) Z ∂μ) ≤
      Mt * C2 * signH row N * (N : ℝ) ^ (-99 : ℝ) := by
    have hfac : 0 ≤ 2 * (65 * predictionTarget row N 1) *
        (2 * (65 * predictionTarget row N 0)) ^ (n - 1) := by
      have hTK0 := (predictionTarget_pos row hrow hN 0).le
      have hTK1 := (predictionTarget_pos row hrow hN 1).le
      positivity
    calc (∫ Z : Config N,
          Set.indicator G (fun _ => (1 : ℝ)) Z *
            sharpPropRemainderMean α (row := row) flow s (n := n) i j (R Z) Z ∂μ)
        ≤ (2 * (65 * predictionTarget row N 1) *
            (2 * (65 * predictionTarget row N 0)) ^ (n - 1)) * 1 *
              (∫ Z : Config N, Stime Z ∂μ) := hgood_ledger'
      _ = (2 * (65 * predictionTarget row N 1) *
            (2 * (65 * predictionTarget row N 0)) ^ (n - 1)) *
              (∫ Z : Config N, Stime Z ∂μ) := by ring
      _ ≤ (2 * (65 * predictionTarget row N 1) *
            (2 * (65 * predictionTarget row N 0)) ^ (n - 1)) *
              (C2 * signH row N * Mt * (N : ℝ)) :=
          mul_le_mul_of_nonneg_left hMtime' hfac
      _ = (2 * (65 * predictionTarget row N 1) *
            (2 * (65 * predictionTarget row N 0)) ^ (n - 1)) *
              (C2 * (Mt * (N : ℝ))) * signH row N := by ring
      _ ≤ (Mt * C2 * (N : ℝ) ^ (-99 : ℝ)) * signH row N := by
          refine mul_le_mul_of_nonneg_right ?_ hHnn
          simpa [mul_assoc] using htargetN
      _ = Mt * C2 * signH row N * (N : ℝ) ^ (-99 : ℝ) := by ring
  have hRbound_bad : ∀ Z : Config N,
      ∑ p ∈ predictionIndexSet i j, R Z p ≤
        (C2 * signH row N) * S0 Z := by
    intro Z
    calc ∑ p ∈ predictionIndexSet i j, R Z p
        = (C2 * signH row N) * ∑ p ∈ predictionIndexSet i j,
            (1 + ‖velocity (Z p)‖) := by
          unfold R sharpRemainderTime
          rw [Finset.mul_sum]
      _ ≤ (C2 * signH row N) * S0 Z := by
          refine mul_le_mul_of_nonneg_left ?_ hfac0
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            (fun p _ _ => by positivity)
  have hbad_final : (∫ Z in Gᶜ,
        sharpPropRemainderMean α (row := row) flow s (n := n) i j (R Z) Z ∂μ) ≤
      (C2 * signH row N) * (1 + 4 * 65 : ℝ) ^ n * (M2 + 1) *
        (N : ℝ) ^ (-99 : ℝ) :=
    bad_sharpPropRemainder_integral_le_fixed
      (α := α) (T := T) (f := f) (χ := χ) (row := row) (flow := flow)
      (s := s) (N := N) (i := i) (j := j) (n := n)
      hα hbase hχ hframe hrow hN hn hs hM20 (hM2all s hsprof N)
      (by simpa [D] using hprobN) R hRmeas hRnn hfac0 hRbound_bad
  -- integrability for the split
  have hg_meas : Measurable (fun Z : Config N =>
      sharpPropRemainderMean α (row := row) flow s (n := n) i j (R Z) Z) :=
    measurable_sharpPropRemainderMean (row := row) flow s hN hRmeas
  have hg_nn : ∀ Z : Config N, 0 ≤
      sharpPropRemainderMean α (row := row) flow s (n := n) i j (R Z) Z :=
    fun Z => sharpPropRemainderMean_nonneg (row := row) hrow hN (hRnn Z)
  let Kbad : ℝ := allRBadExp row * (n : ℝ)
  let Cbad : ℝ := (1 + 4 * 65 : ℝ) ^ n * (N : ℝ) ^ Kbad
  have hCbad0 : 0 ≤ Cbad := by
    dsimp [Cbad]
    exact mul_nonneg (by positivity) (Real.rpow_nonneg (Nat.cast_nonneg N) _)
  have hg_int : Integrable (fun Z : Config N =>
      sharpPropRemainderMean α (row := row) flow s (n := n) i j (R Z) Z) μ := by
    have hdom : Integrable (fun Z : Config N => Cbad * (C2 * signH row N) * S0 Z) μ :=
      hS0_int.const_mul (Cbad * (C2 * signH row N))
    refine hdom.mono' hg_meas.aestronglyMeasurable ?_
    refine Filter.Eventually.of_forall fun Z => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (hg_nn Z)]
    have hdet := sharpPropRemainderMean_le_bad (Z := Z) hframe hrow hN hn hs (R Z) (hRnn Z)
    have hRsum := hRbound_bad Z
    calc sharpPropRemainderMean α (row := row) flow s (n := n) i j (R Z) Z
        ≤ Cbad * (∑ p ∈ predictionIndexSet i j, R Z p) := by
          simpa [Cbad, Kbad] using hdet
      _ ≤ Cbad * ((C2 * signH row N) * S0 Z) :=
          mul_le_mul_of_nonneg_left hRsum hCbad0
      _ = Cbad * (C2 * signH row N) * S0 Z := by ring
  have hgood_set_eq : (∫ Z in G,
        sharpPropRemainderMean α (row := row) flow s (n := n) i j (R Z) Z ∂μ) =
      (∫ Z : Config N,
        Set.indicator G (fun _ => (1 : ℝ)) Z *
          sharpPropRemainderMean α (row := row) flow s (n := n) i j (R Z) Z ∂μ) := by
    rw [← integral_indicator hGmeas
      (f := fun Z : Config N =>
        sharpPropRemainderMean α (row := row) flow s (n := n) i j (R Z) Z)]
    apply integral_congr_ae
    filter_upwards with Z
    by_cases hZ : Z ∈ G <;> simp [Set.indicator, hZ]
  have hsplit := integral_add_compl (μ := μ)
    (f := fun Z : Config N =>
      sharpPropRemainderMean α (row := row) flow s (n := n) i j (R Z) Z)
    hGmeas hg_int
  calc (∫ Z : Config N,
        sharpPropRemainderMean α (row := row) flow s (n := n) i j (R Z) Z ∂μ)
      = (∫ Z in G,
            sharpPropRemainderMean α (row := row) flow s (n := n) i j (R Z) Z ∂μ) +
          (∫ Z in Gᶜ,
            sharpPropRemainderMean α (row := row) flow s (n := n) i j (R Z) Z ∂μ) :=
        hsplit.symm
    _ = (∫ Z : Config N,
          Set.indicator G (fun _ => (1 : ℝ)) Z *
            sharpPropRemainderMean α (row := row) flow s (n := n) i j (R Z) Z ∂μ) +
          (∫ Z in Gᶜ,
            sharpPropRemainderMean α (row := row) flow s (n := n) i j (R Z) Z ∂μ) := by
        rw [hgood_set_eq]
    _ ≤ Mt * C2 * signH row N * (N : ℝ) ^ (-99 : ℝ) +
          (C2 * signH row N) * (1 + 4 * 65 : ℝ) ^ n * (M2 + 1) *
            (N : ℝ) ^ (-99 : ℝ) :=
        add_le_add hgood_final hbad_final
    _ = Cst * C2 * signH row N * (N : ℝ) ^ (-99 : ℝ) := by
        dsimp [Cst]
        ring

/-- Downstream `N^{-1}` form of the `s > 0` sharp unconditional bound. -/
theorem sharpPropRemainder_rowMean_unconditional_time_Ninv
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {flow : IndependentVlasovFlow α T f} {s : ℝ} {n : ℕ}
    (hα : IsRieszExponent α) (hα2 : α ≤ maxSubcriticalAlpha)
    (hbase : BaseProfile α T f) (hχ : SmoothCutoff χ)
    (hframe : IsVlasovFrame α T f flow.Φ)
    (hrow : IsSignScaleRow row)
    (hs : s ∈ Set.Icc (0 : ℝ) T) (hn : 2 ≤ n)
    (hexp : predictionA1 row + predictionKappa +
      (-predictionA0 row + predictionKappa) * ((n : ℝ) - 1) < -100) :
    ∀ C2 : ℝ, 0 ≤ C2 → ∃ Cst : ℝ, 0 ≤ Cst ∧
      ∀ᶠ N : ℕ in atTop, ∀ (i j : Fin N),
        (∫ Z : Config N,
          sharpPropRemainderMean α (row := row) flow s (n := n) i j
            (fun p => sharpRemainderTime row N C2 Z p) Z
          ∂(productLaw f s N)) ≤
          Cst * C2 * signH row N * (N : ℝ) ^ (-1 : ℝ) := by
  intro C2 hC2
  obtain ⟨Cst, hCst0, hev⟩ :=
    sharpPropRemainder_rowMean_unconditional_time hα hα2 hbase hχ hframe hrow hs hn hexp C2 hC2
  refine ⟨Cst, hCst0, ?_⟩
  filter_upwards [hev, eventually_ge_atTop (1 : ℕ)] with N hNok hN
  intro i j
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hHnn : 0 ≤ signH row N := by
    unfold signH lengthScale
    exact Real.rpow_nonneg (Nat.cast_nonneg N) _
  have hpow : (N : ℝ) ^ (-99 : ℝ) ≤ (N : ℝ) ^ (-1 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
  have hcoef : 0 ≤ Cst * C2 * signH row N := by positivity
  have hmul := mul_le_mul_of_nonneg_left hpow hcoef
  exact le_trans (hNok i j) hmul

end RieszChaos.ProofsB.S5Additive
