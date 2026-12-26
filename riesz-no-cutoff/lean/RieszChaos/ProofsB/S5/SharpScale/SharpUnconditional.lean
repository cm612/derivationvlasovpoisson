module

public import RieszChaos.ProofsB.S5.SharpScale.SharpScaleMain

/-!
# Unconditional scale bounds for the sharp additive S5 remainders

The two main theorems of this file are the compiled unconditional
replacements for the prose bad-event/interface claims in the additive scale
ledger.  They combine the good-event row-mean bound, the global
deterministic bound, the product-law `L²` moment and
`prediction_good_probability` with an arbitrary bad-event exponent.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal

namespace RieszChaos.ProofsB.S5Additive

open RieszChaos
open RieszChaos.ProofsB.S10

/-- Integrability of `∑_p (1 + signH * |v_p|)` under the product law. -/
lemma integrable_productLaw_sum_one_add_signH_velocity
    {α T : ℝ} {f : ℝ → Phase → ℝ} (hbase : BaseProfile α T f)
    {row : ScalesRow} (hrow : IsSignScaleRow row)
    {s : ℝ} (hs : s ∈ profileTimeInterval T) {N : ℕ} (hN : 1 ≤ N) :
    Integrable (fun Z : Config N =>
      ∑ p : Fin N, (1 + signH row N * ‖velocity (Z p)‖))
      (productLaw f s N) := by
  have hμprob : IsProbabilityMeasure (vlasovMeasure f s) :=
    isProbabilityMeasure_vlasovMeasure_of_base hbase hs
  haveI := hμprob
  have hprodprob : IsProbabilityMeasure (productLaw f s N) := by
    change IsProbabilityMeasure (Measure.pi (fun _ : Fin N => vlasovMeasure f s))
    infer_instance
  haveI := hprodprob
  have hS0_int : Integrable (fun Z : Config N =>
      ∑ p : Fin N, (1 + ‖velocity (Z p)‖)) (productLaw f s N) :=
    integrable_productLaw_sum_one_add_velocity hbase hs N
  have hmeas : Measurable (fun Z : Config N =>
      ∑ p : Fin N, (1 + signH row N * ‖velocity (Z p)‖)) := by
    refine Finset.measurable_sum Finset.univ fun p _ => ?_
    have hvel : Measurable (fun Z : Config N => ‖velocity (Z p)‖) :=
      continuous_snd.measurable.comp (measurable_pi_apply p) |>.norm
    exact measurable_const.add (measurable_const.mul hvel)
  have hHle : signH row N ≤ 1 := signH_le_one'' row hrow hN
  have hHnn : 0 ≤ signH row N := by
    unfold signH lengthScale
    exact Real.rpow_nonneg (Nat.cast_nonneg N) _
  have hnn : ∀ Z : Config N, 0 ≤
      ∑ p : Fin N, (1 + signH row N * ‖velocity (Z p)‖) :=
    fun Z => Finset.sum_nonneg fun p _ => by
      exact add_nonneg (by norm_num) (mul_nonneg hHnn (norm_nonneg _))
  refine hS0_int.mono' hmeas.aestronglyMeasurable ?_
  refine Filter.Eventually.of_forall fun Z => ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (hnn Z)]
  refine Finset.sum_le_sum fun p _ => ?_
  have h1 : signH row N * ‖velocity (Z p)‖ ≤ 1 * ‖velocity (Z p)‖ :=
    mul_le_mul_of_nonneg_right hHle (norm_nonneg _)
  linarith

/-- Unconditional row-mean bound for the general sharp remainder
`R_p = C2 * (1 + signH * |v_p|)`:
the full product-law integral of `B_1^* (B_0^*)^{n-1} R` is eventually
`≤ Cst * C2 * N^{-99}` for every pair `i, j`. -/
theorem sharpPropRemainder_rowMean_unconditional_general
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
            (fun p => sharpRemainderGeneral row N C2 Z p) Z
          ∂(productLaw f s N)) ≤
          Cst * C2 * (N : ℝ) ^ (-99 : ℝ) := by
  intro C2 hC2
  obtain ⟨M2, hM20, hM2all⟩ := exists_productLaw_sum_one_add_velocity_sq_le hbase
  obtain ⟨M1, hM10, hM1all⟩ := productLaw_sum_one_add_signH_velocity_le hbase row
  let Mgood : ℝ := 1 + M1
  have hMgood0 : 0 ≤ Mgood := by dsimp [Mgood]; linarith
  let D : ℝ := 2 * (allRBadExp row * (n : ℝ)) + 200
  have hprob_ev := prediction_good_probability hα hα2 hbase hframe hχ hs D
  have htarget := eventually_target_prod_mul_le_rpow (row := row) hrow hn
    (K := 65) (C := 1) (C2 := C2) (M := Mgood)
    (by norm_num) (by norm_num) hC2 hMgood0 hexp
  let Cst : ℝ := Mgood + (1 + 4 * 65 : ℝ) ^ n * (M2 + 1)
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
  let R : Config N → Fin N → ℝ := fun Z p => sharpRemainderGeneral row N C2 Z p
  have hRmeas : ∀ p : Fin N, Measurable (fun Z : Config N => R Z p) :=
    fun p => measurable_sharpRemainderGeneral row C2 p
  have hRnn : ∀ Z : Config N, ∀ p ∈ predictionIndexSet i j, 0 ≤ R Z p :=
    fun Z p _ => sharpRemainderGeneral_nonneg hC2 Z p
  have hHnn : 0 ≤ signH row N := by
    unfold signH lengthScale
    exact Real.rpow_nonneg (Nat.cast_nonneg N) _
  have hHle : signH row N ≤ 1 := signH_le_one'' row hrow hN
  let S0 : Config N → ℝ := fun Z => ∑ p : Fin N, (1 + ‖velocity (Z p)‖)
  let Sgen : Config N → ℝ := fun Z =>
    ∑ p : Fin N, (1 + signH row N * ‖velocity (Z p)‖)
  have hS0_int : Integrable S0 μ :=
    integrable_productLaw_sum_one_add_velocity hbase hsprof N
  have hS0_nn : ∀ Z : Config N, 0 ≤ S0 Z :=
    fun Z => Finset.sum_nonneg fun p _ => by positivity
  have hSgen_int : Integrable Sgen μ :=
    integrable_productLaw_sum_one_add_signH_velocity hbase hrow hsprof hN
  have hSgen_nn : ∀ Z : Config N, 0 ≤ Sgen Z :=
    fun Z => Finset.sum_nonneg fun p _ => by
      exact add_nonneg (by norm_num) (mul_nonneg hHnn (norm_nonneg _))
  -- good-event integral, exact signH moment
  have hRbound_gen : ∀ Z : Config N,
      ∑ p ∈ predictionIndexSet i j, R Z p ≤ C2 * Sgen Z := by
    intro Z
    calc ∑ p ∈ predictionIndexSet i j, R Z p
        = C2 * ∑ p ∈ predictionIndexSet i j,
            (1 + signH row N * ‖velocity (Z p)‖) := by
          unfold R sharpRemainderGeneral
          rw [Finset.mul_sum]
      _ ≤ C2 * ∑ p : Fin N, (1 + signH row N * ‖velocity (Z p)‖) := by
          refine mul_le_mul_of_nonneg_left ?_ hC2
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            (fun p _ _ => add_nonneg (by norm_num)
              (mul_nonneg hHnn (norm_nonneg _)))
  have hgood_ledger := good_sharpPropRemainder_integral_le
    (α := α) (T := T) (f := f) (χ := χ) (row := row) (flow := flow)
    (s := s) (N := N) (i := i) (j := j) (n := n)
    hα hbase hχ hframe hrow hN hn hs R hRmeas hRnn hSgen_int hSgen_nn hC2 hRbound_gen
  have hMgen := hM1all s hsprof N
  have hsign_le : 1 + signH row N * M1 ≤ Mgood := by
    dsimp [Mgood]
    have hm := mul_le_mul_of_nonneg_right hHle hM10
    have hm' : signH row N * M1 ≤ 1 * M1 := by simpa [mul_comm] using hm
    linarith
  have hSgen_bound : (∫ Z : Config N, Sgen Z ∂μ) ≤ Mgood * (N : ℝ) := by
    calc (∫ Z : Config N, Sgen Z ∂μ)
        ≤ (1 + signH row N * M1) * (N : ℝ) := hMgen
      _ ≤ Mgood * (N : ℝ) :=
          mul_le_mul_of_nonneg_right hsign_le (Nat.cast_nonneg N)
  have hgood_final : (∫ Z : Config N,
      Set.indicator G (fun _ => (1 : ℝ)) Z *
        sharpPropRemainderMean α (row := row) flow s (n := n) i j (R Z) Z ∂μ) ≤
      Mgood * C2 * (N : ℝ) ^ (-99 : ℝ) := by
    have hc2 : 0 ≤ C2 := hC2
    calc (∫ Z : Config N,
          Set.indicator G (fun _ => (1 : ℝ)) Z *
            sharpPropRemainderMean α (row := row) flow s (n := n) i j (R Z) Z ∂μ)
        ≤ (2 * (65 * predictionTarget row N 1) *
            (2 * (65 * predictionTarget row N 0)) ^ (n - 1)) * C2 *
              (∫ Z : Config N, Sgen Z ∂μ) := hgood_ledger
      _ ≤ (2 * (65 * predictionTarget row N 1) *
            (2 * (65 * predictionTarget row N 0)) ^ (n - 1)) * C2 *
              (Mgood * (N : ℝ)) := by
          have hfac0 : 0 ≤ (2 * (65 * predictionTarget row N 1) *
              (2 * (65 * predictionTarget row N 0)) ^ (n - 1)) * C2 := by
            have hTK0 := (predictionTarget_pos row hrow hN 0).le
            have hTK1 := (predictionTarget_pos row hrow hN 1).le
            positivity
          exact mul_le_mul_of_nonneg_left hSgen_bound hfac0
      _ = 2 * (65 * predictionTarget row N 1) *
            (2 * (65 * predictionTarget row N 0)) ^ (n - 1) *
              (C2 * (Mgood * (N : ℝ))) := by ring
      _ ≤ Mgood * C2 * (N : ℝ) ^ (-99 : ℝ) := by
        simpa [mul_assoc] using htargetN
  -- bad-event integral, using the fixed-N bad-event lemma
  have hRbound_bad : ∀ Z : Config N,
      ∑ p ∈ predictionIndexSet i j, R Z p ≤ C2 * S0 Z := by
    intro Z
    calc ∑ p ∈ predictionIndexSet i j, R Z p
        = C2 * ∑ p ∈ predictionIndexSet i j,
            (1 + signH row N * ‖velocity (Z p)‖) := by
          unfold R sharpRemainderGeneral
          rw [Finset.mul_sum]
      _ ≤ C2 * ∑ p ∈ predictionIndexSet i j,
            (1 + ‖velocity (Z p)‖) := by
          refine mul_le_mul_of_nonneg_left ?_ hC2
          refine Finset.sum_le_sum fun p _ => ?_
          have h1 : signH row N * ‖velocity (Z p)‖ ≤
              1 * ‖velocity (Z p)‖ :=
            mul_le_mul_of_nonneg_right hHle (norm_nonneg _)
          linarith
      _ ≤ C2 * S0 Z := by
          refine mul_le_mul_of_nonneg_left ?_ hC2
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            (fun p _ _ => by positivity)
  have hbad_final : (∫ Z in Gᶜ,
        sharpPropRemainderMean α (row := row) flow s (n := n) i j (R Z) Z ∂μ) ≤
      C2 * (1 + 4 * 65 : ℝ) ^ n * (M2 + 1) * (N : ℝ) ^ (-99 : ℝ) :=
    bad_sharpPropRemainder_integral_le_fixed
      (α := α) (T := T) (f := f) (χ := χ) (row := row) (flow := flow)
      (s := s) (N := N) (i := i) (j := j) (n := n)
      hα hbase hχ hframe hrow hN hn hs hM20 (hM2all s hsprof N)
      (by simpa [D] using hprobN) R hRmeas hRnn hC2 hRbound_bad
  -- integrability for splitting the full integral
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
    have hdom : Integrable (fun Z : Config N => Cbad * C2 * S0 Z) μ :=
      hS0_int.const_mul (Cbad * C2)
    refine hdom.mono' hg_meas.aestronglyMeasurable ?_
    refine Filter.Eventually.of_forall fun Z => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (hg_nn Z)]
    have hdet := sharpPropRemainderMean_le_bad (Z := Z) hframe hrow hN hn hs (R Z) (hRnn Z)
    have hRsum := hRbound_bad Z
    calc sharpPropRemainderMean α (row := row) flow s (n := n) i j (R Z) Z
        ≤ Cbad * (∑ p ∈ predictionIndexSet i j, R Z p) := by
          simpa [Cbad, Kbad] using hdet
      _ ≤ Cbad * (C2 * S0 Z) := mul_le_mul_of_nonneg_left hRsum hCbad0
      _ = Cbad * C2 * S0 Z := by ring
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
    _ ≤ Mgood * C2 * (N : ℝ) ^ (-99 : ℝ) +
          C2 * (1 + 4 * 65 : ℝ) ^ n * (M2 + 1) * (N : ℝ) ^ (-99 : ℝ) :=
        add_le_add hgood_final hbad_final
    _ = Cst * C2 * (N : ℝ) ^ (-99 : ℝ) := by
        dsimp [Cst, Mgood]
        ring

/-- Downstream `N^{-1}` form of the general sharp unconditional bound. -/
theorem sharpPropRemainder_rowMean_unconditional_general_Ninv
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
            (fun p => sharpRemainderGeneral row N C2 Z p) Z
          ∂(productLaw f s N)) ≤
          Cst * C2 * (N : ℝ) ^ (-1 : ℝ) := by
  intro C2 hC2
  obtain ⟨Cst, hCst0, hev⟩ :=
    sharpPropRemainder_rowMean_unconditional_general hα hα2 hbase hχ hframe hrow hs hn hexp C2 hC2
  refine ⟨Cst, hCst0, ?_⟩
  filter_upwards [hev, eventually_ge_atTop (1 : ℕ)] with N hNok hN
  intro i j
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hpow : (N : ℝ) ^ (-99 : ℝ) ≤ (N : ℝ) ^ (-1 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
  have hmul := mul_le_mul_of_nonneg_left hpow (mul_nonneg hCst0 hC2)
  exact le_trans (hNok i j) hmul


end RieszChaos.ProofsB.S5Additive
