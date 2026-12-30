module

public import RieszChaos.ProofsB.S5.SharpScale.SharpBadEvent
public import RieszChaos.ProofsB.S3.GoodInputsS2

/-!
# Unconditional scale bounds for the sharp additive S5 remainders

This module combines the good-event row-mean propagation, the global
deterministic bound, the `L²` product-law moment, and the arbitrary-exponent
bad-event probability `prediction_good_probability` into unconditional
integral bounds for the two sharp canonical remainder families:

* general `s` (including `s = 0`): `R_p = C2 * (1 + signH * |v_p|)`;
* `s > 0`: `R_p = C2 * signH * (1 + |v_p|)`.

The resulting unconditional bounds are respectively
`O(N^{-99})` and `O(signH * N^{-99})`, with profile-only constants and no
loss of a fixed power of `N`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal

namespace RieszChaos.ProofsB.S5Additive

open RieszChaos
open RieszChaos.ProofsB.S10

/-! ## Canonical sharp remainder families -/

/-- The general sharp remainder `R_p = C2 * (1 + signH * |v_p|)` at a
configuration `Z`. -/
noncomputable def sharpRemainderGeneral (row : ScalesRow) (N : ℕ) (C2 : ℝ)
    (Z : Config N) (p : Fin N) : ℝ :=
  C2 * (1 + signH row N * ‖velocity (Z p)‖)

/-- The `s > 0` sharp remainder `R_p = C2 * signH * (1 + |v_p|)`. -/
noncomputable def sharpRemainderTime (row : ScalesRow) (N : ℕ) (C2 : ℝ)
    (Z : Config N) (p : Fin N) : ℝ :=
  C2 * signH row N * (1 + ‖velocity (Z p)‖)

lemma measurable_sharpRemainderGeneral
    {N : ℕ} (row : ScalesRow) (C2 : ℝ) (p : Fin N) :
    Measurable (fun Z : Config N => sharpRemainderGeneral row N C2 Z p) := by
  have hvel : Measurable (fun Z : Config N => ‖velocity (Z p)‖) :=
    continuous_snd.measurable.comp (measurable_pi_apply p) |>.norm
  exact measurable_const.mul (measurable_const.add (measurable_const.mul hvel))

lemma measurable_sharpRemainderTime
    {N : ℕ} (row : ScalesRow) (C2 : ℝ) (p : Fin N) :
    Measurable (fun Z : Config N => sharpRemainderTime row N C2 Z p) := by
  have hvel : Measurable (fun Z : Config N => ‖velocity (Z p)‖) :=
    continuous_snd.measurable.comp (measurable_pi_apply p) |>.norm
  exact measurable_const.mul (measurable_const.add hvel)

lemma sharpRemainderGeneral_nonneg
    {row : ScalesRow} {N : ℕ} {C2 : ℝ} (hC2 : 0 ≤ C2) (Z : Config N) (p : Fin N) :
    0 ≤ sharpRemainderGeneral row N C2 Z p := by
  unfold sharpRemainderGeneral
  have hH : 0 ≤ signH row N := by
    unfold signH lengthScale
    exact Real.rpow_nonneg (Nat.cast_nonneg N) _
  exact mul_nonneg hC2 (by positivity)

lemma sharpRemainderTime_nonneg
    {row : ScalesRow} {N : ℕ} {C2 : ℝ} (hC2 : 0 ≤ C2) (Z : Config N) (p : Fin N) :
    0 ≤ sharpRemainderTime row N C2 Z p := by
  unfold sharpRemainderTime
  have hH : 0 ≤ signH row N := by
    unfold signH lengthScale
    exact Real.rpow_nonneg (Nat.cast_nonneg N) _
  exact mul_nonneg (mul_nonneg hC2 hH) (by positivity)

/-! ## Generic good-event integral bound -/

/-- Good-event integral bound for an arbitrary measurable nonnegative
remainder family `R(Z,p)` dominated by a nonnegative integrable `S(Z)`
with constant `cS`.  The constant is the exact `PredictionGood 1` row
coefficient times `cS`. -/
lemma good_sharpPropRemainder_integral_le
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {flow : IndependentVlasovFlow α T f} {s : ℝ} {N : ℕ} {i j : Fin N} {n : ℕ}
    (hα : IsRieszExponent α) (hbase : BaseProfile α T f) (hχ : SmoothCutoff χ)
    (hframe : IsVlasovFrame α T f flow.Φ) (hrow : IsSignScaleRow row)
    (hN : 1 ≤ N) (hn : 2 ≤ n) (hs : s ∈ Set.Icc (0 : ℝ) T)
    (R : Config N → Fin N → ℝ)
    (hRmeas : ∀ p : Fin N, Measurable (fun Z : Config N => R Z p))
    (hRnn : ∀ Z : Config N, ∀ p ∈ predictionIndexSet i j, 0 ≤ R Z p)
    {S : Config N → ℝ} (hSint : Integrable S (productLaw f s N))
    (hSnn : ∀ Z : Config N, 0 ≤ S Z)
    {cS : ℝ} (hcS : 0 ≤ cS)
    (hRbound : ∀ Z : Config N,
      ∑ p ∈ predictionIndexSet i j, R Z p ≤ cS * S Z) :
    let G : Set (Config N) := {Z | PredictionGood 1 α T f χ flow s N Z}
    (∫ Z : Config N,
      Set.indicator G (fun _ => (1 : ℝ)) Z *
        sharpPropRemainderMean α (row := row) flow s (n := n) i j (R Z) Z
      ∂(productLaw f s N)) ≤
      (2 * (65 * predictionTarget row N 1) *
        (2 * (65 * predictionTarget row N 0)) ^ (n - 1)) * cS *
          (∫ Z : Config N, S Z ∂(productLaw f s N)) := by
  intro G
  let I := predictionIndexSet i j
  let μ := productLaw f s N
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
  haveI : IsProbabilityMeasure μ := hprodprob
  let coeff : ℝ := 2 * (65 * predictionTarget row N 1) *
        (2 * (65 * predictionTarget row N 0)) ^ (n - 1)
  have hHnn : 0 ≤ signH row N := by
    unfold signH lengthScale
    exact Real.rpow_nonneg (Nat.cast_nonneg N) _
  have hTK0 : 0 ≤ predictionTarget row N 0 := (predictionTarget_pos row hrow hN 0).le
  have hTK1 : 0 ≤ predictionTarget row N 1 := (predictionTarget_pos row hrow hN 1).le
  have hcoeff0 : 0 ≤ coeff := by
    dsimp [coeff]
    have h2 : (0 : ℝ) ≤ 2 := by norm_num
    have h65 : (0 : ℝ) ≤ 65 := by norm_num
    have hbase0 : 0 ≤ 2 * (65 * predictionTarget row N 0) := by positivity
    exact mul_nonneg (mul_nonneg h2 (mul_nonneg h65 hTK1))
      (pow_nonneg hbase0 (n - 1))
  have hGmeas : MeasurableSet G :=
    measurableSet_predictionGood 1 hα hbase.toC2 hχ flow hs N
  have hpoint : ∀ Z : Config N, Z ∈ G →
      sharpPropRemainderMean α (row := row) flow s (n := n) i j (R Z) Z ≤
        (coeff * cS) * S Z := by
    intro Z hgood
    have hgood' : PredictionGood 1 α T f χ flow s N Z := hgood
    have hKH : ∀ (lval : ℝ), IsS2Radius row N lval → ∀ k p : Fin N,
        RieszChaos.ProofsB.S10.predictionJ row N lval flow.Φ s k p Z ≤
          65 * predictionH row N lval flow.Φ s k p Z := by
      intro lval hl k p
      exact predictionJ_le_predictionH_65 (Z := Z) hframe hrow hN hs hl k p
    have h1 := sharpPropRemainderMean_le_good (C := 1) (K := 65)
      (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (0 : ℝ) ≤ 65)
      hgood' hrow hN hn hKH (R Z) (hRnn Z)
    have h2 := hRbound Z
    calc sharpPropRemainderMean α (row := row) flow s (n := n) i j (R Z) Z
        ≤ coeff * (∑ p ∈ predictionIndexSet i j, R Z p) := by
          simpa [coeff, I, mul_assoc] using h1
      _ ≤ coeff * (cS * S Z) :=
          mul_le_mul_of_nonneg_left h2 hcoeff0
      _ = (coeff * cS) * S Z := by ring
  have hg_meas : Measurable (fun Z : Config N =>
      sharpPropRemainderMean α (row := row) flow s (n := n) i j (R Z) Z) :=
    measurable_sharpPropRemainderMean (row := row) flow s hN hRmeas
  have hg_nn : ∀ Z : Config N, 0 ≤
      sharpPropRemainderMean α (row := row) flow s (n := n) i j (R Z) Z :=
    fun Z => sharpPropRemainderMean_nonneg (row := row) hrow hN (hRnn Z)
  have hc0 : 0 ≤ coeff * cS := mul_nonneg hcoeff0 hcS
  have hint := integral_indicator_le_of_event_le hGmeas hg_meas.aestronglyMeasurable
    hSint hSnn hc0 (fun Z _ => hg_nn Z) hpoint
  calc (∫ Z : Config N,
        Set.indicator G (fun _ => (1 : ℝ)) Z *
          sharpPropRemainderMean α (row := row) flow s (n := n) i j (R Z) Z
        ∂(productLaw f s N))
      ≤ (coeff * cS) * (∫ Z : Config N, S Z ∂(productLaw f s N)) := hint
    _ = (2 * (65 * predictionTarget row N 1) *
          (2 * (65 * predictionTarget row N 0)) ^ (n - 1)) * cS *
            (∫ Z : Config N, S Z ∂(productLaw f s N)) := by rfl

/-! ## Generic fixed-`N` bad-event integral bound -/

/-- Fixed-`N` bad-event integral estimate.  Off the good event the
propagated remainder is bounded deterministically by
`(1+4*65)^n N^{allRBadExp*n} ∑ R`; the `L²` moment of
`∑_p (1+|v_p|)` and the high-probability good event with exponent
`D = 2 allRBadExp*n + 200` give the `N^{-99}` bound. -/
lemma bad_sharpPropRemainder_integral_le_fixed
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {flow : IndependentVlasovFlow α T f} {s : ℝ} {N : ℕ} {i j : Fin N} {n : ℕ}
    (hα : IsRieszExponent α) (hbase : BaseProfile α T f) (hχ : SmoothCutoff χ)
    (hframe : IsVlasovFrame α T f flow.Φ) (hrow : IsSignScaleRow row)
    (hN : 1 ≤ N) (hn : 2 ≤ n) (hs : s ∈ Set.Icc (0 : ℝ) T)
    {M2 : ℝ} (hM20 : 0 ≤ M2)
    (hM2 : (∫ Z : Config N,
      (∑ p : Fin N, (1 + ‖velocity (Z p)‖)) ^ 2
      ∂(productLaw f s N)) ≤ M2 * (N : ℝ) ^ 2)
    (hprobD : (productLaw f s N).real
      {Z : Config N | ¬ PredictionGood 1 α T f χ flow s N Z} ≤
        (N : ℝ) ^ (-(2 * (allRBadExp row * (n : ℝ)) + 200) : ℝ))
    (R : Config N → Fin N → ℝ)
    (hRmeas : ∀ p : Fin N, Measurable (fun Z : Config N => R Z p))
    (hRnn : ∀ Z : Config N, ∀ p ∈ predictionIndexSet i j, 0 ≤ R Z p)
    {fac : ℝ} (hfac0 : 0 ≤ fac)
    (hRbound : ∀ Z : Config N,
      ∑ p ∈ predictionIndexSet i j, R Z p ≤
        fac * (∑ p : Fin N, (1 + ‖velocity (Z p)‖))) :
    let G : Set (Config N) := {Z | PredictionGood 1 α T f χ flow s N Z}
    (∫ Z in Gᶜ,
      sharpPropRemainderMean α (row := row) flow s (n := n) i j (R Z) Z
      ∂(productLaw f s N)) ≤
      fac * (1 + 4 * 65 : ℝ) ^ n * (M2 + 1) * (N : ℝ) ^ (-99 : ℝ) := by
  intro G
  let μ := productLaw f s N
  let S0 : Config N → ℝ := fun Z => ∑ p : Fin N, (1 + ‖velocity (Z p)‖)
  let Kbad : ℝ := allRBadExp row * (n : ℝ)
  let D : ℝ := 2 * Kbad + 200
  let Cbad : ℝ := (1 + 4 * 65 : ℝ) ^ n * (N : ℝ) ^ Kbad
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt hN)
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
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
  haveI : IsProbabilityMeasure μ := hprodprob
  have hGmeas : MeasurableSet G :=
    measurableSet_predictionGood 1 hα hbase.toC2 hχ flow hs N
  have hGc_compl : Gᶜ = {Z : Config N | ¬ PredictionGood 1 α T f χ flow s N Z} := by
    ext Z; simp [G]
  have hprob : μ.real Gᶜ ≤ (N : ℝ) ^ (-D) := by
    rw [hGc_compl]
    simpa [μ, D, Kbad] using hprobD
  have hδ_nn : 0 ≤ (N : ℝ) ^ (-D) := Real.rpow_nonneg hNpos.le _
  -- deterministic pointwise bound off `G`
  have hpoint_bad : ∀ Z : Config N,
      sharpPropRemainderMean α (row := row) flow s (n := n) i j (R Z) Z ≤
        Cbad * fac * S0 Z := by
    intro Z
    have hdet := sharpPropRemainderMean_le_bad (Z := Z) hframe hrow hN hn hs (R Z) (hRnn Z)
    have hRsum := hRbound Z
    have hCbad0 : 0 ≤ Cbad := by
      dsimp [Cbad]
      exact mul_nonneg (by positivity) (Real.rpow_nonneg hNpos.le _)
    calc sharpPropRemainderMean α (row := row) flow s (n := n) i j (R Z) Z
        ≤ Cbad * (∑ p ∈ predictionIndexSet i j, R Z p) := by
          simpa [Cbad, Kbad] using hdet
      _ ≤ Cbad * (fac * S0 Z) := mul_le_mul_of_nonneg_left hRsum hCbad0
      _ = Cbad * fac * S0 Z := by ring
  -- `L²` moment bad-event estimate with explicit Young parameter
  let A : ℝ := (N : ℝ) ^ (Kbad + 101)
  have hApos : 0 < A := Real.rpow_pos_of_pos hNpos _
  have hS0_meas : Measurable S0 := measurable_productLaw_sum_one_add_velocity
  have hS0_nn : ∀ Z : Config N, 0 ≤ S0 Z :=
    fun Z => Finset.sum_nonneg fun p _ => by positivity
  have hS0_sq_int : Integrable (fun Z : Config N => (S0 Z) ^ 2) μ :=
    integrable_productLaw_sum_one_add_velocity_sq hbase
      (by
        refine ⟨hs.1, ?_⟩
        have hT := hbase.hT
        linarith [hs.2]) N
  have hbadS : (∫ Z in Gᶜ, S0 Z ∂μ) ≤
      M2 * (N : ℝ) ^ 2 / (2 * A) + A * (N : ℝ) ^ (-D) / 2 :=
    setIntegral_le_of_sq_moment hGmeas.compl hS0_meas hS0_nn hS0_sq_int
      (mul_nonneg hM20 (sq_nonneg _)) hδ_nn hApos hM2 hprob
  -- algebra: the two Young terms combine to `(M2 + 1) N^{-(Kbad+99)}`
  have hN2rpow : (N : ℝ) ^ 2 = (N : ℝ) ^ (2 : ℝ) :=
    (Real.rpow_natCast (N : ℝ) 2).symm
  have hterm1 : M2 * (N : ℝ) ^ 2 / (2 * A) =
      (M2 / 2) * (N : ℝ) ^ (-(Kbad + 99) : ℝ) := by
    have hpow : (N : ℝ) ^ 2 / A =
        (N : ℝ) ^ (-(Kbad + 99) : ℝ) := by
      simp only [A]
      rw [hN2rpow, ← Real.rpow_sub hNpos (2 : ℝ) (Kbad + 101)]
      congr 1
      ring
    calc M2 * (N : ℝ) ^ 2 / (2 * A)
        = (M2 / 2) * ((N : ℝ) ^ 2 / A) := by ring
      _ = (M2 / 2) * (N : ℝ) ^ (-(Kbad + 99) : ℝ) := by rw [hpow]
  have hterm2 : A * (N : ℝ) ^ (-D) / 2 =
      (1 / 2 : ℝ) * (N : ℝ) ^ (-(Kbad + 99) : ℝ) := by
    have hpow : A * (N : ℝ) ^ (-D) = (N : ℝ) ^ (-(Kbad + 99) : ℝ) := by
      simp only [A, D, Kbad]
      rw [← Real.rpow_add hNpos]
      congr 1
      ring
    rw [hpow]
    ring
  have hbadS' : (∫ Z in Gᶜ, S0 Z ∂μ) ≤
      (M2 + 1) * (N : ℝ) ^ (-(Kbad + 99) : ℝ) := by
    calc (∫ Z in Gᶜ, S0 Z ∂μ)
        ≤ M2 * (N : ℝ) ^ 2 / (2 * A) + A * (N : ℝ) ^ (-D) / 2 := hbadS
      _ = (M2 / 2) * (N : ℝ) ^ (-(Kbad + 99) : ℝ) +
            (1 / 2 : ℝ) * (N : ℝ) ^ (-(Kbad + 99) : ℝ) := by
          rw [hterm1, hterm2]
      _ = (M2 + 1) / 2 * (N : ℝ) ^ (-(Kbad + 99) : ℝ) := by ring
      _ ≤ (M2 + 1) * (N : ℝ) ^ (-(Kbad + 99) : ℝ) := by
          have hpow_nn : 0 ≤ (N : ℝ) ^ (-(Kbad + 99) : ℝ) :=
            Real.rpow_nonneg hNpos.le _
          have hle : (M2 + 1) / 2 ≤ M2 + 1 := by linarith
          exact mul_le_mul_of_nonneg_right hle hpow_nn
  -- integrate the deterministic bound and combine exponents
  have hCbad0 : 0 ≤ Cbad := by
    dsimp [Cbad]
    exact mul_nonneg (by positivity) (Real.rpow_nonneg hNpos.le _)
  have hg_bad_nn : ∀ Z : Config N, 0 ≤
      sharpPropRemainderMean α (row := row) flow s (n := n) i j (R Z) Z :=
    fun Z => sharpPropRemainderMean_nonneg (row := row) hrow hN (hRnn Z)
  have hS0_int : Integrable S0 μ := by
    have h1 : Integrable (fun Z : Config N => (S0 Z) ^ 2) μ := hS0_sq_int
    have hdom : Integrable (fun Z : Config N => (1 : ℝ) + (S0 Z) ^ 2) μ :=
      (integrable_const (1 : ℝ)).add h1
    refine hdom.mono' hS0_meas.aestronglyMeasurable ?_
    refine Filter.Eventually.of_forall fun Z => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (hS0_nn Z)]
    nlinarith [sq_nonneg (S0 Z)]
  have hg_meas : Measurable (fun Z : Config N =>
      sharpPropRemainderMean α (row := row) flow s (n := n) i j (R Z) Z) :=
    measurable_sharpPropRemainderMean (row := row) flow s hN hRmeas
  have hdom_int : Integrable (fun Z : Config N => Cbad * fac * S0 Z) μ :=
    hS0_int.const_mul (Cbad * fac)
  have hg_int : Integrable (fun Z : Config N =>
      sharpPropRemainderMean α (row := row) flow s (n := n) i j (R Z) Z) μ := by
    refine hdom_int.mono' hg_meas.aestronglyMeasurable ?_
    refine Filter.Eventually.of_forall fun Z => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (hg_bad_nn Z)]
    exact hpoint_bad Z
  have hmono : (∫ Z in Gᶜ,
        sharpPropRemainderMean α (row := row) flow s (n := n) i j (R Z) Z ∂μ) ≤
      ∫ Z in Gᶜ, Cbad * fac * S0 Z ∂μ :=
    setIntegral_mono_on hg_int.integrableOn hdom_int.integrableOn hGmeas.compl
      (fun Z _ => hpoint_bad Z)
  have hconst : (∫ Z in Gᶜ, Cbad * fac * S0 Z ∂μ) =
      Cbad * fac * (∫ Z in Gᶜ, S0 Z ∂μ) := by
    change (∫ Z in Gᶜ, (Cbad * fac) * S0 Z ∂μ) = _
    rw [integral_const_mul]
  have hstep : Cbad * fac * (∫ Z in Gᶜ, S0 Z ∂μ) ≤
      Cbad * fac * ((M2 + 1) * (N : ℝ) ^ (-(Kbad + 99) : ℝ)) :=
    mul_le_mul_of_nonneg_left hbadS' (mul_nonneg hCbad0 hfac0)
  have hcombine : Cbad * fac * ((M2 + 1) * (N : ℝ) ^ (-(Kbad + 99) : ℝ)) =
      fac * (1 + 4 * 65 : ℝ) ^ n * (M2 + 1) * (N : ℝ) ^ (-99 : ℝ) := by
    dsimp [Cbad]
    have hNpow : (N : ℝ) ^ Kbad * (N : ℝ) ^ (-(Kbad + 99) : ℝ) =
        (N : ℝ) ^ (-99 : ℝ) := by
      rw [← Real.rpow_add hNpos]
      congr 1
      ring
    calc (1 + 4 * 65 : ℝ) ^ n * (N : ℝ) ^ Kbad * fac *
          ((M2 + 1) * (N : ℝ) ^ (-(Kbad + 99) : ℝ))
        = fac * (1 + 4 * 65 : ℝ) ^ n * (M2 + 1) *
            ((N : ℝ) ^ Kbad * (N : ℝ) ^ (-(Kbad + 99) : ℝ)) := by ring
      _ = fac * (1 + 4 * 65 : ℝ) ^ n * (M2 + 1) *
            (N : ℝ) ^ (-99 : ℝ) := by rw [hNpow]
  calc (∫ Z in Gᶜ,
        sharpPropRemainderMean α (row := row) flow s (n := n) i j (R Z) Z ∂μ)
      ≤ ∫ Z in Gᶜ, Cbad * fac * S0 Z ∂μ := hmono
    _ = Cbad * fac * (∫ Z in Gᶜ, S0 Z ∂μ) := hconst
    _ ≤ Cbad * fac * ((M2 + 1) * (N : ℝ) ^ (-(Kbad + 99) : ℝ)) := hstep
    _ = fac * (1 + 4 * 65 : ℝ) ^ n * (M2 + 1) * (N : ℝ) ^ (-99 : ℝ) := hcombine

end RieszChaos.ProofsB.S5Additive
