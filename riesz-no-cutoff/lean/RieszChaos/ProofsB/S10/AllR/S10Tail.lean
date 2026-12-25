module

public import RieszChaos.ProofsB.S10.AllR.S10TailCore

public import RieszChaos.ProofsB.S10.AllR.S10AllRMeas

/-!
# S10: the `N^{-100}` tail estimate `tail_mean`

Definitions and pointwise bounds for the propagated tail mean row
`allRTailMean` and the discrepancy mean row `allRTailDeltaMean`, the
scalar smallness predicate `allRTailScalarSmall` with its eventual
validity, the exact `tail_mean_field` theorem, and the integrability
corollary from the discrepancy moment input.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal

namespace RieszChaos.ProofsB.S10

open RieszChaos

/-- Exact `tail_mean` field of `S10RowInputs`: the expected mean row of
`B_1^*(B_0^*)^{n-1}|Δ|` is at most `2 N^η N^{-1}`, conditional on the
explicit good-event probability/measurability, the `L^1` and `L^p` moment
inputs for the discrepancy mean row `N^{-1}∑_k |Δ_k|`, its integrability,
and the scalar smallness conditions `allRTailScalarSmall`. -/
theorem tail_mean_field
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {flow : IndependentVlasovFlow α T f} {n : ℕ} {s : ℝ} {N : ℕ}
    {i j : Fin N} {η Cg Cm p CΔ KΔ : ℝ}
    (hμ : IsProbabilityMeasure (productLaw f s N))
    (hframe : IsVlasovFrame α T f flow.Φ)
    (hrow : IsSignScaleRow row) (hN : 1 ≤ N) (hn : 2 ≤ n)
    (hs : s ∈ Set.Icc (0 : ℝ) T)
    (hCg : 0 < Cg)
    (hGmeas : MeasurableSet {Z : Config N | PredictionGood Cg α T f χ flow s N Z})
    (hgoodprob : ∀ D : ℝ, (productLaw f s N).real
        {Z : Config N | ¬ PredictionGood Cg α T f χ flow s N Z} ≤ (N : ℝ) ^ (-D))
    (hΔ_int : Integrable (allRTailDeltaMean (T := T) (f := f) α s N i j)
        (productLaw f s N))
    (hΔ_memLp : MemLp (allRTailDeltaMean (T := T) (f := f) α s N i j)
        (ENNReal.ofReal p) (productLaw f s N))
    (hΔ_moment : (∫ Z, (allRTailDeltaMean (T := T) (f := f) α s N i j Z) ^ p
        ∂(productLaw f s N)) ≤ Cm)
    (hΔ_mean_bound : (∫ Z, allRTailDeltaMean (T := T) (f := f) α s N i j Z
        ∂(productLaw f s N)) ≤ CΔ * (N : ℝ) ^ KΔ)
    (hTail_int : Integrable (allRTailMean α χ row N flow s i j n) (productLaw f s N))
    (hp1 : 1 < p) (hCm : 0 ≤ Cm)
    (hscalar : allRTailScalarSmall row N n Cg η Cm p CΔ KΔ) :
    (∫ Z, allRTailMean α χ row N flow s i j n Z ∂(productLaw f s N)) ≤
      2 * (N : ℝ) ^ η * (N : ℝ)⁻¹ := by
  classical
  let μ := productLaw f s N
  let I := predictionIndexSet i j
  let J0 : Config N → Fin N → Fin N → ℝ :=
    fun Z => predictionJMatrix row N (signB row N) flow.Φ s Z
  let J1 : Config N → Fin N → Fin N → ℝ :=
    fun Z => predictionJMatrix row N (signBPrime row N) flow.Φ s Z
  let Dm : Config N → ℝ := allRTailDeltaMean (T := T) (f := f) α s N i j
  let Gset : Set (Config N) := {Z | PredictionGood Cg α T f χ flow s N Z}
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt hN)
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  -- good-event pointwise bound
  have hgood_le : ∀ Z, Z ∈ Gset →
      allRTailMean α χ row N flow s i j n Z ≤
        (N : ℝ) ^ (-100 : ℝ) * Dm Z := by
    intro Z hZ
    have hex : ∃ rrow : Fin 2, row = signRowOf rrow := by
      rcases hrow with h | h
      · exact ⟨0, by rw [h, signRowOf_zero]⟩
      · exact ⟨1, by rw [h, signRowOf_one]⟩
    obtain ⟨rrow, hrrow⟩ := hex
    have hrow0 : ∀ k ∈ I,
        predictionRowSum (J0 Z) I k ≤ 65 * (Cg * predictionTarget row N 0) := by
      intro k hk
      have hKH : ∀ k' p' : Fin N,
          predictionJ row N (predictionRadii row N (0 : Fin 2)) flow.Φ s k' p' Z ≤
            65 * predictionH row N (predictionRadii row N (0 : Fin 2)) flow.Φ s k' p' Z := by
        intro k' p'
        rw [predictionRadii_zero]
        exact predictionJ_le_predictionH_65 (Z := Z) hframe hrow hN hs (Or.inl rfl) k' p'
      have h := predictionRowSum_J_le_good (Cg := Cg) (K := 65) hCg.le
        (by norm_num : (0 : ℝ) ≤ 65) hZ hrow hN hrrow (0 : Fin 2) hKH i j
      simpa [I, J0, predictionRadii_zero] using h k hk
    have hrow1 : ∀ k ∈ I,
        predictionRowSum (J1 Z) I k ≤ 65 * (Cg * predictionTarget row N 1) := by
      intro k hk
      have hKH : ∀ k' p' : Fin N,
          predictionJ row N (predictionRadii row N (1 : Fin 2)) flow.Φ s k' p' Z ≤
            65 * predictionH row N (predictionRadii row N (1 : Fin 2)) flow.Φ s k' p' Z := by
        intro k' p'
        rw [predictionRadii_one]
        exact predictionJ_le_predictionH_65 (Z := Z) hframe hrow hN hs (Or.inr rfl) k' p'
      have h := predictionRowSum_J_le_good (Cg := Cg) (K := 65) hCg.le
        (by norm_num : (0 : ℝ) ≤ 65) hZ hrow hN hrrow (1 : Fin 2) hKH i j
      simpa [I, J1, predictionRadii_one] using h k hk
    have hrho0 : 0 ≤ 65 * (Cg * predictionTarget row N 0) := by
      have hpos := predictionTarget_pos row hrow hN 0
      positivity
    have hrho1 : 0 ≤ 65 * (Cg * predictionTarget row N 1) := by
      have hpos := predictionTarget_pos row hrow hN 1
      positivity
    have hfactor : 2 * (65 * (Cg * predictionTarget row N 1)) *
        (2 * (65 * (Cg * predictionTarget row N 0))) ^ (n - 1) ≤
        (N : ℝ) ^ (-100 : ℝ) := hscalar.1
    exact allRTailMean_le_good χ row hrow hN hn hrho0 hrho1
      (by simpa [I, J0] using hrow0) (by simpa [I, J1] using hrow1) hfactor
  -- global deterministic bound
  have hdet_le : ∀ Z, allRTailMean α χ row N flow s i j n Z ≤
      ((1 + 4 * 65 : ℝ) ^ n * (N : ℝ) ^ (allRBadExp row * (n : ℝ))) * Dm Z := by
    intro Z
    have hdet0 : ∀ k ∈ I,
        predictionRowSum (J0 Z) I k ≤
          65 * (signH row N) ^ 2 * (1 + (signB row N) ^ (-3 + (row.d : ℝ))) := by
      intro k hk
      exact predictionRowSum_J_le_det hrow hN (by norm_num : (0 : ℝ) ≤ 65)
        (signB_pos' row hN) (signB_le_signH row hrow hN)
        (fun k' p' => predictionJ_le_predictionH_65 (Z := Z) hframe hrow hN hs
          (Or.inl rfl) k' p') I k
    have hdet1 : ∀ k ∈ I,
        predictionRowSum (J1 Z) I k ≤
          65 * (signH row N) ^ 2 * (1 + (signBPrime row N) ^ (-3 + (row.d : ℝ))) := by
      intro k hk
      exact predictionRowSum_J_le_det hrow hN (by norm_num : (0 : ℝ) ≤ 65)
        (signBPrime_pos' row hN) (signBPrime_le_signH row hrow hN)
        (fun k' p' => predictionJ_le_predictionH_65 (Z := Z) hframe hrow hN hs
          (Or.inr rfl) k' p') I k
    have h := allRTailMean_le_bad χ row hrow hN hn (by norm_num : (0 : ℝ) ≤ 65)
      (by simpa [I, J0] using hdet0) (by simpa [I, J1] using hdet1)
    simpa [I, J0, J1, Dm] using h
  -- good-event integral
  have hG_le : (∫ Z in Gset, allRTailMean α χ row N flow s i j n Z ∂μ) ≤
      (N : ℝ) ^ η * (N : ℝ)⁻¹ := by
    have hc_nn : 0 ≤ (N : ℝ) ^ (-100 : ℝ) := Real.rpow_nonneg hNpos.le _
    have hmono : (∫ Z in Gset, allRTailMean α χ row N flow s i j n Z ∂μ) ≤
        ∫ Z in Gset, (N : ℝ) ^ (-100 : ℝ) * Dm Z ∂μ := by
      refine setIntegral_mono_on hTail_int.integrableOn (hΔ_int.const_mul _).integrableOn
        hGmeas ?_
      intro Z hZ
      exact hgood_le Z hZ
    have hΔG : (∫ Z in Gset, Dm Z ∂μ) ≤ ∫ Z, Dm Z ∂μ :=
      setIntegral_le_integral hΔ_int
        (Eventually.of_forall fun Z => allRTailDeltaMean_nonneg (T := T) (f := f) α s N i j Z)
    calc (∫ Z in Gset, allRTailMean α χ row N flow s i j n Z ∂μ)
        ≤ ∫ Z in Gset, (N : ℝ) ^ (-100 : ℝ) * Dm Z ∂μ := hmono
      _ = (N : ℝ) ^ (-100 : ℝ) * ∫ Z in Gset, Dm Z ∂μ := by rw [integral_const_mul]
      _ ≤ (N : ℝ) ^ (-100 : ℝ) * ∫ Z, Dm Z ∂μ :=
          mul_le_mul_of_nonneg_left hΔG hc_nn
      _ ≤ (N : ℝ) ^ (-100 : ℝ) * (CΔ * (N : ℝ) ^ KΔ) :=
          mul_le_mul_of_nonneg_left (by simpa [Dm, μ] using hΔ_mean_bound) hc_nn
      _ ≤ (N : ℝ) ^ η * (N : ℝ)⁻¹ := hscalar.2.2
  -- bad-event integral
  have hbad_le : (∫ Z in Gsetᶜ, allRTailMean α χ row N flow s i j n Z ∂μ) ≤
      (N : ℝ) ^ η * (N : ℝ)⁻¹ := by
    let Kbad : ℝ := allRBadExp row * (n : ℝ)
    let Cbad : ℝ := (1 + 4 * 65 : ℝ) ^ n * (N : ℝ) ^ Kbad
    have hCbad0 : 0 ≤ Cbad := by
      dsimp [Cbad]
      have := Real.rpow_nonneg hNpos.le Kbad
      positivity
    have hCbad_int : Integrable (fun Z => Cbad * Dm Z) μ :=
      hΔ_int.const_mul Cbad
    have hmono : (∫ Z in Gsetᶜ, allRTailMean α χ row N flow s i j n Z ∂μ) ≤
        ∫ Z in Gsetᶜ, Cbad * Dm Z ∂μ := by
      refine setIntegral_mono_on hTail_int.integrableOn hCbad_int.integrableOn
        hGmeas.compl ?_
      intro Z _
      simpa [Cbad, Kbad, Dm, μ, I, J0, J1] using hdet_le Z
    have hHolder_le : (∫ Z in Gsetᶜ, Dm Z ∂μ) ≤
        Cm ^ (1 / p) * (N : ℝ) ^ (-(Kbad + |η| + 3)) := by
      let q : ℝ := p / (p - 1)
      have hp_pos : 0 < p := by linarith
      have hp_sub : 0 < p - 1 := by linarith
      have hq0 : 0 < q := by dsimp [q]; exact div_pos hp_pos hp_sub
      have hpq : p.HolderConjugate q := by
        rw [Real.holderConjugate_iff]
        refine ⟨hp1, ?_⟩
        dsimp [q]
        field_simp [hp_pos.ne', hp_sub.ne']
        ring
      have hHolder := setIntegral_le_moment_rpow hp1 hq0 hpq hΔ_memLp
        (fun Z => allRTailDeltaMean_nonneg (T := T) (f := f) α s N i j Z)
        hGmeas.compl hΔ_moment
      let D : ℝ := (Kbad + |η| + 3) * q
      have hGcompl : Gsetᶜ = {Z : Config N | ¬ PredictionGood Cg α T f χ flow s N Z} := by
        ext Z
        simp [Gset]
      have hprobD : μ.real Gsetᶜ ≤ (N : ℝ) ^ (-D) := by
        rw [hGcompl]
        simpa [μ] using hgoodprob D
      have hreal_nn : 0 ≤ (μ.real Gsetᶜ) := measureReal_nonneg
      have hpinv_q : 0 ≤ 1 / q := by positivity
      have hpow_le := Real.rpow_le_rpow hreal_nn hprobD hpinv_q
      have hpow_eq : ((N : ℝ) ^ (-D)) ^ (1 / q) =
          (N : ℝ) ^ (-(Kbad + |η| + 3)) := by
        rw [← Real.rpow_mul hNpos.le]
        congr 1
        dsimp [D]
        field_simp [hq0.ne']
      have hpow_le' : (μ.real Gsetᶜ) ^ (1 / q) ≤
          (N : ℝ) ^ (-(Kbad + |η| + 3)) := by
        rw [hpow_eq] at hpow_le
        exact hpow_le
      exact le_trans hHolder
        (mul_le_mul_of_nonneg_left hpow_le' (Real.rpow_nonneg hCm _))
    have hbad_final : (∫ Z in Gsetᶜ, Cbad * Dm Z ∂μ) ≤
        (N : ℝ) ^ η * (N : ℝ)⁻¹ := by
      rw [integral_const_mul]
      have hEq : Cbad * (∫ Z in Gsetᶜ, Dm Z ∂μ) ≤
          Cbad * (Cm ^ (1 / p) * (N : ℝ) ^ (-(Kbad + |η| + 3))) :=
        mul_le_mul_of_nonneg_left hHolder_le hCbad0
      have hcombine : Cbad * (Cm ^ (1 / p) * (N : ℝ) ^ (-(Kbad + |η| + 3))) =
          ((1 + 4 * 65 : ℝ) ^ n * Cm ^ (1 / p)) * (N : ℝ) ^ (-|η| - 3) := by
        dsimp [Cbad]
        have hexp : Kbad + (-(Kbad + |η| + 3)) = -|η| - 3 := by ring
        calc (1 + 4 * 65 : ℝ) ^ n * (N : ℝ) ^ Kbad *
              (Cm ^ (1 / p) * (N : ℝ) ^ (-(Kbad + |η| + 3)))
            = ((1 + 4 * 65 : ℝ) ^ n * Cm ^ (1 / p)) *
                ((N : ℝ) ^ Kbad * (N : ℝ) ^ (-(Kbad + |η| + 3))) := by ring
          _ = ((1 + 4 * 65 : ℝ) ^ n * Cm ^ (1 / p)) * (N : ℝ) ^ (-|η| - 3) := by
              rw [← Real.rpow_add hNpos, hexp]
      have hscalar2 : ((1 + 4 * 65 : ℝ) ^ n * Cm ^ (1 / p)) *
          (N : ℝ) ^ (-|η| - 3) ≤ (N : ℝ) ^ (η - 2) := hscalar.2.1
      have hle_exp : (N : ℝ) ^ (η - 2) ≤ (N : ℝ) ^ η * (N : ℝ)⁻¹ := by
        have hηle : η - 2 ≤ η + (-1) := by linarith
        calc (N : ℝ) ^ (η - 2) ≤ (N : ℝ) ^ (η + (-1)) :=
              Real.rpow_le_rpow_of_exponent_le hN1 hηle
          _ = (N : ℝ) ^ η * (N : ℝ) ^ (-1 : ℝ) := Real.rpow_add hNpos η (-1)
          _ = (N : ℝ) ^ η * (N : ℝ)⁻¹ := by rw [Real.rpow_neg_one]
      calc Cbad * (∫ Z in Gsetᶜ, Dm Z ∂μ)
          ≤ Cbad * (Cm ^ (1 / p) * (N : ℝ) ^ (-(Kbad + |η| + 3))) := hEq
        _ = ((1 + 4 * 65 : ℝ) ^ n * Cm ^ (1 / p)) * (N : ℝ) ^ (-|η| - 3) := hcombine
        _ ≤ (N : ℝ) ^ (η - 2) := hscalar2
        _ ≤ (N : ℝ) ^ η * (N : ℝ)⁻¹ := hle_exp
    exact le_trans hmono hbad_final
  have hsplit := integral_add_compl (μ := μ)
    (f := allRTailMean α χ row N flow s i j n) hGmeas hTail_int
  calc (∫ Z, allRTailMean α χ row N flow s i j n Z ∂μ)
      = (∫ Z in Gset, allRTailMean α χ row N flow s i j n Z ∂μ) +
          (∫ Z in Gsetᶜ, allRTailMean α χ row N flow s i j n Z ∂μ) := hsplit.symm
    _ ≤ (N : ℝ) ^ η * (N : ℝ)⁻¹ + (N : ℝ) ^ η * (N : ℝ)⁻¹ :=
        add_le_add hG_le hbad_le
    _ = 2 * (N : ℝ) ^ η * (N : ℝ)⁻¹ := by ring


lemma measurable_allRTailMean' {α T : ℝ} {f : ℝ → Phase → ℝ} (χ : ℝ → ℝ)
    (hbase : BaseProfile α T f) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T)
    (row : ScalesRow) {N : ℕ} (flow : IndependentVlasovFlow α T f) (i j : Fin N)
    (n : ℕ) (hN : 1 ≤ N) :
    Measurable (fun Z : Config N => allRTailMean α χ row N flow s i j n Z) := by
  unfold allRTailMean predictionRowMean
  refine measurable_const.mul (Finset.measurable_sum _ fun k _ => ?_)
  have hΔ : ∀ p : Fin N, Measurable (fun Z : Config N =>
      ‖predictionDelta α f s N Z p‖) :=
    fun p => measurable_predictionDelta_norm hbase hs N p
  have hpow := measurable_predictionBStarPow_Z
    (I := predictionIndexSet i j)
    (J := fun Z => predictionJMatrix row N (signB row N) flow.Φ s Z)
    (v := fun Z p => ‖predictionDelta α f s N Z p‖)
    (fun k' p' => measurable_predictionJMatrix_Z (α := α) (T := T) (f := f)
      flow s (row := row) hN (signB_pos' row hN) k' p')
    hΔ (n - 1)
  refine measurable_predictionBStar_Z (I := predictionIndexSet i j) ?_ hpow k
  intro k' p'
  exact measurable_predictionJMatrix_Z (α := α) (T := T) (f := f)
    flow s (row := row) hN (signBPrime_pos' row hN) k' p'

lemma integrable_allRTailMean_of_delta
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {flow : IndependentVlasovFlow α T f} {s : ℝ} {N : ℕ} {i j : Fin N} {n : ℕ}
    (hbase : BaseProfile α T f) (hframe : IsVlasovFrame α T f flow.Φ)
    (hrow : IsSignScaleRow row) (hN : 1 ≤ N) (hn : 2 ≤ n)
    (hs : s ∈ Set.Icc (0 : ℝ) T)
    (hΔ_int : Integrable (allRTailDeltaMean (T := T) (f := f) α s N i j)
      (productLaw f s N)) :
    Integrable (allRTailMean α χ row N flow s i j n) (productLaw f s N) := by
  classical
  let I := predictionIndexSet i j
  let J0 : Config N → Fin N → Fin N → ℝ :=
    fun Z => predictionJMatrix row N (signB row N) flow.Φ s Z
  let J1 : Config N → Fin N → Fin N → ℝ :=
    fun Z => predictionJMatrix row N (signBPrime row N) flow.Φ s Z
  let Dm : Config N → ℝ := allRTailDeltaMean (T := T) (f := f) α s N i j
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt hN)
  have hmeas := measurable_allRTailMean' χ hbase hs row flow i j n hN
  have hcoeff0 : 0 ≤ (1 + 4 * 65 : ℝ) ^ n *
      (N : ℝ) ^ (allRBadExp row * (n : ℝ)) := by
    have := Real.rpow_nonneg hNpos.le (allRBadExp row * (n : ℝ))
    positivity
  have hdom : Integrable (fun Z => ((1 + 4 * 65 : ℝ) ^ n *
      (N : ℝ) ^ (allRBadExp row * (n : ℝ))) * Dm Z) (productLaw f s N) :=
    hΔ_int.const_mul _
  refine Integrable.mono' hdom hmeas.aestronglyMeasurable ?_
  filter_upwards with Z
  have hdet0 : ∀ k ∈ I,
      predictionRowSum (J0 Z) I k ≤
        65 * (signH row N) ^ 2 * (1 + (signB row N) ^ (-3 + (row.d : ℝ))) := by
    intro k hk
    exact predictionRowSum_J_le_det hrow hN (by norm_num : (0 : ℝ) ≤ 65)
      (signB_pos' row hN) (signB_le_signH row hrow hN)
      (fun k' p' => predictionJ_le_predictionH_65 (Z := Z) hframe hrow hN hs
        (Or.inl rfl) k' p') I k
  have hdet1 : ∀ k ∈ I,
      predictionRowSum (J1 Z) I k ≤
        65 * (signH row N) ^ 2 * (1 + (signBPrime row N) ^ (-3 + (row.d : ℝ))) := by
    intro k hk
    exact predictionRowSum_J_le_det hrow hN (by norm_num : (0 : ℝ) ≤ 65)
      (signBPrime_pos' row hN) (signBPrime_le_signH row hrow hN)
      (fun k' p' => predictionJ_le_predictionH_65 (Z := Z) hframe hrow hN hs
        (Or.inr rfl) k' p') I k
  have hbound := allRTailMean_le_bad χ row hrow hN hn
    (by norm_num : (0 : ℝ) ≤ 65) (by simpa [I, J0] using hdet0)
    (by simpa [I, J1] using hdet1)
  have hnn := allRTailMean_nonneg χ row flow s i j n Z hrow hN
  rw [Real.norm_eq_abs, abs_of_nonneg hnn]
  exact hbound

/-- `tail_mean_field` without the explicit `hTail_int` input: the
integrability of the tail mean row is derived from the integrability of
the discrepancy mean row and the global deterministic bound. -/
theorem tail_mean_field_of_profile
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {flow : IndependentVlasovFlow α T f} {n : ℕ} {s : ℝ} {N : ℕ}
    {i j : Fin N} {η Cg Cm p CΔ KΔ : ℝ}
    (hbase : BaseProfile α T f)
    (hμ : IsProbabilityMeasure (productLaw f s N))
    (hframe : IsVlasovFrame α T f flow.Φ)
    (hrow : IsSignScaleRow row) (hN : 1 ≤ N) (hn : 2 ≤ n)
    (hs : s ∈ Set.Icc (0 : ℝ) T)
    (hCg : 0 < Cg)
    (hGmeas : MeasurableSet {Z : Config N | PredictionGood Cg α T f χ flow s N Z})
    (hgoodprob : ∀ D : ℝ, (productLaw f s N).real
        {Z : Config N | ¬ PredictionGood Cg α T f χ flow s N Z} ≤ (N : ℝ) ^ (-D))
    (hΔ_int : Integrable (allRTailDeltaMean (T := T) (f := f) α s N i j)
        (productLaw f s N))
    (hΔ_memLp : MemLp (allRTailDeltaMean (T := T) (f := f) α s N i j)
        (ENNReal.ofReal p) (productLaw f s N))
    (hΔ_moment : (∫ Z, (allRTailDeltaMean (T := T) (f := f) α s N i j Z) ^ p
        ∂(productLaw f s N)) ≤ Cm)
    (hΔ_mean_bound : (∫ Z, allRTailDeltaMean (T := T) (f := f) α s N i j Z
        ∂(productLaw f s N)) ≤ CΔ * (N : ℝ) ^ KΔ)
    (hp1 : 1 < p) (hCm : 0 ≤ Cm)
    (hscalar : allRTailScalarSmall row N n Cg η Cm p CΔ KΔ) :
    (∫ Z, allRTailMean α χ row N flow s i j n Z ∂(productLaw f s N)) ≤
      2 * (N : ℝ) ^ η * (N : ℝ)⁻¹ :=
  tail_mean_field hμ hframe hrow hN hn hs hCg hGmeas hgoodprob hΔ_int hΔ_memLp
    hΔ_moment hΔ_mean_bound
    (integrable_allRTailMean_of_delta hbase hframe hrow hN hn hs hΔ_int)
    hp1 hCm hscalar


/-- `tail_mean_field` with the `S10RowInputs.tail_mean` expression written
out (definitionally equal to `allRTailMean`). -/
theorem tail_mean_S10RowInputs_field
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {flow : IndependentVlasovFlow α T f} {n : ℕ} {s : ℝ} {N : ℕ}
    {i j : Fin N} {η Cg Cm p CΔ KΔ : ℝ}
    (hμ : IsProbabilityMeasure (productLaw f s N))
    (hframe : IsVlasovFrame α T f flow.Φ)
    (hrow : IsSignScaleRow row) (hN : 1 ≤ N) (hn : 2 ≤ n)
    (hs : s ∈ Set.Icc (0 : ℝ) T)
    (hCg : 0 < Cg)
    (hGmeas : MeasurableSet {Z : Config N | PredictionGood Cg α T f χ flow s N Z})
    (hgoodprob : ∀ D : ℝ, (productLaw f s N).real
        {Z : Config N | ¬ PredictionGood Cg α T f χ flow s N Z} ≤ (N : ℝ) ^ (-D))
    (hΔ_int : Integrable (allRTailDeltaMean (T := T) (f := f) α s N i j)
        (productLaw f s N))
    (hΔ_memLp : MemLp (allRTailDeltaMean (T := T) (f := f) α s N i j)
        (ENNReal.ofReal p) (productLaw f s N))
    (hΔ_moment : (∫ Z, (allRTailDeltaMean (T := T) (f := f) α s N i j Z) ^ p
        ∂(productLaw f s N)) ≤ Cm)
    (hΔ_mean_bound : (∫ Z, allRTailDeltaMean (T := T) (f := f) α s N i j Z
        ∂(productLaw f s N)) ≤ CΔ * (N : ℝ) ^ KΔ)
    (hTail_int : Integrable (allRTailMean α χ row N flow s i j n) (productLaw f s N))
    (hp1 : 1 < p) (hCm : 0 ≤ Cm)
    (hscalar : allRTailScalarSmall row N n Cg η Cm p CΔ KΔ) :
    (∫ Z, predictionRowMean (predictionIndexSet i j)
      (fun k => predictionBStar (predictionJMatrix row N (signBPrime row N) flow.Φ s Z)
        (predictionIndexSet i j)
        (predictionBStarPow (predictionJMatrix row N (signB row N) flow.Φ s Z)
          (predictionIndexSet i j) (n - 1)
          (fun p => ‖predictionDelta α f s N Z p‖)) k)
      ∂(productLaw f s N)) ≤
      2 * (N : ℝ) ^ η * (N : ℝ)⁻¹ := by
  simpa [allRTailMean] using
    tail_mean_field hμ hframe hrow hN hn hs hCg hGmeas hgoodprob hΔ_int hΔ_memLp
      hΔ_moment hΔ_mean_bound hTail_int hp1 hCm hscalar


/-- `int_tail` of `S10RowInputs` with the tail expression written out. -/
theorem int_tail_S10RowInputs
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {flow : IndependentVlasovFlow α T f} {n : ℕ} {s : ℝ} {N : ℕ}
    {i j : Fin N}
    (hbase : BaseProfile α T f) (hframe : IsVlasovFrame α T f flow.Φ)
    (hrow : IsSignScaleRow row) (hN : 1 ≤ N) (hn : 2 ≤ n)
    (hs : s ∈ Set.Icc (0 : ℝ) T)
    (hΔ_int : Integrable (allRTailDeltaMean (T := T) (f := f) α s N i j)
      (productLaw f s N)) :
    Integrable (fun Z => predictionRowMean (predictionIndexSet i j)
      (fun k => predictionBStar (predictionJMatrix row N (signBPrime row N) flow.Φ s Z)
        (predictionIndexSet i j)
        (predictionBStarPow (predictionJMatrix row N (signB row N) flow.Φ s Z)
          (predictionIndexSet i j) (n - 1)
          (fun p => ‖predictionDelta α f s N Z p‖)) k))
      (productLaw f s N) := by
  change Integrable (allRTailMean α χ row N flow s i j n) (productLaw f s N)
  exact integrable_allRTailMean_of_delta hbase hframe hrow hN hn hs hΔ_int


end RieszChaos.ProofsB.S10
