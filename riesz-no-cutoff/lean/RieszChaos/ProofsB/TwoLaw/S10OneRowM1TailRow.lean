module

public import RieszChaos.ProofsB.TwoLaw.TwoLawBase
public import RieszChaos.ProofsB.S10.OneRow.M1TailRow
public import RieszChaos.ProofsB.TwoLaw.S10AllRS10AllRCore

/-! Version for two laws of
`RieszChaos.ProofsB.S10.OneRow.M1TailRow`:
the paths and the field are those of the profile `f`, the particles are sampled
from `lawN N`, and the estimates for one particle hold for a majorant `lawD`. See `TwoLawBase`. -/

set_option autoImplicit false
set_option linter.all false

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal

open RieszChaos RieszChaos.ProofsB.TwoLaw

namespace RieszChaos.ProofsB.S10.M1

open RieszChaos
open RieszChaos.ProofsB
open RieszChaos.ProofsB.S10

theorem tail_mean_field_row_probD_gen {lawN : ℕ → ℝ → Phase → ℝ}
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {flow : IndependentVlasovFlow α T f} {n : ℕ} {s : ℝ} {N : ℕ}
    {i j : Fin N} {η Cg Cm p CΔ KΔ : ℝ}
    (hμ : IsProbabilityMeasure (productLaw (lawN N) s N))
    (hframe : IsVlasovFrame α T f flow.Φ)
    (hrow : IsSignScaleRow row) (hN : 1 ≤ N) (hn : 2 ≤ n)
    (hs : s ∈ Set.Icc (0 : ℝ) T)
    (hCg : 0 < Cg)
    (hGmeas : MeasurableSet {Z : Config N | PredictionGoodRow Cg α T f χ row flow s N Z})
    (hgoodprob : (productLaw (lawN N) s N).real
        {Z : Config N | ¬ PredictionGoodRow Cg α T f χ row flow s N Z} ≤
        (N : ℝ) ^ (-((allRBadExp row * (n : ℝ) + |η| + 3) * (p / (p - 1)))))
    (hΔ_int : Integrable (allRTailDeltaMean (T := T) (f := f) α s N i j)
        (productLaw (lawN N) s N))
    (hΔ_memLp : MemLp (allRTailDeltaMean (T := T) (f := f) α s N i j)
        (ENNReal.ofReal p) (productLaw (lawN N) s N))
    (hΔ_moment : (∫ Z, (allRTailDeltaMean (T := T) (f := f) α s N i j Z) ^ p
        ∂(productLaw (lawN N) s N)) ≤ Cm)
    (hΔ_mean_bound : (∫ Z, allRTailDeltaMean (T := T) (f := f) α s N i j Z
        ∂(productLaw (lawN N) s N)) ≤ CΔ * (N : ℝ) ^ KΔ)
    (hTail_int : Integrable (allRTailMean α χ row N flow s i j n) (productLaw (lawN N) s N))
    (hp1 : 1 < p) (hCm : 0 ≤ Cm)
    (hscalar : allRTailScalarSmall row N n Cg η Cm p CΔ KΔ) :
    (∫ Z, allRTailMean α χ row N flow s i j n Z ∂(productLaw (lawN N) s N)) ≤
      2 * (N : ℝ) ^ η * (N : ℝ)⁻¹ := by
  classical
  let μ := productLaw (lawN N) s N
  let I := predictionIndexSet i j
  let J0 : Config N → Fin N → Fin N → ℝ :=
    fun Z => predictionJMatrix row N (signB row N) flow.Φ s Z
  let J1 : Config N → Fin N → Fin N → ℝ :=
    fun Z => predictionJMatrix row N (signBPrime row N) flow.Φ s Z
  let Dm : Config N → ℝ := allRTailDeltaMean (T := T) (f := f) α s N i j
  let Gset : Set (Config N) := {Z | PredictionGoodRow Cg α T f χ row flow s N Z}
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt hN)
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  
  have hgood_le : ∀ Z, Z ∈ Gset →
      allRTailMean α χ row N flow s i j n Z ≤
        (N : ℝ) ^ (-100 : ℝ) * Dm Z := by
    intro Z hZ
    have hrow0 : ∀ k ∈ I,
        predictionRowSum (J0 Z) I k ≤ 65 * (Cg * predictionTarget row N 0) := by
      intro k hk
      have hKH : ∀ k' p' : Fin N,
          predictionJ row N (predictionRadii row N (0 : Fin 2)) flow.Φ s k' p' Z ≤
            65 * predictionH row N (predictionRadii row N (0 : Fin 2)) flow.Φ s k' p' Z := by
        intro k' p'
        rw [predictionRadii_zero]
        exact predictionJ_le_predictionH_65_gen (Z := Z) hframe hrow hN hs (Or.inl rfl) k' p'
      have h := predictionRowSum_J_le_good_row (Cg := Cg) (K := 65)
        (by norm_num : (0 : ℝ) ≤ 65) hZ hrow hN (0 : Fin 2) hKH i j
      simpa [I, J0, predictionRadii_zero] using h k hk
    have hrow1 : ∀ k ∈ I,
        predictionRowSum (J1 Z) I k ≤ 65 * (Cg * predictionTarget row N 1) := by
      intro k hk
      have hKH : ∀ k' p' : Fin N,
          predictionJ row N (predictionRadii row N (1 : Fin 2)) flow.Φ s k' p' Z ≤
            65 * predictionH row N (predictionRadii row N (1 : Fin 2)) flow.Φ s k' p' Z := by
        intro k' p'
        rw [predictionRadii_one]
        exact predictionJ_le_predictionH_65_gen (Z := Z) hframe hrow hN hs (Or.inr rfl) k' p'
      have h := predictionRowSum_J_le_good_row (Cg := Cg) (K := 65)
        (by norm_num : (0 : ℝ) ≤ 65) hZ hrow hN (1 : Fin 2) hKH i j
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
  
  have hdet_le : ∀ Z, allRTailMean α χ row N flow s i j n Z ≤
      ((1 + 4 * 65 : ℝ) ^ n * (N : ℝ) ^ (allRBadExp row * (n : ℝ))) * Dm Z := by
    intro Z
    have hdet0 : ∀ k ∈ I,
        predictionRowSum (J0 Z) I k ≤
          65 * (signH row N) ^ 2 * (1 + (signB row N) ^ (-3 + (row.d : ℝ))) := by
      intro k hk
      exact predictionRowSum_J_le_det hrow hN (by norm_num : (0 : ℝ) ≤ 65)
        (signB_pos' row hN) (signB_le_signH row hrow hN)
        (fun k' p' => predictionJ_le_predictionH_65_gen (Z := Z) hframe hrow hN hs
          (Or.inl rfl) k' p') I k
    have hdet1 : ∀ k ∈ I,
        predictionRowSum (J1 Z) I k ≤
          65 * (signH row N) ^ 2 * (1 + (signBPrime row N) ^ (-3 + (row.d : ℝ))) := by
      intro k hk
      exact predictionRowSum_J_le_det hrow hN (by norm_num : (0 : ℝ) ≤ 65)
        (signBPrime_pos' row hN) (signBPrime_le_signH row hrow hN)
        (fun k' p' => predictionJ_le_predictionH_65_gen (Z := Z) hframe hrow hN hs
          (Or.inr rfl) k' p') I k
    have h := allRTailMean_le_bad χ row hrow hN hn (by norm_num : (0 : ℝ) ≤ 65)
      (by simpa [I, J0] using hdet0) (by simpa [I, J1] using hdet1)
    simpa [I, J0, J1, Dm] using h
  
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
      have hGcompl : Gsetᶜ = {Z : Config N | ¬ PredictionGoodRow Cg α T f χ row flow s N Z} := by
        ext Z
        simp [Gset]
      have hprobD : μ.real Gsetᶜ ≤ (N : ℝ) ^ (-D) := by
        rw [hGcompl]
        have hDeq : D = (allRBadExp row * (n : ℝ) + |η| + 3) * (p / (p - 1)) := by
          dsimp [D, Kbad, q]
        rw [hDeq]
        simpa [μ] using hgoodprob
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

end RieszChaos.ProofsB.S10.M1
