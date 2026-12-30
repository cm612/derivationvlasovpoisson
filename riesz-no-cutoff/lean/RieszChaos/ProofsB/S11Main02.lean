module
public import RieszChaos.ProofsB.S11Main01

public import RieszChaos.ProofsB.S11Pair
public import RieszChaos.ProofsB.S3.GoodMainArithmetic

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped BigOperators Topology

namespace RieszChaos.ProofsB.S11

open RieszChaos
open RieszChaos.ProofsB.S10

/-! ## Splitting `transcostLHS` into good and bad parts -/

lemma transcostBound_le_row (row : ScalesRow) (hrow : IsSignScaleRow row) :
    ∀ᶠ N : ℕ in atTop,
      transcostBound row N ≤
        5 * transcostHscale row N * lengthScale (1 / 1250 : ℝ) N := by
  rcases hrow with rfl | rfl
  · filter_upwards [eventually_ge_atTop 1] with N hN1
    have hmul : ∀ p q : ℝ,
        lengthScale p N * lengthScale q N = lengthScale (p + q) N :=
      fun p q => lengthScale_mul p q hN1
    have hRd := signRstar_rpow_d_eq scalesRowSubcritical hN1
    have hHd := signH_rpow_d_eq scalesRowSubcritical hN1
    have hH2 := signH_pow_eq scalesRowSubcritical 2 hN1
    have hH4 := signH_pow_eq scalesRowSubcritical 4 hN1
    have hSm := signm_sq_eq scalesRowSubcritical hN1
    have hB := signB_rpow_one_add_d_eq scalesRowSubcritical hN1
    have hBp := signBPrime_rpow_one_add_d_eq scalesRowSubcritical hN1
    have hInvLS := fun p : ℝ => inv_lengthScale_eq p hN1
    have hNlen : (N : ℝ) = lengthScale (-1) N := (lengthScale_neg_one_eq N).symm
    let M1 : ℝ := (scalesRowSubcritical.Rstar : ℝ) * (scalesRowSubcritical.d : ℝ) +
      (scalesRowSubcritical.h : ℝ) * (scalesRowSubcritical.d : ℝ)
    let M2 : ℝ := (scalesRowSubcritical.Rstar : ℝ) * (scalesRowSubcritical.d : ℝ) - 1 +
      2 * (scalesRowSubcritical.m : ℝ) +
      (scalesRowSubcritical.b : ℝ) * (1 + (scalesRowSubcritical.d : ℝ))
    let M3a : ℝ := (scalesRowSubcritical.Rstar : ℝ) * (scalesRowSubcritical.d : ℝ) - 1 +
      4 * (scalesRowSubcritical.h : ℝ) +
      (scalesRowSubcritical.bPrime : ℝ) * (1 + (scalesRowSubcritical.d : ℝ))
    let M3b : ℝ := (scalesRowSubcritical.Rstar : ℝ) * (scalesRowSubcritical.d : ℝ) - 1 +
      6 * (scalesRowSubcritical.h : ℝ) +
      (scalesRowSubcritical.b : ℝ) * (1 + (scalesRowSubcritical.d : ℝ))
    let M3c : ℝ := (scalesRowSubcritical.Rstar : ℝ) * (scalesRowSubcritical.d : ℝ) +
      2 * (scalesRowSubcritical.h : ℝ)
    have hTB_eq : transcostBound scalesRowSubcritical N =
        lengthScale M1 N + lengthScale M2 N + lengthScale M3a N +
          lengthScale M3b N + lengthScale M3c N := by
      unfold transcostBound
      simp only [hRd, hHd, hH2, hH4, hSm, hB, hBp, hNlen, hmul, mul_add, hInvLS,
        M1, M2, M3a, M3b, M3c]
      ring_nf
    have hM1 : lengthScale M1 N ≤ lengthScale (1 / 1250 : ℝ) N := by
      refine lengthScale_le_of_le hN1 ?_
      dsimp [M1]
      norm_num [scalesRowSubcritical]
    have hM2 : lengthScale M2 N ≤ lengthScale (1 / 1250 : ℝ) N := by
      refine lengthScale_le_of_le hN1 ?_
      dsimp [M2]
      norm_num [scalesRowSubcritical]
    have hM3a : lengthScale M3a N ≤ lengthScale (1 / 1250 : ℝ) N := by
      refine lengthScale_le_of_le hN1 ?_
      dsimp [M3a]
      norm_num [scalesRowSubcritical]
    have hM3b : lengthScale M3b N ≤ lengthScale (1 / 1250 : ℝ) N := by
      refine lengthScale_le_of_le hN1 ?_
      dsimp [M3b]
      norm_num [scalesRowSubcritical]
    have hM3c : lengthScale M3c N ≤ lengthScale (1 / 1250 : ℝ) N := by
      refine lengthScale_le_of_le hN1 ?_
      dsimp [M3c]
      norm_num [scalesRowSubcritical]
    have hHscale : transcostHscale scalesRowSubcritical N = 1 := by
      unfold transcostHscale
      have hd0 : (scalesRowSubcritical.d : ℝ) ≠ 0 := by norm_num [scalesRowSubcritical]
      simp [hd0]
    calc transcostBound scalesRowSubcritical N
        = lengthScale M1 N + lengthScale M2 N + lengthScale M3a N +
            lengthScale M3b N + lengthScale M3c N := hTB_eq
      _ ≤ 5 * lengthScale (1 / 1250 : ℝ) N := by linarith [hM1, hM2, hM3a, hM3b, hM3c]
      _ = 5 * transcostHscale scalesRowSubcritical N * lengthScale (1 / 1250 : ℝ) N := by
          rw [hHscale]; ring
  · filter_upwards [eventually_ge_atTop 1] with N hN1
    have hmul : ∀ p q : ℝ,
        lengthScale p N * lengthScale q N = lengthScale (p + q) N :=
      fun p q => lengthScale_mul p q hN1
    have hRd := signRstar_rpow_d_eq scalesRowCoulomb hN1
    have hHd := signH_rpow_d_eq scalesRowCoulomb hN1
    have hH2 := signH_pow_eq scalesRowCoulomb 2 hN1
    have hH4 := signH_pow_eq scalesRowCoulomb 4 hN1
    have hSm := signm_sq_eq scalesRowCoulomb hN1
    have hB := signB_rpow_one_add_d_eq scalesRowCoulomb hN1
    have hBp := signBPrime_rpow_one_add_d_eq scalesRowCoulomb hN1
    have hInvLS := fun p : ℝ => inv_lengthScale_eq p hN1
    have hNlen : (N : ℝ) = lengthScale (-1) N := (lengthScale_neg_one_eq N).symm
    let M1 : ℝ := (scalesRowCoulomb.Rstar : ℝ) * (scalesRowCoulomb.d : ℝ) +
      (scalesRowCoulomb.h : ℝ) * (scalesRowCoulomb.d : ℝ)
    let M2 : ℝ := (scalesRowCoulomb.Rstar : ℝ) * (scalesRowCoulomb.d : ℝ) - 1 +
      2 * (scalesRowCoulomb.m : ℝ) +
      (scalesRowCoulomb.b : ℝ) * (1 + (scalesRowCoulomb.d : ℝ))
    let M3a : ℝ := (scalesRowCoulomb.Rstar : ℝ) * (scalesRowCoulomb.d : ℝ) - 1 +
      4 * (scalesRowCoulomb.h : ℝ) +
      (scalesRowCoulomb.bPrime : ℝ) * (1 + (scalesRowCoulomb.d : ℝ))
    let M3b : ℝ := (scalesRowCoulomb.Rstar : ℝ) * (scalesRowCoulomb.d : ℝ) - 1 +
      6 * (scalesRowCoulomb.h : ℝ) +
      (scalesRowCoulomb.b : ℝ) * (1 + (scalesRowCoulomb.d : ℝ))
    let M3c : ℝ := (scalesRowCoulomb.Rstar : ℝ) * (scalesRowCoulomb.d : ℝ) +
      2 * (scalesRowCoulomb.h : ℝ)
    have hTB_eq : transcostBound scalesRowCoulomb N =
        lengthScale M1 N + lengthScale M2 N + lengthScale M3a N +
          lengthScale M3b N + lengthScale M3c N := by
      unfold transcostBound
      simp only [hRd, hHd, hH2, hH4, hSm, hB, hBp, hNlen, hmul, mul_add, hInvLS,
        M1, M2, M3a, M3b, M3c]
      ring_nf
    let q0 : ℝ := 1 / 1250 - (scalesRowCoulomb.h : ℝ) / 2
    have hM1 : lengthScale M1 N ≤ lengthScale q0 N := by
      refine lengthScale_le_of_le hN1 ?_
      dsimp [M1, q0]
      norm_num [scalesRowCoulomb]
    have hM2 : lengthScale M2 N ≤ lengthScale q0 N := by
      refine lengthScale_le_of_le hN1 ?_
      dsimp [M2, q0]
      norm_num [scalesRowCoulomb]
    have hM3a : lengthScale M3a N ≤ lengthScale q0 N := by
      refine lengthScale_le_of_le hN1 ?_
      dsimp [M3a, q0]
      norm_num [scalesRowCoulomb]
    have hM3b : lengthScale M3b N ≤ lengthScale q0 N := by
      refine lengthScale_le_of_le hN1 ?_
      dsimp [M3b, q0]
      norm_num [scalesRowCoulomb]
    have hM3c : lengthScale M3c N ≤ lengthScale q0 N := by
      refine lengthScale_le_of_le hN1 ?_
      dsimp [M3c, q0]
      norm_num [scalesRowCoulomb]
    have hHscale : transcostHscale scalesRowCoulomb N =
        lengthScale (-((scalesRowCoulomb.h : ℝ) / 2)) N := by
      unfold transcostHscale
      have hd0 : (scalesRowCoulomb.d : ℝ) = 0 := by norm_num [scalesRowCoulomb]
      simp [hd0]
      unfold signH
      rw [lengthScale_rpow_eq _ _ hN1]
      congr 1
      ring
    have hprod : transcostHscale scalesRowCoulomb N * lengthScale (1 / 1250 : ℝ) N =
        lengthScale q0 N := by
      rw [hHscale, hmul]
      congr 1
      dsimp [q0]
      ring
    calc transcostBound scalesRowCoulomb N
        = lengthScale M1 N + lengthScale M2 N + lengthScale M3a N +
            lengthScale M3b N + lengthScale M3c N := hTB_eq
      _ ≤ 5 * lengthScale q0 N := by linarith [hM1, hM2, hM3a, hM3b, hM3c]
      _ = 5 * (transcostHscale scalesRowCoulomb N * lengthScale (1 / 1250 : ℝ) N) := by
          rw [hprod]
      _ = 5 * transcostHscale scalesRowCoulomb N * lengthScale (1 / 1250 : ℝ) N := by ring


lemma transcostBound_nonneg (row : ScalesRow) (hrow : IsSignScaleRow row)
    {N : ℕ} (hN : 1 ≤ N) : 0 ≤ transcostBound row N := by
  unfold transcostBound
  have hRd0 : 0 ≤ signRstar row N ^ (row.d : ℝ) :=
    Real.rpow_nonneg (lengthScale_pos (row.Rstar : ℝ) hN).le _
  have hBd0 : 0 ≤ signB row N ^ (1 + (row.d : ℝ)) :=
    Real.rpow_nonneg (signB_pos' row hN).le _
  have hHd0 : 0 ≤ (signH row N) ^ (row.d : ℝ) :=
    Real.rpow_nonneg (signH_pos'' row hN).le _
  have hbr0 : 0 ≤ (signH row N) ^ 2 * signBPrime row N ^ (1 + (row.d : ℝ)) +
      (signH row N) ^ 4 * signB row N ^ (1 + (row.d : ℝ)) + (N : ℝ)⁻¹ := by
    have h1 : 0 ≤ (signH row N) ^ 2 * signBPrime row N ^ (1 + (row.d : ℝ)) :=
      mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (signBPrime_pos' row hN).le _)
    have h2 : 0 ≤ (signH row N) ^ 4 * signB row N ^ (1 + (row.d : ℝ)) :=
      mul_nonneg (by positivity) hBd0
    have h3 : 0 ≤ (N : ℝ)⁻¹ := by positivity
    linarith
  refine mul_nonneg hRd0 (add_nonneg (add_nonneg hHd0 ?_) ?_)
  · exact mul_nonneg (mul_nonneg (by positivity) (sq_nonneg _)) hBd0
  · exact mul_nonneg (mul_nonneg (by positivity) (sq_nonneg _)) hbr0

lemma transcostLHS_nonneg
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {flow : IndependentVlasovFlow α T f} {n : ℕ} {s : ℝ}
    (hχ : SmoothCutoff χ) (hrow : IsSignScaleRow row) {N : ℕ} (hN : 1 ≤ N) :
    0 ≤ transcostLHS α T f χ row flow n s N := by
  unfold transcostLHS
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => ?_)
  refine Finset.sum_nonneg fun j _ => ?_
  refine intervalIntegral.integral_nonneg (signH_pos'' row hN).le fun u hu => ?_
  exact integral_nonneg fun Z => by
    refine mul_nonneg (oneMinus_mem_Icc hχ row hN hu.1 i j Z).1 ?_
    exact abs_nonneg _

lemma transcostHscale_pos (row : ScalesRow) (hrow : IsSignScaleRow row)
    {N : ℕ} (hN : 1 ≤ N) : 0 < transcostHscale row N := by
  unfold transcostHscale
  split_ifs with hd
  · exact Real.rpow_pos_of_pos (signH_pos'' row hN) _
  · norm_num

/-- The `ll H` conclusion of `eq:transcost` (TeX 1698--1700 and 949):
`transcostLHS ≪ H`, where `H = 1` in the subcritical row and
`H = h^{-1/2}` in the Coulomb row. -/
theorem eq_transcost_littlePower
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {flow : IndependentVlasovFlow α T f} {n : ℕ} {s : ℝ} {C0 : ℝ}
    (hbase : BaseProfile α T f)
    (hframe : IsVlasovFrame α T f flow.Φ)
    (hχ : SmoothCutoff χ) (hrow : IsSignScaleRow row)
    (hα : IsRieszExponent α) (hd : (row.d : ℝ) ≤ 2 - α)
    (hs : s ∈ Set.Icc (0 : ℝ) T) (hC0 : 0 ≤ C0)
    (hIn : S11Input α T f χ row flow n s C0) :
    IsLittlePower (fun N => transcostLHS α T f χ row flow n s N)
      (fun N => transcostHscale row N) := by
  obtain ⟨Cstar, hCstar0, hStar⟩ :=
    eq_transcost_StarBound hbase hframe hχ hrow hα hd hs hC0 hIn (1 / 10000) (by norm_num)
  let c : ℝ := 1 / 2000
  have hc : 0 < c := by dsimp [c]; norm_num
  have hA_nonneg : ∀ᶠ N : ℕ in atTop,
      0 ≤ transcostLHS α T f χ row flow n s N := by
    filter_upwards [eventually_ge_atTop 1] with N hN1
    exact transcostLHS_nonneg hχ hrow hN1
  have hB_pos : ∀ᶠ N : ℕ in atTop, 0 < transcostHscale row N := by
    filter_upwards [eventually_ge_atTop 1] with N hN1
    exact transcostHscale_pos row hrow hN1
  have hbound : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,
      transcostLHS α T f χ row flow n s N ≤
        C * (N : ℝ) ^ (-c) * transcostHscale row N := by
    refine ⟨5 * Cstar, mul_nonneg (by norm_num) hCstar0, ?_⟩
    filter_upwards [hStar, transcostBound_le_row row hrow,
      eventually_ge_atTop 1] with N hGN hTB hN1
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
    have hLHS0 : 0 ≤ transcostLHS α T f χ row flow n s N :=
      transcostLHS_nonneg hχ hrow hN1
    have hTB0 : 0 ≤ transcostBound row N := transcostBound_nonneg row hrow hN1
    have hHpos : 0 ≤ transcostHscale row N := (transcostHscale_pos row hrow hN1).le
    have hGN' : transcostLHS α T f χ row flow n s N ≤
        Cstar * (N : ℝ) ^ (1 / 10000 : ℝ) * transcostBound row N := by
      have h := hGN
      rw [Real.norm_eq_abs, abs_of_nonneg hLHS0,
        Real.norm_eq_abs, abs_of_nonneg hTB0] at h
      exact h
    have hpowmul : (N : ℝ) ^ (1 / 10000 : ℝ) * lengthScale (1 / 1250 : ℝ) N =
        lengthScale (7 / 10000 : ℝ) N := by
      unfold lengthScale
      rw [← Real.rpow_add hNpos]
      congr 1
      norm_num
    have h7le : lengthScale (7 / 10000 : ℝ) N ≤ lengthScale c N := by
      refine lengthScale_le_of_le hN1 ?_
      dsimp [c]
      norm_num
    calc transcostLHS α T f χ row flow n s N
        ≤ Cstar * (N : ℝ) ^ (1 / 10000 : ℝ) * transcostBound row N := hGN'
      _ ≤ Cstar * (N : ℝ) ^ (1 / 10000 : ℝ) *
            (5 * transcostHscale row N * lengthScale (1 / 1250 : ℝ) N) := by
          refine mul_le_mul_of_nonneg_left hTB ?_
          exact mul_nonneg hCstar0 (Real.rpow_nonneg hNpos.le _)
      _ = 5 * Cstar * ((N : ℝ) ^ (1 / 10000 : ℝ) * lengthScale (1 / 1250 : ℝ) N) *
            transcostHscale row N := by ring
      _ = 5 * Cstar * lengthScale (7 / 10000 : ℝ) N * transcostHscale row N := by
          rw [hpowmul]
      _ ≤ 5 * Cstar * lengthScale c N * transcostHscale row N := by
          have hC5 : 0 ≤ 5 * Cstar := by positivity
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left h7le hC5) hHpos
      _ = 5 * Cstar * (N : ℝ) ^ (-c) * transcostHscale row N := rfl
  obtain ⟨C, hC0, hCbound⟩ := hbound
  exact (isLittlePower_iff_eventually_le hA_nonneg hB_pos).2
    ⟨c, hc, C, hC0, hCbound⟩


end RieszChaos.ProofsB.S11
