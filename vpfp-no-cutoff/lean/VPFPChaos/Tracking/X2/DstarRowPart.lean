module

public import VPFPChaos.Tracking.X2.DstarAssembly
public import VPFPChaos.Tracking.X2.DRowMoment

/-!
# X2: maximal-row summand satisfies the `D_*` part contract

This file instantiates `trkX2PartBound` for summand 2 (the maximal row
`N^{-1} ∑_{j : a_{ij} > R} a_{ij}^{-2}`) at **every** `c > 0` and every `L0`,
with no extra condition on `N R^2`.

The proof uses `trkX2_maxRow_tail_le` with rate `N * R^2 = c^2 N^{1/3}`.
Since `N ≥ 2` gives `N^{1/3} ≥ 1`, the rate is at least `c^2`; applying the
tail-to-moment lemma `trkX2_exp_tail_moment_le` with `M = N` and `λ = c^2`
yields the uniform `L^r` bound `C * L^r`, because `log N ≤ L`.
-/

@[expose] public section

namespace VPFPChaos.Tracking.X2

open CoulombCutoff MeasureTheory ProbabilityTheory Set Classical
open VPFPChaos.Tracking.Interface
open scoped NNReal ENNReal

/-- `N * (trkX2_R c N)^2 = c^2 * N^{1/3}` for `N > 0`. -/
lemma trkX2_N_mul_R_sq {c : ℝ} {N : ℕ} (hN : 0 < N) :
    (N : ℝ) * (trkX2_R c N) ^ 2
      = c ^ 2 * (N : ℝ) ^ (1 / 3 : ℝ) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  unfold trkX2_R trkX2_ell
  have hcube : ((N : ℝ) ^ (-(1 / 3 : ℝ))) ^ 2 = (N : ℝ) ^ (-(2 / 3 : ℝ)) := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hNpos.le]
    norm_num
  rw [mul_pow, hcube]
  have hcomb : (N : ℝ) * (N : ℝ) ^ (-(2 / 3 : ℝ)) = (N : ℝ) ^ (1 / 3 : ℝ) := by
    have h1 : (N : ℝ) = (N : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
    nth_rewrite 1 [h1]
    rw [← Real.rpow_add hNpos]
    norm_num
  calc (N : ℝ) * (c ^ 2 * (N : ℝ) ^ (-(2 / 3 : ℝ)))
      = c ^ 2 * ((N : ℝ) * (N : ℝ) ^ (-(2 / 3 : ℝ))) := by ring
    _ = c ^ 2 * (N : ℝ) ^ (1 / 3 : ℝ) := by rw [hcomb]

/-- For `N ≥ 2`, `N^{1/3} ≥ 1`. -/
lemma trkX2_one_le_N_rpow_third {N : ℕ} (hN : 2 ≤ N) :
    (1 : ℝ) ≤ (N : ℝ) ^ (1 / 3 : ℝ) := by
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
  have h := Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 1) hN1
    (by norm_num : (0 : ℝ) ≤ 1 / 3)
  simpa using h

/-- **Maximal-row summand satisfies the part contract at every positive `c`.** -/
theorem trkX2PartBound_two (T C0 m κ c L0 : ℝ) (hc : 0 < c) :
    trkX2PartBound T C0 m κ c L0 (2 : Fin 6) := by
  intro hT hm hκ r hr
  have hr0 : 0 ≤ r := by linarith
  have hrpos : 0 < r := by linarith
  let K : ℝ := trkX2_rowMeanConst C0 m κ
  let lam0 : ℝ := c ^ 2
  let B : ℝ := Real.exp 1 * (|K| + 1) + 1 / lam0
  let B2 : ℝ := 2 * B
  let gam : ℝ := Real.Gamma r
  let C : ℝ := B2 ^ (r + 1) * (1 + (2 : ℝ) ^ (r - 1) * r * (gam + 1))
  have hlam0pos : 0 < lam0 := by
    have hc2 : 0 < c ^ 2 := pow_pos hc 2
    simpa [lam0] using hc2
  have hB1 : 1 ≤ B := by
    have h1 : 1 ≤ Real.exp 1 * (|K| + 1) := by
      have hexp : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp (by norm_num)
      have habs : 1 ≤ |K| + 1 := by linarith [abs_nonneg K]
      calc (1 : ℝ) ≤ Real.exp 1 := hexp
        _ ≤ Real.exp 1 * (|K| + 1) := by
            have h := le_mul_of_one_le_right (Real.exp_pos 1).le habs
            simpa using h
    have hinv : 0 ≤ 1 / lam0 := by positivity
    simp only [B]
    linarith
  have hB2_1 : 1 ≤ B2 := by
    have : 0 < B := by linarith
    simp only [B2]
    linarith
  have hB2pos : 0 < B2 := by linarith
  have hgamnn : 0 ≤ gam := Real.Gamma_nonneg_of_nonneg hr0
  have h2pos : 0 < (2 : ℝ) ^ (r - 1) := Real.rpow_pos_of_pos (by norm_num) _
  have hCpos : 0 < C := by
    have hBpow : 0 < B2 ^ (r + 1) := Real.rpow_pos_of_pos hB2pos _
    have : 0 < 1 + (2 : ℝ) ^ (r - 1) * r * (gam + 1) := by positivity
    exact mul_pos hBpow this
  refine ⟨C, hCpos, ?_⟩
  intro N ν hN hRange fIn W E γ hData Z hSol
  have hWprob : IsProbabilityMeasure W := hData.wiener.isProbabilityMeasure
  have hμprob : IsProbabilityMeasure (initialMeasure fIn) :=
    trkX2_initialMeasure_isProb fIn hData.mass
  have hsample : IsProbabilityMeasure (sampleLaw N fIn W) := by
    unfold sampleLaw
    infer_instance
  have hC0 : 0 < C0 := trkX2_C0_pos hData.nonneg hData.mass hData.bound
  have hK0 : 0 ≤ K := trkX2_rowMeanConst_nonneg (C0 := C0) (m := m) (κ := κ) hC0.le
  have hexp1 : (0 : ℝ) ≤ Real.exp 1 - 1 := by
    have := Real.one_le_exp (show (1 : ℝ) ≥ 0 by norm_num)
    linarith
  let s0 : ℝ := (Real.exp 1 - 1) * K
  have hs0 : 0 ≤ s0 := mul_nonneg hexp1 hK0
  have hNnat : 0 < N := by omega
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hNnat
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
  let R : ℝ := trkX2_R c N
  have hRpos : 0 < R := by
    unfold R trkX2_R trkX2_ell
    have hell : 0 < (N : ℝ) ^ (-(1 / 3 : ℝ)) := Real.rpow_pos_of_pos hNpos _
    exact mul_pos hc hell
  have hRnonneg : 0 ≤ R := hRpos.le
  -- rate lower bound
  have hlamN_ge : lam0 ≤ (N : ℝ) * R ^ 2 := by
    have hNR := trkX2_N_mul_R_sq (c := c) (N := N) hNnat
    have hthird := trkX2_one_le_N_rpow_third hN
    have hc2 : 0 ≤ c ^ 2 := (pow_pos hc 2).le
    calc lam0 = c ^ 2 * 1 := by simp [lam0]
      _ ≤ c ^ 2 * (N : ℝ) ^ (1 / 3 : ℝ) := by
          gcongr
      _ = (N : ℝ) * R ^ 2 := hNR.symm
  -- tail bound with rate at least c^2
  have htail : ∀ u : ℝ, s0 ≤ u →
      (sampleLaw N fIn W)
          {ω : Config N × Noise N | u ≤ trkX2_maxRowReal R N (trkX2_initX ω)}
        ≤ ENNReal.ofReal ((N : ℝ) * Real.exp (-(lam0 * (u - s0)))) := by
    intro u hu
    have hu0 : 0 ≤ u := le_trans hs0 hu
    have hraw := trkX2_maxRow_tail_le (fIn := fIn) (C0 := C0) (m := m) (κ := κ)
      (W := W) hData.wiener hData.mass hData.measurable hData.nonneg hC0 hm hκ
      hData.bound hN hRpos hu0
    refine hraw.trans ?_
    apply ENNReal.ofReal_le_ofReal
    have hexpEq : (N : ℝ) * (((Real.exp 1 - 1) * R ^ 2) * K - R ^ 2 * u)
        = -((N : ℝ) * R ^ 2 * (u - s0)) := by
      simp only [s0]
      ring
    rw [hexpEq]
    have hle : (N : ℝ) * R ^ 2 * (u - s0) ≥ lam0 * (u - s0) := by
      have := mul_le_mul_of_nonneg_right hlamN_ge (sub_nonneg.mpr hu)
      simpa [mul_assoc] using this
    have hexp : Real.exp (-((N : ℝ) * R ^ 2 * (u - s0)))
        ≤ Real.exp (-(lam0 * (u - s0))) := Real.exp_le_exp.mpr (by linarith)
    have hNle : (0 : ℝ) ≤ (N : ℝ) := hNpos.le
    exact mul_le_mul_of_nonneg_left hexp hNle
  -- tail-to-moment
  have hXmeas : AEMeasurable
      (fun ω : Config N × Noise N => trkX2_maxRowReal R N (trkX2_initX ω))
      (sampleLaw N fIn W) :=
    ((trkX2_measurable_maxRowReal R N).comp trkX2_measurable_initX).aemeasurable
  have hXnn : ∀ ω : Config N × Noise N,
      0 ≤ trkX2_maxRowReal R N (trkX2_initX ω) := fun ω =>
    trkX2_maxRowReal_nonneg (by omega) R _
  have hres := trkX2_exp_tail_moment_le (P := sampleLaw N fIn W)
    hXmeas hXnn hr hs0 hlam0pos hN1 htail
  -- bound the explicit right-hand side
  let U : ℝ := s0 + Real.log (N : ℝ) / lam0
  have hU0 : 0 ≤ U := by
    have hlog : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg hN1
    have : 0 ≤ Real.log (N : ℝ) / lam0 := div_nonneg hlog hlam0pos.le
    simp only [U]; linarith
  have hL1 : 1 ≤ trkX2_L N := trkX2_L_ge_one N
  have hLpos : 0 < trkX2_L N := by linarith
  have hlogN : Real.log (N : ℝ) ≤ trkX2_L N := trkX2_log_le_L (by omega)
  have hs0B : s0 ≤ B := by
    have h1 : s0 ≤ Real.exp 1 * |K| := by
      have hKabs : K ≤ |K| := le_abs_self K
      have hKnn : K ≤ |K| := hKabs
      have hcoef : 0 ≤ Real.exp 1 - 1 := hexp1
      have : s0 ≤ (Real.exp 1 - 1) * |K| := by
        simp only [s0]
        exact mul_le_mul_of_nonneg_left hKabs hcoef
      have hleexp : Real.exp 1 - 1 ≤ Real.exp 1 := by linarith [Real.exp_pos 1]
      have : (Real.exp 1 - 1) * |K| ≤ Real.exp 1 * |K| :=
        mul_le_mul_of_nonneg_right hleexp (abs_nonneg K)
      linarith
    have h2 : Real.exp 1 * |K| ≤ Real.exp 1 * (|K| + 1) := by
      have := Real.exp_pos 1
      nlinarith [abs_nonneg K]
    have h3 : Real.exp 1 * (|K| + 1) ≤ B := by
      simp only [B]
      have : 0 ≤ 1 / lam0 := by positivity
      linarith
    linarith
  have hinvB : 1 / lam0 ≤ B := by
    simp only [B]
    have hnn : 0 ≤ Real.exp 1 * (|K| + 1) := by
      have := Real.exp_pos 1
      positivity
    linarith
  have hUB2 : U ≤ B2 * trkX2_L N := by
    have hlogterm : Real.log (N : ℝ) / lam0 ≤ B * trkX2_L N := by
      have h1 : Real.log (N : ℝ) / lam0 ≤ trkX2_L N / lam0 :=
        div_le_div_of_nonneg_right hlogN hlam0pos.le
      have h2 : trkX2_L N / lam0 = (1 / lam0) * trkX2_L N := by ring
      have h3 : (1 / lam0) * trkX2_L N ≤ B * trkX2_L N :=
        mul_le_mul_of_nonneg_right hinvB hLpos.le
      linarith
    have hs0term : s0 ≤ B * trkX2_L N := by
      have hBL : B ≤ B * trkX2_L N := by
        have h := mul_le_mul_of_nonneg_left hL1 (le_trans zero_le_one hB1)
        simpa using h
      linarith
    calc U = s0 + Real.log (N : ℝ) / lam0 := rfl
      _ ≤ B * trkX2_L N + B * trkX2_L N := add_le_add hs0term hlogterm
      _ = B2 * trkX2_L N := by simp only [B2]; ring
  -- explicit RHS ≤ C * L^r
  have hformula : U ^ r + (2 : ℝ) ^ (r - 1) *
      (r * ((1 / lam0) ^ r * Real.Gamma r) + r * U ^ (r - 1) * (1 / lam0))
      ≤ C * (trkX2_L N) ^ r := by
    have hB2nonneg : 0 ≤ B2 := hB2pos.le
    have hB2Lpos : 0 ≤ B2 * trkX2_L N := mul_nonneg hB2nonneg hLpos.le
    have hLr1 : 1 ≤ (trkX2_L N) ^ r := by
      have := Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 1) hL1 hr0
      simpa using this
    have hLrn : 0 ≤ (trkX2_L N) ^ r := Real.rpow_nonneg hLpos.le r
    have hUr : U ^ r ≤ B2 ^ r * (trkX2_L N) ^ r := by
      have h := Real.rpow_le_rpow hU0 hUB2 hr0
      have hpow : (B2 * trkX2_L N) ^ r = B2 ^ r * (trkX2_L N) ^ r :=
        Real.mul_rpow hB2nonneg hLpos.le
      rwa [hpow] at h
    have hinvPow : (1 / lam0) ^ r ≤ B2 ^ r * (trkX2_L N) ^ r := by
      have hinv0 : 0 ≤ 1 / lam0 := by positivity
      have h1 : (1 / lam0) ^ r ≤ B ^ r := Real.rpow_le_rpow hinv0 hinvB hr0
      have h2 : B ^ r ≤ B2 ^ r :=
        Real.rpow_le_rpow (by linarith [hB1]) (by simp only [B2]; linarith) hr0
      have hB2r : 0 ≤ B2 ^ r := Real.rpow_nonneg hB2nonneg r
      have h3 : B2 ^ r ≤ B2 ^ r * (trkX2_L N) ^ r := by nlinarith [hLr1]
      linarith
    have hUr1le : U ^ (r - 1) ≤ B2 ^ r * (trkX2_L N) ^ r := by
      have hr1 : 0 ≤ r - 1 := by linarith
      have h := Real.rpow_le_rpow hU0 hUB2 hr1
      have hpow : (B2 * trkX2_L N) ^ (r - 1) = B2 ^ (r - 1) * (trkX2_L N) ^ (r - 1) :=
        Real.mul_rpow hB2nonneg hLpos.le
      have hBle : B2 ^ (r - 1) ≤ B2 ^ r :=
        Real.rpow_le_rpow_of_exponent_le hB2_1 (by linarith)
      have hLle : (trkX2_L N) ^ (r - 1) ≤ (trkX2_L N) ^ r :=
        Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
      calc U ^ (r - 1) ≤ B2 ^ (r - 1) * (trkX2_L N) ^ (r - 1) := by
            rwa [hpow] at h
        _ ≤ B2 ^ r * (trkX2_L N) ^ r := by
            exact mul_le_mul hBle hLle (Real.rpow_nonneg hLpos.le _)
              (Real.rpow_nonneg hB2nonneg r)
    have hinvPowG : (1 / lam0) ^ r * Real.Gamma r
        ≤ B2 ^ r * (trkX2_L N) ^ r * Real.Gamma r :=
      mul_le_mul_of_nonneg_right hinvPow hgamnn
    have hterm1 : r * ((1 / lam0) ^ r * Real.Gamma r)
        ≤ r * (B2 ^ r * (trkX2_L N) ^ r * Real.Gamma r) :=
      mul_le_mul_of_nonneg_left hinvPowG hr0
    have hUinv : U ^ (r - 1) * (1 / lam0) ≤ B2 ^ (r + 1) * (trkX2_L N) ^ r := by
      have hinv0 : 0 ≤ 1 / lam0 := by positivity
      have hinvB2 : 1 / lam0 ≤ B2 := by
        simp only [B2]; linarith [hB1, hinvB]
      have h := mul_le_mul hUr1le hinvB2 hinv0 (by positivity)
      calc U ^ (r - 1) * (1 / lam0)
          ≤ (B2 ^ r * (trkX2_L N) ^ r) * B2 := h
        _ = B2 ^ r * B2 * (trkX2_L N) ^ r := by ring
        _ = B2 ^ (r + 1) * (trkX2_L N) ^ r := by
            congr 1
            rw [Real.rpow_add hB2pos, Real.rpow_one]
    have hterm2 : r * U ^ (r - 1) * (1 / lam0)
        ≤ r * (B2 ^ (r + 1) * (trkX2_L N) ^ r) := by
      have hmul := mul_le_mul_of_nonneg_left hUinv hr0
      simpa [mul_assoc] using hmul
    have hinner := add_le_add hterm1 hterm2
    have hInnerMul := mul_le_mul_of_nonneg_left hinner h2pos.le
    have hBpow_le : B2 ^ r ≤ B2 ^ (r + 1) :=
      Real.rpow_le_rpow_of_exponent_le hB2_1 (by linarith)
    have hBrL : B2 ^ r * (trkX2_L N) ^ r ≤ B2 ^ (r + 1) * (trkX2_L N) ^ r :=
      mul_le_mul_of_nonneg_right hBpow_le hLrn
    have hbracket : B2 ^ (r + 1)
        + (2 : ℝ) ^ (r - 1) * r * (B2 ^ r * Real.Gamma r)
        + (2 : ℝ) ^ (r - 1) * r * B2 ^ (r + 1) ≤ C := by
      have hGle : B2 ^ r * Real.Gamma r ≤ B2 ^ (r + 1) * Real.Gamma r :=
        mul_le_mul_of_nonneg_right hBpow_le hgamnn
      have h2G : (2 : ℝ) ^ (r - 1) * r * (B2 ^ r * Real.Gamma r)
          ≤ (2 : ℝ) ^ (r - 1) * r * (B2 ^ (r + 1) * Real.Gamma r) :=
        mul_le_mul_of_nonneg_left hGle (by positivity)
      have hCeq : C = B2 ^ (r + 1)
          * (1 + (2 : ℝ) ^ (r - 1) * r * (Real.Gamma r + 1)) := rfl
      have hfac : B2 ^ (r + 1) * (1 + (2 : ℝ) ^ (r - 1) * r * (Real.Gamma r + 1))
          = B2 ^ (r + 1)
            + (2 : ℝ) ^ (r - 1) * r * (B2 ^ (r + 1) * Real.Gamma r)
            + (2 : ℝ) ^ (r - 1) * r * B2 ^ (r + 1) := by ring
      rw [hCeq, hfac]
      linarith
    have hfinal : U ^ r + (2 : ℝ) ^ (r - 1) *
        (r * ((1 / lam0) ^ r * Real.Gamma r) + r * U ^ (r - 1) * (1 / lam0))
        ≤ B2 ^ (r + 1) * (trkX2_L N) ^ r
          + (2 : ℝ) ^ (r - 1) * (r * (B2 ^ r * (trkX2_L N) ^ r * Real.Gamma r))
          + (2 : ℝ) ^ (r - 1) * (r * (B2 ^ (r + 1) * (trkX2_L N) ^ r)) := by
      have h1 : U ^ r ≤ B2 ^ (r + 1) * (trkX2_L N) ^ r := hUr.trans hBrL
      calc U ^ r + (2 : ℝ) ^ (r - 1) *
            (r * ((1 / lam0) ^ r * Real.Gamma r) + r * U ^ (r - 1) * (1 / lam0))
          ≤ B2 ^ (r + 1) * (trkX2_L N) ^ r
              + (2 : ℝ) ^ (r - 1) * (r * (B2 ^ r * (trkX2_L N) ^ r * Real.Gamma r)
                + r * (B2 ^ (r + 1) * (trkX2_L N) ^ r)) := add_le_add h1 hInnerMul
        _ = B2 ^ (r + 1) * (trkX2_L N) ^ r
              + (2 : ℝ) ^ (r - 1) * (r * (B2 ^ r * (trkX2_L N) ^ r * Real.Gamma r))
              + (2 : ℝ) ^ (r - 1) * (r * (B2 ^ (r + 1) * (trkX2_L N) ^ r)) := by ring
    have hfactorL : B2 ^ (r + 1) * (trkX2_L N) ^ r
        + (2 : ℝ) ^ (r - 1) * (r * (B2 ^ r * (trkX2_L N) ^ r * Real.Gamma r))
        + (2 : ℝ) ^ (r - 1) * (r * (B2 ^ (r + 1) * (trkX2_L N) ^ r))
        = (trkX2_L N) ^ r * (B2 ^ (r + 1)
            + (2 : ℝ) ^ (r - 1) * r * (B2 ^ r * Real.Gamma r)
            + (2 : ℝ) ^ (r - 1) * r * B2 ^ (r + 1)) := by ring
    calc U ^ r + (2 : ℝ) ^ (r - 1) *
          (r * ((1 / lam0) ^ r * Real.Gamma r) + r * U ^ (r - 1) * (1 / lam0))
        ≤ B2 ^ (r + 1) * (trkX2_L N) ^ r
          + (2 : ℝ) ^ (r - 1) * (r * (B2 ^ r * (trkX2_L N) ^ r * Real.Gamma r))
          + (2 : ℝ) ^ (r - 1) * (r * (B2 ^ (r + 1) * (trkX2_L N) ^ r)) := hfinal
      _ = (trkX2_L N) ^ r * (B2 ^ (r + 1)
            + (2 : ℝ) ^ (r - 1) * r * (B2 ^ r * Real.Gamma r)
            + (2 : ℝ) ^ (r - 1) * r * B2 ^ (r + 1)) := hfactorL
      _ ≤ (trkX2_L N) ^ r * C := mul_le_mul_of_nonneg_left hbracket hLrn
      _ = C * (trkX2_L N) ^ r := by ring
  have hC1 : 1 ≤ C := by
    have hBpow1 : 1 ≤ B2 ^ (r + 1) := by
      have h := Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 1) hB2_1
        (by linarith : 0 ≤ r + 1)
      simpa using h
    have hbr1 : 1 ≤ 1 + (2 : ℝ) ^ (r - 1) * r * (Real.Gamma r + 1) := by
      have : 0 ≤ (2 : ℝ) ^ (r - 1) * r * (Real.Gamma r + 1) := by positivity
      linarith
    calc (1 : ℝ) = 1 * 1 := by norm_num
      _ ≤ B2 ^ (r + 1) * (1 + (2 : ℝ) ^ (r - 1) * r * (Real.Gamma r + 1)) :=
          mul_le_mul hBpow1 hbr1 zero_le_one (by linarith [hB2pos])
      _ = C := rfl
  have hCLbound : C * (trkX2_L N) ^ r ≤ (C * trkX2_L N) ^ r := by
    have hCr : C ≤ C ^ r := by
      have h := Real.rpow_le_rpow_of_exponent_le hC1 hr
      simpa using h
    have h1 : C * (trkX2_L N) ^ r ≤ C ^ r * (trkX2_L N) ^ r :=
      mul_le_mul_of_nonneg_right hCr (Real.rpow_nonneg hLpos.le r)
    have h2 : C ^ r * (trkX2_L N) ^ r = (C * trkX2_L N) ^ r :=
      (Real.mul_rpow hCpos.le hLpos.le).symm
    linarith
  have hboundReal : ∫⁻ ω, ENNReal.ofReal ((trkX2_maxRowReal R N (trkX2_initX ω)) ^ r)
      ∂(sampleLaw N fIn W) ≤ ENNReal.ofReal ((C * trkX2_L N) ^ r) := by
    have hres' : ∫⁻ ω, ENNReal.ofReal ((trkX2_maxRowReal R N (trkX2_initX ω)) ^ r)
        ∂(sampleLaw N fIn W) ≤ ENNReal.ofReal (U ^ r + (2 : ℝ) ^ (r - 1) *
          (r * ((1 / lam0) ^ r * Real.Gamma r) + r * U ^ (r - 1) * (1 / lam0))) := hres
    exact (hres'.trans (ENNReal.ofReal_le_ofReal hformula)).trans
      (ENNReal.ofReal_le_ofReal hCLbound)
  -- rewrite to the `trkX2_maxRow` summand
  let g : Config N × Noise N → ℝ≥0∞ :=
    fun ω => trkX2_maxRow R N (trkX2_initX ω)
  have hgmeas : Measurable g :=
    (trkX2_measurable_maxRow R N).comp trkX2_measurable_initX
  have hgmaj : ∀ᵐ ω ∂(sampleLaw N fIn W),
      trkX2_Dpart c T ν N γ Z (2 : Fin 6) ω ≤ g ω := by
    apply Filter.Eventually.of_forall
    intro ω
    simp [trkX2_Dpart, trkX2_Dterm2, g, R]
  have hgp : ∀ ω : Config N × Noise N,
      (g ω) ^ r = ENNReal.ofReal ((trkX2_maxRowReal R N (trkX2_initX ω)) ^ r) := by
    intro ω
    have hRle : 0 ≤ R := hRpos.le
    have hnonneg : 0 ≤ trkX2_maxRowReal R N (trkX2_initX ω) :=
      trkX2_maxRowReal_nonneg (by omega) R _
    have heq : g ω = ENNReal.ofReal (trkX2_maxRowReal R N (trkX2_initX ω)) :=
      trkX2_maxRow_eq_ofReal hNnat R hRle _
    rw [heq, ENNReal.ofReal_rpow_of_nonneg hnonneg hr0]
  have hgint : ∫⁻ ω, (g ω) ^ r ∂(sampleLaw N fIn W)
      ≤ ENNReal.ofReal ((C * trkX2_L N) ^ r) := by
    calc ∫⁻ ω, (g ω) ^ r ∂(sampleLaw N fIn W)
        = ∫⁻ ω, ENNReal.ofReal ((trkX2_maxRowReal R N (trkX2_initX ω)) ^ r)
            ∂(sampleLaw N fIn W) := lintegral_congr hgp
      _ ≤ ENNReal.ofReal ((C * trkX2_L N) ^ r) := hboundReal
  exact ⟨g, hgmeas, hgmaj, hgint⟩

/-- **Reduced `D_*` assembly.** Only the four open summands (1: maximal
component size, 3: reference speed, 4 and 5: the two martingales) remain as
inputs; summands 0 and 2 are discharged at every `c > 0` by
`trkX2PartBound_zero` and `trkX2PartBound_two`. -/
theorem trkX2DstarAt_of_openParts {T C0 m κ c L0 : ℝ} (hc : 0 < c)
    (h1 : trkX2PartBound T C0 m κ c L0 (1 : Fin 6))
    (h3 : trkX2PartBound T C0 m κ c L0 (3 : Fin 6))
    (h4 : trkX2PartBound T C0 m κ c L0 (4 : Fin 6))
    (h5 : trkX2PartBound T C0 m κ c L0 (5 : Fin 6)) :
    trkX2DstarAt T C0 m κ c L0 := by
  apply trkX2DstarAt_of_partBounds
  intro i
  fin_cases i
  · exact trkX2PartBound_zero T C0 m κ c L0 hc
  · exact h1
  · exact trkX2PartBound_two T C0 m κ c L0 hc
  · exact h3
  · exact h4
  · exact h5

/-- **Shared-scale packaging from the four open summands.** -/
theorem trkX2Shared_of_openParts
    (hopen : ∀ T C0 m κ : ℝ, 0 < T → 3 < m → 0 < κ →
      ∃ c : ℝ, 0 < c ∧ ∃ L0 : ℝ, 0 < L0 ∧
        trkX2PartBound T C0 m κ c L0 (1 : Fin 6) ∧
        trkX2PartBound T C0 m κ c L0 (3 : Fin 6) ∧
        trkX2PartBound T C0 m κ c L0 (4 : Fin 6) ∧
        trkX2PartBound T C0 m κ c L0 (5 : Fin 6)) :
    trkX2Shared := by
  apply trkX2Shared_of_DstarAt
  intro T C0 m κ hT hm hκ
  obtain ⟨c, hc, L0, hL0, h1, h3, h4, h5⟩ := hopen T C0 m κ hT hm hκ
  exact ⟨c, hc, L0, hL0, trkX2DstarAt_of_openParts hc h1 h3 h4 h5⟩

/-- **Block X2 in `trkX2All` form from the four open summands.** -/
theorem trkX2All_of_openParts
    (hopen : ∀ T C0 m κ : ℝ, 0 < T → 3 < m → 0 < κ →
      ∃ c : ℝ, 0 < c ∧ ∃ L0 : ℝ, 0 < L0 ∧
        trkX2PartBound T C0 m κ c L0 (1 : Fin 6) ∧
        trkX2PartBound T C0 m κ c L0 (3 : Fin 6) ∧
        trkX2PartBound T C0 m κ c L0 (4 : Fin 6) ∧
        trkX2PartBound T C0 m κ c L0 (5 : Fin 6)) :
    trkX2All :=
  trkX2Shared_of_openParts hopen

end VPFPChaos.Tracking.X2
