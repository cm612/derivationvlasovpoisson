module

public import VPFPChaos.Tracking.X2.DCompTailExp
public import VPFPChaos.Tracking.X2.DstarAlgebra

/-!
# X2: `L^r` and `lpNorm` bounds for the maximal component size

This file packages the raw moment bound `trkX2_maxCompSizeR_moment_le` into the
`L^r` estimates with `L = log(e + N)` growth required by the `D_*` assembly of
`trkX2Dstar`: a moment bound for the real and `ℝ≥0∞` maximal component size, the
exact `lpNorm` bound under `sampleLaw`, and a threshold choice of the shared
component scale `c`.
-/

@[expose] public section

namespace VPFPChaos.Tracking.X2

open CoulombCutoff MeasureTheory ProbabilityTheory Set Classical
open VPFPChaos.Tracking.Interface
open scoped NNReal ENNReal

/-- `A = 3 max 1 (2/λ)`, the prefactor in the exponential component tail. -/
noncomputable def trkX2_compTailA (C0 κ c : ℝ) : ℝ :=
  3 * max 1 (2 / trkX2_compTailRate C0 κ c)

/-- `K = 1 + max 0 (log A)`, the linear constant converting `log N` to `log(e + N)`. -/
noncomputable def trkX2_compTailK (C0 κ c : ℝ) : ℝ :=
  1 + max 0 (Real.log (trkX2_compTailA C0 κ c))

/-- `U = 2 + K / (λ / 2)`, an upper bound for the tail-integration shift divided by `L`. -/
noncomputable def trkX2_compTailU (C0 κ c : ℝ) : ℝ :=
  2 + trkX2_compTailK C0 κ c / (trkX2_compTailRate C0 κ c / 2)

/-- The explicit `L^r` moment constant for the maximal component size; it depends only
on `C0, κ, c, r`. -/
noncomputable def trkX2_compMomentConst (C0 κ c r : ℝ) : ℝ :=
  max 1 ((trkX2_compTailU C0 κ c) ^ r
    + (2 : ℝ) ^ (r - 1) *
      (r * ((1 / (trkX2_compTailRate C0 κ c / 2)) ^ r * Real.Gamma r)
        + r * (trkX2_compTailU C0 κ c) ^ (r - 1)
            * (1 / (trkX2_compTailRate C0 κ c / 2))))

/-- The explicit component moment constant is at least one. -/
lemma trkX2_compMomentConst_ge_one (C0 κ c r : ℝ) :
    1 ≤ trkX2_compMomentConst C0 κ c r :=
  le_max_left _ _

/-- The explicit component moment constant is positive. -/
lemma trkX2_compMomentConst_pos (C0 κ c r : ℝ) :
    0 < trkX2_compMomentConst C0 κ c r :=
  lt_of_lt_of_le zero_lt_one (trkX2_compMomentConst_ge_one C0 κ c r)

/-- **Explicit `L^r` moment bound for the real maximal component size.** The constant
`trkX2_compMomentConst C0 κ c r` depends only on `C0, κ, c, r` (not on `N` or the data). -/
theorem trkX2_maxCompSizeR_moment_le_L {fIn : Phase → ℝ} {C0 m κ c : ℝ}
    {W : Measure C(ℝ≥0, Pos)} (hW : IsWienerMeasure W)
    (hmass : ∫⁻ z : Phase, ENNReal.ofReal (fIn z) = 1)
    (hfm : Measurable fIn) (hnn : ∀ z : Phase, 0 ≤ fIn z)
    (hC0 : 0 < C0) (hm : 3 < m) (hκ : 0 < κ)
    (hbound : ∀ z : Phase,
      fIn z ≤ C0 * (1 + ‖z.1‖ ^ 2) ^ (-(m / 2)) * Real.exp (-(κ * ‖z.2‖ ^ 2)))
    {N : ℕ} (hN : 2 ≤ N) {r : ℝ} (hr : 1 ≤ r)
    (hc : 0 < c) (hρle : trkX2_compTailRatio C0 κ c ≤ 1 / 2) :
    ∫⁻ ω : Config N × Noise N,
        ENNReal.ofReal ((trkX2_maxCompSizeR (trkX2_R c N) (trkX2_initX ω)) ^ r)
        ∂(sampleLaw N fIn W)
      ≤ ENNReal.ofReal (trkX2_compMomentConst C0 κ c r * (trkX2_L N) ^ r) := by
  classical
  have hNposNat : 0 < N := by omega
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hNposNat
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
  have hNge2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hL1 : 1 ≤ trkX2_L N := trkX2_L_ge_one N
  have hLpos : 0 < trkX2_L N := by linarith
  set lam : ℝ := trkX2_compTailRate C0 κ c with hlam
  have hlampos : 0 < lam := trkX2_compTailRate_pos hC0 hκ hc hρle
  have hratepos : 0 < lam / 2 := by linarith
  set A : ℝ := 3 * max 1 (2 / lam) with hA
  have hA1 : 1 ≤ A := by
    rw [hA]
    have hmax1 : (1 : ℝ) ≤ max 1 (2 / lam) := le_max_left _ _
    nlinarith
  have hApos : 0 < A := lt_of_lt_of_le zero_lt_one hA1
  have hM1 : 1 ≤ (N : ℝ) * A := by nlinarith
  have hlogM : Real.log ((N : ℝ) * A) = Real.log (N : ℝ) + Real.log A :=
    Real.log_mul hNpos.ne' hApos.ne'
  have hlogN_le : Real.log (N : ℝ) ≤ trkX2_L N := trkX2_log_le_L (by omega)
  set K : ℝ := 1 + max 0 (Real.log A) with hK
  have hK1 : 1 ≤ K := by
    rw [hK]
    have := le_max_left (0 : ℝ) (Real.log A)
    linarith
  have hKpos : 0 < K := lt_of_lt_of_le zero_lt_one hK1
  have hmax0 : 0 ≤ max 0 (Real.log A) := le_max_left _ _
  have hlogA_le : Real.log A ≤ max 0 (Real.log A) := le_max_right _ _
  have hmulL : max 0 (Real.log A) ≤ max 0 (Real.log A) * trkX2_L N := by
    have := mul_le_mul_of_nonneg_left hL1 hmax0
    simpa using this
  have hlogM_le : Real.log ((N : ℝ) * A) ≤ K * trkX2_L N := by
    rw [hlogM, hK]
    nlinarith
  set U : ℝ := 2 + K / (lam / 2) with hU
  have hKdiv_nonneg : 0 ≤ K / (lam / 2) := div_nonneg hKpos.le hratepos.le
  have hUpos : 0 < U := by
    rw [hU]
    linarith
  set u0 : ℝ := 2 + Real.log ((N : ℝ) * A) / (lam / 2) with hu0def
  have hu0 : 0 ≤ u0 := by
    rw [hu0def]
    have hlogM_nonneg : 0 ≤ Real.log ((N : ℝ) * A) :=
      Real.log_nonneg hM1
    have hdiv : 0 ≤ Real.log ((N : ℝ) * A) / (lam / 2) :=
      div_nonneg hlogM_nonneg hratepos.le
    linarith
  have hu_le : u0 ≤ U * trkX2_L N := by
    rw [hu0def, hU]
    have hdiv_le : Real.log ((N : ℝ) * A) / (lam / 2)
        ≤ (K * trkX2_L N) / (lam / 2) :=
      div_le_div_of_nonneg_right hlogM_le hratepos.le
    have hrew : (K * trkX2_L N) / (lam / 2)
        = (K / (lam / 2)) * trkX2_L N := by
      field_simp [hratepos.ne']
    have h2L : 2 ≤ 2 * trkX2_L N := by linarith
    have hcomb : 2 + (K * trkX2_L N) / (lam / 2)
        ≤ (2 + K / (lam / 2)) * trkX2_L N := by
      rw [hrew]
      nlinarith [hL1, hKdiv_nonneg]
    linarith
  set B : ℝ := U ^ r + (2 : ℝ) ^ (r - 1) *
    (r * ((1 / (lam / 2)) ^ r * Real.Gamma r)
      + r * U ^ (r - 1) * (1 / (lam / 2))) with hB
  have hu0_r : u0 ^ r ≤ U ^ r * (trkX2_L N) ^ r := by
    have h1 : u0 ^ r ≤ (U * trkX2_L N) ^ r :=
      Real.rpow_le_rpow hu0 hu_le (by linarith : 0 ≤ r)
    rw [Real.mul_rpow hUpos.le hLpos.le] at h1
    exact h1
  have hLr1 : 1 ≤ (trkX2_L N) ^ r := by
    have h := Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 1) hL1
      (by linarith : 0 ≤ r)
    simpa using h
  have hGam : 0 ≤ Real.Gamma r := Real.Gamma_nonneg_of_nonneg (by linarith)
  have hconst1 : 0 ≤ r * ((1 / (lam / 2)) ^ r * Real.Gamma r) := by
    have hinv : 0 ≤ (1 / (lam / 2)) ^ r := Real.rpow_nonneg (by positivity) _
    positivity
  have hterm1 : r * ((1 / (lam / 2)) ^ r * Real.Gamma r)
      ≤ r * ((1 / (lam / 2)) ^ r * Real.Gamma r) * (trkX2_L N) ^ r := by
    have h := mul_le_mul_of_nonneg_left hLr1 hconst1
    simpa using h
  have hu0_rm1 : u0 ^ (r - 1) ≤ U ^ (r - 1) * (trkX2_L N) ^ r := by
    have h1 : u0 ^ (r - 1) ≤ (U * trkX2_L N) ^ (r - 1) :=
      Real.rpow_le_rpow hu0 hu_le (by linarith : 0 ≤ r - 1)
    rw [Real.mul_rpow hUpos.le hLpos.le] at h1
    have hLrm1 : (trkX2_L N) ^ (r - 1) ≤ (trkX2_L N) ^ r := by
      have h := Real.rpow_le_rpow_of_exponent_le hL1 (by linarith : r - 1 ≤ r)
      simpa using h
    exact h1.trans (mul_le_mul_of_nonneg_left hLrm1
      (Real.rpow_nonneg hUpos.le _))
  have hterm2 : r * u0 ^ (r - 1) * (1 / (lam / 2))
      ≤ (r * U ^ (r - 1) * (1 / (lam / 2))) * (trkX2_L N) ^ r := by
    have hcoef : 0 ≤ r * (1 / (lam / 2)) := by positivity
    have h := mul_le_mul_of_nonneg_left hu0_rm1 hcoef
    calc r * u0 ^ (r - 1) * (1 / (lam / 2))
        = (r * (1 / (lam / 2))) * u0 ^ (r - 1) := by ring
      _ ≤ (r * (1 / (lam / 2))) * (U ^ (r - 1) * (trkX2_L N) ^ r) := h
      _ = (r * U ^ (r - 1) * (1 / (lam / 2))) * (trkX2_L N) ^ r := by ring
  have hraw_bound :
      u0 ^ r + (2 : ℝ) ^ (r - 1) *
          (r * ((1 / (lam / 2)) ^ r * Real.Gamma r)
            + r * u0 ^ (r - 1) * (1 / (lam / 2)))
        ≤ B * (trkX2_L N) ^ r := by
    have h2nn : 0 ≤ (2 : ℝ) ^ (r - 1) := Real.rpow_nonneg (by norm_num) _
    have hinner : r * ((1 / (lam / 2)) ^ r * Real.Gamma r)
          + r * u0 ^ (r - 1) * (1 / (lam / 2))
        ≤ (r * ((1 / (lam / 2)) ^ r * Real.Gamma r)
            + r * U ^ (r - 1) * (1 / (lam / 2))) * (trkX2_L N) ^ r := by
      calc r * ((1 / (lam / 2)) ^ r * Real.Gamma r)
            + r * u0 ^ (r - 1) * (1 / (lam / 2))
          ≤ r * ((1 / (lam / 2)) ^ r * Real.Gamma r) * (trkX2_L N) ^ r
              + (r * U ^ (r - 1) * (1 / (lam / 2))) * (trkX2_L N) ^ r :=
            add_le_add hterm1 hterm2
        _ = (r * ((1 / (lam / 2)) ^ r * Real.Gamma r)
              + r * U ^ (r - 1) * (1 / (lam / 2))) * (trkX2_L N) ^ r := by ring
    have hmul := mul_le_mul_of_nonneg_left hinner h2nn
    have hsum := add_le_add hu0_r hmul
    calc u0 ^ r + (2 : ℝ) ^ (r - 1) *
          (r * ((1 / (lam / 2)) ^ r * Real.Gamma r)
            + r * u0 ^ (r - 1) * (1 / (lam / 2)))
        ≤ U ^ r * (trkX2_L N) ^ r
            + (2 : ℝ) ^ (r - 1) *
              ((r * ((1 / (lam / 2)) ^ r * Real.Gamma r)
                + r * U ^ (r - 1) * (1 / (lam / 2))) * (trkX2_L N) ^ r) := hsum
      _ = B * (trkX2_L N) ^ r := by
          rw [hB]
          ring
  have hCdef : trkX2_compMomentConst C0 κ c r = max 1 B := by
    rw [trkX2_compMomentConst]
    simp only [trkX2_compTailU, trkX2_compTailK, trkX2_compTailA]
    rw [← hlam, ← hA, ← hK, ← hU, ← hB]
  have hraw := trkX2_maxCompSizeR_moment_le (fIn := fIn) (C0 := C0) (m := m) (κ := κ)
    (c := c) (W := W) hW hmass hfm hnn hC0 hm hκ hbound hN hr hc hρle
  refine hraw.trans (ENNReal.ofReal_le_ofReal ?_)
  calc u0 ^ r + (2 : ℝ) ^ (r - 1) *
        (r * ((1 / (lam / 2)) ^ r * Real.Gamma r)
          + r * u0 ^ (r - 1) * (1 / (lam / 2)))
      ≤ B * (trkX2_L N) ^ r := hraw_bound
    _ ≤ max 1 B * (trkX2_L N) ^ r := by
        have hLr_nn : 0 ≤ (trkX2_L N) ^ r := Real.rpow_nonneg hLpos.le r
        exact mul_le_mul_of_nonneg_right (le_max_right 1 B) hLr_nn
    _ = trkX2_compMomentConst C0 κ c r * (trkX2_L N) ^ r := by rw [hCdef]

/-- **Uniform explicit `L^r` moment bound for the `ℝ≥0∞` maximal component size.**
The constant `trkX2_compMomentConst C0 κ c r` depends only on `C0, κ, c, r`, not on
`N, ν` or the data. -/
theorem trkX2_maxCompSize_moment_le_L_uniform {C0 m κ c : ℝ}
    (hC0 : 0 < C0) (hm : 3 < m) (hκ : 0 < κ) (hc : 0 < c)
    (hρle : trkX2_compTailRatio C0 κ c ≤ 1 / 2) :
    ∀ r : ℝ, 1 ≤ r →
      ∀ {fIn : Phase → ℝ} {W : Measure C(ℝ≥0, Pos)} {N : ℕ},
        IsWienerMeasure W →
        (∫⁻ z : Phase, ENNReal.ofReal (fIn z) = 1) →
        Measurable fIn → (∀ z : Phase, 0 ≤ fIn z) →
        (∀ z : Phase,
          fIn z ≤ C0 * (1 + ‖z.1‖ ^ 2) ^ (-(m / 2)) * Real.exp (-(κ * ‖z.2‖ ^ 2))) →
        2 ≤ N →
        ∫⁻ ω : Config N × Noise N,
            (trkX2_maxCompSize (trkX2_R c N) (trkX2_initX ω)) ^ r
            ∂(sampleLaw N fIn W)
          ≤ ENNReal.ofReal
              ((trkX2_compMomentConst C0 κ c r * trkX2_L N) ^ r) := by
  classical
  intro r hr fIn W N hW hmass hfm hnn hbound hN
  have hNposNat : 0 < N := by omega
  have hL1 : 1 ≤ trkX2_L N := trkX2_L_ge_one N
  have hLpos : 0 < trkX2_L N := by linarith
  set C : ℝ := trkX2_compMomentConst C0 κ c r with hC
  have hC1 : 1 ≤ C := trkX2_compMomentConst_ge_one C0 κ c r
  have hCpos : 0 < C := lt_of_lt_of_le zero_lt_one hC1
  have hraw := trkX2_maxCompSizeR_moment_le_L (fIn := fIn) (C0 := C0) (m := m)
    (κ := κ) (c := c) (W := W) hW hmass hfm hnn hC0 hm hκ hbound hN hr hc hρle
  have hEq : ∀ ω : Config N × Noise N,
      (trkX2_maxCompSize (trkX2_R c N) (trkX2_initX ω)) ^ r
        = ENNReal.ofReal ((trkX2_maxCompSizeR (trkX2_R c N) (trkX2_initX ω)) ^ r) := by
    intro ω
    rw [trkX2_maxCompSize_eq_ofReal hNposNat]
    exact ENNReal.ofReal_rpow_of_nonneg
      (trkX2_maxCompSizeR_nonneg (by omega : 1 ≤ N) (trkX2_R c N) _)
      (by linarith : 0 ≤ r)
  calc ∫⁻ ω : Config N × Noise N,
          (trkX2_maxCompSize (trkX2_R c N) (trkX2_initX ω)) ^ r
          ∂(sampleLaw N fIn W)
      = ∫⁻ ω : Config N × Noise N,
          ENNReal.ofReal ((trkX2_maxCompSizeR (trkX2_R c N) (trkX2_initX ω)) ^ r)
          ∂(sampleLaw N fIn W) := lintegral_congr hEq
    _ ≤ ENNReal.ofReal (C * (trkX2_L N) ^ r) := by
        simpa [hC] using hraw
    _ ≤ ENNReal.ofReal ((C * trkX2_L N) ^ r) := by
        apply ENNReal.ofReal_le_ofReal
        have hCpow : C ≤ C ^ r := by
          rcases eq_or_lt_of_le hC1 with h1 | hgt
          · rw [← h1]; simp
          · have := Real.rpow_le_rpow_of_exponent_le hC1 hr
            simpa using this
        have h2 : C * (trkX2_L N) ^ r ≤ C ^ r * (trkX2_L N) ^ r :=
          mul_le_mul_of_nonneg_right hCpow (Real.rpow_nonneg hLpos.le r)
        have h3 : C ^ r * (trkX2_L N) ^ r = (C * trkX2_L N) ^ r :=
          (Real.mul_rpow hCpos.le hLpos.le).symm
        linarith

/-- **`L^r` moment bound for the `ℝ≥0∞` maximal component size**, in the form used
by the `D_*` assembly. -/
theorem trkX2_maxCompSize_moment_le_L {fIn : Phase → ℝ} {C0 m κ c : ℝ}
    {W : Measure C(ℝ≥0, Pos)} (hW : IsWienerMeasure W)
    (hmass : ∫⁻ z : Phase, ENNReal.ofReal (fIn z) = 1)
    (hfm : Measurable fIn) (hnn : ∀ z : Phase, 0 ≤ fIn z)
    (hC0 : 0 < C0) (hm : 3 < m) (hκ : 0 < κ)
    (hbound : ∀ z : Phase,
      fIn z ≤ C0 * (1 + ‖z.1‖ ^ 2) ^ (-(m / 2)) * Real.exp (-(κ * ‖z.2‖ ^ 2)))
    {N : ℕ} (hN : 2 ≤ N) {r : ℝ} (hr : 1 ≤ r)
    (hc : 0 < c) (hρle : trkX2_compTailRatio C0 κ c ≤ 1 / 2) :
    ∃ C : ℝ, 0 < C ∧
      ∫⁻ ω : Config N × Noise N,
          (trkX2_maxCompSize (trkX2_R c N) (trkX2_initX ω)) ^ r
          ∂(sampleLaw N fIn W)
        ≤ ENNReal.ofReal ((C * trkX2_L N) ^ r) :=
  ⟨trkX2_compMomentConst C0 κ c r, trkX2_compMomentConst_pos C0 κ c r,
    trkX2_maxCompSize_moment_le_L_uniform hC0 hm hκ hc hρle r hr
      hW hmass hfm hnn hbound hN⟩

/-- **Uniform `lpNorm` bound for the maximal component size** under `sampleLaw`,
with `L = log(e + N)` dependence and the constant `trkX2_compMomentConst C0 κ c r`
independent of `N` and the data. -/
theorem trkX2_maxCompSize_lpNorm_uniform {C0 m κ c : ℝ}
    (hC0 : 0 < C0) (hm : 3 < m) (hκ : 0 < κ) (hc : 0 < c)
    (hρle : trkX2_compTailRatio C0 κ c ≤ 1 / 2) :
    ∀ r : ℝ, 1 ≤ r →
      ∀ {fIn : Phase → ℝ} {W : Measure C(ℝ≥0, Pos)} {N : ℕ},
        IsWienerMeasure W →
        (∫⁻ z : Phase, ENNReal.ofReal (fIn z) = 1) →
        Measurable fIn → (∀ z : Phase, 0 ≤ fIn z) →
        (∀ z : Phase,
          fIn z ≤ C0 * (1 + ‖z.1‖ ^ 2) ^ (-(m / 2)) * Real.exp (-(κ * ‖z.2‖ ^ 2))) →
        2 ≤ N →
        lpNorm (sampleLaw N fIn W) r
            (fun ω => trkX2_maxCompSize (trkX2_R c N) (trkX2_initX ω))
          ≤ ENNReal.ofReal (trkX2_compMomentConst C0 κ c r * trkX2_L N) := by
  classical
  intro r hr fIn W N hW hmass hfm hnn hbound hN
  have hNposNat : 0 < N := by omega
  have hL1 : 1 ≤ trkX2_L N := trkX2_L_ge_one N
  have hLpos : 0 < trkX2_L N := by linarith
  have hInt := trkX2_maxCompSize_moment_le_L_uniform hC0 hm hκ hc hρle r hr
    hW hmass hfm hnn hbound hN
  have hCpos : 0 < trkX2_compMomentConst C0 κ c r := trkX2_compMomentConst_pos C0 κ c r
  have hg : Measurable
      (fun ω : Config N × Noise N =>
        trkX2_maxCompSize (trkX2_R c N) (trkX2_initX ω)) := by
    have hbase : Measurable fun X : Fin N → Pos =>
        trkX2_maxCompSizeR (trkX2_R c N) X :=
      trkX2_measurable_maxCompSizeR (by omega : 1 ≤ N) c
    have hof : Measurable fun X : Fin N → Pos =>
        trkX2_maxCompSize (trkX2_R c N) X := by
      have hEq : (fun X : Fin N → Pos => trkX2_maxCompSize (trkX2_R c N) X)
          = fun X => ENNReal.ofReal (trkX2_maxCompSizeR (trkX2_R c N) X) := by
        funext X
        exact trkX2_maxCompSize_eq_ofReal hNposNat (trkX2_R c N) X
      rw [hEq]
      exact ENNReal.measurable_ofReal.comp hbase
    exact hof.comp trkX2_measurable_initX
  have hCL_nonneg : 0 ≤ trkX2_compMomentConst C0 κ c r * trkX2_L N :=
    mul_nonneg hCpos.le hLpos.le
  exact trkX2_lpNorm_le_of_majorant (sampleLaw N fIn W) hr hg
    (Filter.Eventually.of_forall fun _ => le_rfl) hCL_nonneg hInt

/-- **`lpNorm` bound for the maximal component size** under `sampleLaw`, with
`L = log(e + N)` dependence. -/
theorem trkX2_maxCompSize_lpNorm_sampleLaw_le {fIn : Phase → ℝ} {C0 m κ c : ℝ}
    {W : Measure C(ℝ≥0, Pos)} (hW : IsWienerMeasure W)
    (hmass : ∫⁻ z : Phase, ENNReal.ofReal (fIn z) = 1)
    (hfm : Measurable fIn) (hnn : ∀ z : Phase, 0 ≤ fIn z)
    (hC0 : 0 < C0) (hm : 3 < m) (hκ : 0 < κ)
    (hbound : ∀ z : Phase,
      fIn z ≤ C0 * (1 + ‖z.1‖ ^ 2) ^ (-(m / 2)) * Real.exp (-(κ * ‖z.2‖ ^ 2)))
    {N : ℕ} (hN : 2 ≤ N) {r : ℝ} (hr : 1 ≤ r)
    (hc : 0 < c) (hρle : trkX2_compTailRatio C0 κ c ≤ 1 / 2) :
    ∃ C : ℝ, 0 < C ∧
      lpNorm (sampleLaw N fIn W) r
          (fun ω => trkX2_maxCompSize (trkX2_R c N) (trkX2_initX ω))
        ≤ ENNReal.ofReal (C * trkX2_L N) :=
  ⟨trkX2_compMomentConst C0 κ c r, trkX2_compMomentConst_pos C0 κ c r,
    trkX2_maxCompSize_lpNorm_uniform hC0 hm hκ hc hρle r hr
      hW hmass hfm hnn hbound hN⟩

/-- Packaged `lpNorm` bound with the smallness threshold for the shared scale `c` built
in, in the quantifier shape needed for the component-size summand of `trkX2Dstar`:
for every `T, C0, m, κ` with `0 < T`, `3 < m`, `0 < κ` there is `0 < c <= 1` so that
for every `r >= 1` there is `C > 0` with `||maxCompSize||_{L^r} <= C L` uniformly in
`N >= 2`, `nu` and all `IsData` data. -/
theorem trkX2_maxCompSize_lpNorm_of_isData {T C0 m κ : ℝ}
    (_hT : 0 < T) (hm : 3 < m) (hκ : 0 < κ) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧
      ∀ r : ℝ, 1 ≤ r → ∃ C : ℝ, 0 < C ∧
        ∀ {N : ℕ} {ν : ℝ}, 2 ≤ N →
          ∀ {fIn : Phase → ℝ} {W : Measure C(ℝ≥0, Pos)}
            {E : ℝ → Pos → Pos} {γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase},
            IsData T C0 m κ ν fIn W E γ →
              lpNorm (sampleLaw N fIn W) r
                  (fun ω => trkX2_maxCompSize (trkX2_R c N) (trkX2_initX ω))
                ≤ ENNReal.ofReal (C * trkX2_L N) := by
  by_cases hC0 : 0 < C0
  · obtain ⟨c, hcpos, hc1, hcle⟩ := trkX2_exists_compTailRatio_le_half hC0 hκ
    refine ⟨c, hcpos, hc1, ?_⟩
    intro r hr
    refine ⟨trkX2_compMomentConst C0 κ c r, trkX2_compMomentConst_pos C0 κ c r, ?_⟩
    intro N ν hN fIn W E γ hData
    exact trkX2_maxCompSize_lpNorm_uniform hC0 hm hκ hcpos
      (hcle c hcpos le_rfl) r hr hData.wiener hData.mass hData.measurable
      hData.nonneg hData.bound hN
  · refine ⟨1, by norm_num, by norm_num, ?_⟩
    intro r hr
    refine ⟨1, by norm_num, ?_⟩
    intro N ν hN fIn W E γ hData
    exact absurd (trkX2_C0_pos hData.nonneg hData.mass hData.bound) hC0

end VPFPChaos.Tracking.X2
