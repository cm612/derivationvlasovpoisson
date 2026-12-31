module

public import RieszChaos.ProofsB.SignCore.SgtDefs

/-! # The exponents of the two rows of scales (C3.3) -/

@[expose] public section
namespace RieszChaos.ProofsB
open Set Filter MeasureTheory Metric Topology
open scoped ENNReal

/-- A constant times a negative power of `N` is eventually at most one. -/
theorem sgmc3f_eventually_le_one (K g : ℝ) (hg : g < 0) :
    ∀ᶠ N : ℕ in atTop, K * (N : ℝ) ^ g ≤ 1 := by
  have h1 : Tendsto (fun N : ℕ => (N : ℝ) ^ g) atTop (𝓝 0) := by
    have h := (tendsto_rpow_neg_atTop (show (0 : ℝ) < -g by linarith)).comp
      tendsto_natCast_atTop_atTop
    rw [neg_neg] at h
    exact h
  have hε : (0 : ℝ) < 1 / (|K| + 1) := by positivity
  filter_upwards [h1.eventually (gt_mem_nhds hε)] with N hN
  have hN0 : (0 : ℝ) ≤ (N : ℝ) ^ g := Real.rpow_nonneg (Nat.cast_nonneg N) g
  have h2 : K * (N : ℝ) ^ g ≤ |K| * (N : ℝ) ^ g :=
    mul_le_mul_of_nonneg_right (le_abs_self K) hN0
  have h3 : |K| * (N : ℝ) ^ g ≤ |K| * (1 / (|K| + 1)) :=
    mul_le_mul_of_nonneg_left hN.le (abs_nonneg K)
  have h4 : |K| * (1 / (|K| + 1)) ≤ 1 := by
    rw [mul_one_div, div_le_one (by positivity)]
    linarith
  linarith

/-- The exponents of the two rows: the length `linkD h²/N`, and the ratio `b'/h`. -/
theorem sgmc3f_exps (row : ScalesRow) (hrow : IsSignScaleRow row) :
    predictionA1 row + 2 * predictionKappa - 2 * (row.h : ℝ) - 1 ≤ -(21 / 20) ∧
    (row.h : ℝ) - (row.bPrime : ℝ) ≤ -(1 / 10) ∧
    (predictionA1 row + 2 * predictionKappa - 2 * (row.h : ℝ) - 1) -
      2 * ((row.h : ℝ) - (row.bPrime : ℝ)) ≤ -(1 / 20) := by
  rcases hrow with rfl | rfl <;>
    norm_num [predictionA1, predictionKappa, scalesRowSubcritical, scalesRowCoulomb]

/-- The generic arithmetic of the bounds, for fixed exponents `eL` and `eB`. -/
theorem sgmc3f_generic (K₀ κ η' eL eB : ℝ) (hK₀ : 0 ≤ K₀) (hκ0 : 0 < κ) (hκ1 : κ ≤ 1 / 100)
    (hη1 : η' ≤ 1 / 100) (hL : eL ≤ -(21 / 20)) (hB : eB ≤ -(1 / 10))
    (hLB : eL - 2 * eB ≤ -(1 / 20)) :
    ∀ᶠ N : ℕ in atTop, 1 ≤ N ∧
      0 ≤ K₀ * (N : ℝ) ^ κ * (N : ℝ) ^ η' * (N : ℝ) ^ eL ∧
      (N : ℝ) * (K₀ * (N : ℝ) ^ κ * (N : ℝ) ^ η' * (N : ℝ) ^ eL) ≤ 1 ∧
      0 ≤ (N : ℝ) ^ κ * (N : ℝ) ^ eB ∧
      (N : ℝ) ^ κ * (N : ℝ) ^ eB ≤ 1 ∧
      K₀ * (N : ℝ) ^ κ * (N : ℝ) ^ η' * (N : ℝ) ^ eL ≤ ((N : ℝ) ^ κ * (N : ℝ) ^ eB) ^ 2 := by
  have h1 := sgmc3f_eventually_le_one K₀ (1 + κ + η' + eL) (by linarith)
  have h2 := sgmc3f_eventually_le_one K₀ ((κ + η' + eL) - (2 * κ + 2 * eB)) (by linarith)
  filter_upwards [h1, h2, eventually_ge_atTop 1] with N hN1 hN2 hN
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hN1' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have e1 : (N : ℝ) * (K₀ * (N : ℝ) ^ κ * (N : ℝ) ^ η' * (N : ℝ) ^ eL) =
      K₀ * (N : ℝ) ^ (1 + κ + η' + eL) := by
    rw [Real.rpow_add hN0, Real.rpow_add hN0, Real.rpow_add hN0, Real.rpow_one]
    ring
  have e2 : K₀ * (N : ℝ) ^ κ * (N : ℝ) ^ η' * (N : ℝ) ^ eL =
      K₀ * (N : ℝ) ^ (κ + η' + eL) := by
    rw [Real.rpow_add hN0, Real.rpow_add hN0]
    ring
  have e3 : ((N : ℝ) ^ κ * (N : ℝ) ^ eB) ^ 2 = (N : ℝ) ^ (2 * κ + 2 * eB) := by
    rw [← Real.rpow_add hN0, ← Real.rpow_natCast, ← Real.rpow_mul hN0.le]
    congr 1
    push_cast
    ring
  have e4 : (N : ℝ) ^ (κ + η' + eL) =
      (N : ℝ) ^ ((κ + η' + eL) - (2 * κ + 2 * eB)) * (N : ℝ) ^ (2 * κ + 2 * eB) := by
    rw [← Real.rpow_add hN0, sub_add_cancel]
  refine ⟨hN, by positivity, ?_, by positivity, ?_, ?_⟩
  · rw [e1]
    exact hN1
  · rw [← Real.rpow_add hN0]
    exact Real.rpow_le_one_of_one_le_of_nonpos hN1' (by linarith)
  · rw [e3, e2, e4]
    have hs : (0 : ℝ) ≤ (N : ℝ) ^ (2 * κ + 2 * eB) := by positivity
    calc K₀ * ((N : ℝ) ^ ((κ + η' + eL) - (2 * κ + 2 * eB)) * (N : ℝ) ^ (2 * κ + 2 * eB))
        = (K₀ * (N : ℝ) ^ ((κ + η' + eL) - (2 * κ + 2 * eB))) * (N : ℝ) ^ (2 * κ + 2 * eB) := by
          ring
      _ ≤ 1 * (N : ℝ) ^ (2 * κ + 2 * eB) := mul_le_mul_of_nonneg_right hN2 hs
      _ = (N : ℝ) ^ (2 * κ + 2 * eB) := one_mul _

/-- The length `linkD h²/N` is the power `N^{a₁ + 2κ - 2x - 1}`. -/
theorem sgmc3f_linkD_eq (row : ScalesRow) {N : ℕ} (hN : 1 ≤ N) :
    G.linkD row N * signH row N ^ 2 / N =
      (N : ℝ) ^ (predictionA1 row + 2 * predictionKappa - 2 * (row.h : ℝ) - 1) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  unfold G.linkD signH lengthScale
  rw [show ((N : ℝ) ^ (-(row.h : ℝ))) ^ 2 = (N : ℝ) ^ (-(row.h : ℝ) * 2) by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hN0.le]; norm_num]
  rw [show predictionA1 row + 2 * predictionKappa - 2 * (row.h : ℝ) - 1 =
      (predictionA1 row + 2 * predictionKappa + (-(row.h : ℝ) * 2)) - 1 by ring,
    Real.rpow_sub_one hN0.ne', Real.rpow_add hN0 (predictionA1 row + 2 * predictionKappa)]

/-- The ratio `b'/h` is the power `N^{h - b'}`. -/
theorem sgmc3f_bp_eq (row : ScalesRow) {N : ℕ} (hN : 1 ≤ N) :
    signBPrime row N / signH row N = (N : ℝ) ^ ((row.h : ℝ) - (row.bPrime : ℝ)) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  unfold signBPrime signH lengthScale
  rw [← Real.rpow_sub hN0]
  congr 1
  ring

/-- C3.3 The exponents of the two rows of scales. -/
theorem sgmc3_arith (row : ScalesRow) (hrow : IsSignScaleRow row) : ∃ θ : ℝ, 0 < θ ∧
    ∀ κ ∈ Ioc 0 θ, ∀ η' ∈ Ioc 0 θ, ∀ K₀ : ℝ, 0 ≤ K₀ → ∀ᶠ N : ℕ in atTop,
      let c : ℝ := K₀ * (N : ℝ) ^ κ * (N : ℝ) ^ η' * (G.linkD row N * signH row N ^ 2 / N)
      let β : ℝ := (N : ℝ) ^ κ * (signBPrime row N / signH row N)
      0 ≤ c ∧ (N : ℝ) * c ≤ 1 ∧ 0 ≤ β ∧ β ≤ 1 ∧ c ≤ β ^ 2 := by
  refine ⟨1 / 100, by norm_num, ?_⟩
  rintro κ ⟨hκ0, hκ1⟩ η' ⟨-, hη1⟩ K₀ hK₀
  obtain ⟨hL, hB, hLB⟩ := sgmc3f_exps row hrow
  filter_upwards [sgmc3f_generic K₀ κ η' _ _ hK₀ hκ0 hκ1 hη1 hL hB hLB] with N hgen
  obtain ⟨hN1, h0, h1, h2, h3, h4⟩ := hgen
  simp only [sgmc3f_linkD_eq row hN1, sgmc3f_bp_eq row hN1]
  exact ⟨h0, h1, h2, h3, h4⟩

end RieszChaos.ProofsB
