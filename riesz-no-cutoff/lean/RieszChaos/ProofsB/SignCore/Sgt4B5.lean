module

public import RieszChaos.ProofsB.SignCore.Sgt4B4
public import RieszChaos.ProofsB.S3.GoodAux
public import RieszChaos.ProofsB.S4.S4Scales
public import RieszChaos.ProofsB.Sign.G1ScaleLinks

@[expose] public section
namespace RieszChaos.ProofsB
open Set Filter MeasureTheory Metric
open scoped ENNReal

/-- Facts about the two scale rows used by the link estimate. -/
theorem sgt4b_row_facts (row : ScalesRow) (hrow : IsSignScaleRow row) {N : ℕ} (hN : 1 ≤ N) :
    0 ≤ (row.d : ℝ) ∧ (row.d : ℝ) < 1 ∧
    1 / (N : ℝ) ≤ signB row N ∧ signB row N ≤ 1 ∧
    1 / (N : ℝ) ≤ signBPrime row N ∧ signBPrime row N ≤ 1 ∧
    signH row N ≤ 1 ∧ 1 ≤ G.linkD row N := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hinv : 1 / (N : ℝ) = (N : ℝ) ^ (-1 : ℝ) := by
    rw [Real.rpow_neg_one, one_div]
  have hrowH : signH row N ≤ 1 := by
    unfold signH lengthScale
    apply Real.rpow_le_one_of_one_le_of_nonpos hN1
    rcases hrow with rfl | rfl <;> norm_num [scalesRowSubcritical, scalesRowCoulomb]
  have hA : 0 ≤ predictionA1 row + 2 * predictionKappa := by
    rcases hrow with rfl | rfl <;>
      norm_num [predictionA1, predictionKappa, scalesRowSubcritical, scalesRowCoulomb]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, hrowH, ?_⟩
  · rcases hrow with rfl | rfl <;> norm_num [scalesRowSubcritical, scalesRowCoulomb]
  · rcases hrow with rfl | rfl <;> norm_num [scalesRowSubcritical, scalesRowCoulomb]
  · unfold signB lengthScale
    rw [hinv]
    apply Real.rpow_le_rpow_of_exponent_le hN1
    rcases hrow with rfl | rfl <;> norm_num [scalesRowSubcritical, scalesRowCoulomb]
  · unfold signB lengthScale
    apply Real.rpow_le_one_of_one_le_of_nonpos hN1
    rcases hrow with rfl | rfl <;> norm_num [scalesRowSubcritical, scalesRowCoulomb]
  · unfold signBPrime lengthScale
    rw [hinv]
    apply Real.rpow_le_rpow_of_exponent_le hN1
    rcases hrow with rfl | rfl <;> norm_num [scalesRowSubcritical, scalesRowCoulomb]
  · unfold signBPrime lengthScale
    apply Real.rpow_le_one_of_one_le_of_nonpos hN1
    rcases hrow with rfl | rfl <;> norm_num [scalesRowSubcritical, scalesRowCoulomb]
  · unfold G.linkD
    exact Real.one_le_rpow hN1 (by linarith)

/-- The ball integral with the two cases `d = 0` and `0 < d`. -/
theorem sgt4b_ball_all {d : ℝ} (hd0 : 0 ≤ d) {l R : ℝ} (hl : 0 < l) (hR : 0 ≤ R) :
    ∫⁻ y in closedBall (0 : Pos) R, ENNReal.ofReal (1 + (l + ‖y‖) ^ (-3 + d)) ≤
      ENNReal.ofReal ((3 * volume.real (ball (0 : Pos) 1)) *
        (R ^ 3 / 3 + (if d = 0 then Real.log ((l + R) / l) else (l + R) ^ d / d))) := by
  by_cases h : d = 0
  · subst h
    rw [if_pos rfl]
    exact sgt4b_ball_zero hl hR
  · rw [if_neg h]
    exact sgt4b_ball_pos d (lt_of_le_of_ne hd0 (Ne.symm h)) hl hR

/-- The power and logarithm terms are bounded by a fixed multiple of `N^η`. -/
theorem sgt4b_W_bound {N : ℕ} (hN : 1 ≤ N) {d : ℝ} (hd0 : 0 ≤ d) (hd1 : d < 1)
    {l δ η A : ℝ} (hη : 0 < η) (hδ : 0 < δ) (hδη : δ ≤ η / 4) (hδ1 : δ ≤ 1) (hA : 1 ≤ A)
    (hl0 : 0 < l) (hlN : 1 / (N : ℝ) ≤ l) (hl1 : l ≤ 1) :
    (if d = 0 then Real.log ((l + A * (N : ℝ) ^ δ) / l) else (l + A * (N : ℝ) ^ δ) ^ d / d) ≤
      (if d = 0 then 2 / η * (1 + A) ^ (η / 2) else (1 + A) ^ d / d) * (N : ℝ) ^ η := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  set R := A * (N : ℝ) ^ δ with hRdef
  have hNδ : 1 ≤ (N : ℝ) ^ δ := Real.one_le_rpow hN1 hδ.le
  have hNδ' : (N : ℝ) ^ δ ≤ (N : ℝ) := by
    calc (N : ℝ) ^ δ ≤ (N : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hN1 hδ1
      _ = (N : ℝ) := Real.rpow_one _
  have hR0 : 0 ≤ R := by positivity
  have hlR : l + R ≤ (1 + A) * (N : ℝ) ^ δ := by
    have e : (1 + A) * (N : ℝ) ^ δ = (N : ℝ) ^ δ + A * (N : ℝ) ^ δ := by ring
    rw [e, hRdef]
    linarith
  by_cases hd : d = 0
  · rw [if_pos hd, if_pos hd]
    subst hd
    have hx : 0 ≤ (l + R) / l := by positivity
    have hxle : (l + R) / l ≤ (1 + A) * (N : ℝ) ^ 2 := by
      rw [div_le_iff₀ hl0]
      have h1 : (1 : ℝ) / N ≤ l := hlN
      have h2 : R * (N : ℝ) ≤ A * (N : ℝ) ^ 2 := by
        rw [hRdef]
        have : (N : ℝ) ^ δ * (N : ℝ) ≤ (N : ℝ) * (N : ℝ) := by
          exact mul_le_mul_of_nonneg_right hNδ' (by linarith)
        nlinarith
      have h3 : l * (N : ℝ) ≥ 1 := by
        have : 1 ≤ l * (N : ℝ) := by
          have hNpos : (0 : ℝ) < N := by linarith
          have := mul_le_mul_of_nonneg_right h1 hNpos.le
          rwa [div_mul_cancel₀ _ hNpos.ne'] at this
        exact this
      have hN2 : (1 : ℝ) ≤ (N : ℝ) ^ 2 := by nlinarith
      have h4 : R ≤ R * (l * (N : ℝ)) := by nlinarith
      nlinarith
    have hlog := Real.log_le_rpow_div hx (by linarith : (0 : ℝ) < η / 2)
    have hpow : ((l + R) / l) ^ (η / 2) ≤ ((1 + A) * (N : ℝ) ^ 2) ^ (η / 2) :=
      Real.rpow_le_rpow hx hxle (by linarith)
    have hsq : ((N : ℝ) ^ 2) ^ (η / 2) = (N : ℝ) ^ η := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
      congr 1
      push_cast
      ring
    rw [Real.mul_rpow (by linarith) (by positivity), hsq] at hpow
    have hfin : Real.log ((l + R) / l) ≤ (1 + A) ^ (η / 2) * (N : ℝ) ^ η / (η / 2) :=
      hlog.trans (div_le_div_of_nonneg_right hpow (by linarith))
    have hNη : 0 ≤ (N : ℝ) ^ η := by positivity
    calc Real.log ((l + R) / l) ≤ (1 + A) ^ (η / 2) * (N : ℝ) ^ η / (η / 2) := hfin
      _ = 2 / η * (1 + A) ^ (η / 2) * (N : ℝ) ^ η := by field_simp
  · rw [if_neg hd, if_neg hd]
    have hdpos : 0 < d := lt_of_le_of_ne hd0 (Ne.symm hd)
    have hpow1 : (l + R) ^ d ≤ ((1 + A) * (N : ℝ) ^ δ) ^ d :=
      Real.rpow_le_rpow (by linarith) hlR hdpos.le
    have hpow2 : ((1 + A) * (N : ℝ) ^ δ) ^ d = (1 + A) ^ d * (N : ℝ) ^ (δ * d) := by
      rw [Real.mul_rpow (by linarith) (by positivity), ← Real.rpow_mul (by linarith)]
    have hδd : δ * d ≤ η := by nlinarith
    have hNdd : (N : ℝ) ^ (δ * d) ≤ (N : ℝ) ^ η :=
      Real.rpow_le_rpow_of_exponent_le hN1 hδd
    have hA0 : 0 ≤ (1 + A) ^ d := by positivity
    have hdiv : (l + R) ^ d / d ≤ (1 + A) ^ d * (N : ℝ) ^ η / d := by
      apply div_le_div_of_nonneg_right _ hdpos.le
      calc (l + R) ^ d ≤ (1 + A) ^ d * (N : ℝ) ^ (δ * d) := hpow1.trans hpow2.le
        _ ≤ (1 + A) ^ d * (N : ℝ) ^ η := mul_le_mul_of_nonneg_left hNdd hA0
    calc (l + R) ^ d / d ≤ (1 + A) ^ d * (N : ℝ) ^ η / d := hdiv
      _ = (1 + A) ^ d / d * (N : ℝ) ^ η := by ring

end RieszChaos.ProofsB
