module
public import RieszChaos.ProofsB.Cut.PathTwoRows

public import RieszChaos.ProofsB.Cut.TriPolynomialTwoRows
public import RieszChaos.ProofsB.Cut.TriGrowth

@[expose] public section

namespace RieszChaos.ProofsB

open Set MeasureTheory Filter
open scoped ENNReal

set_option maxHeartbeats 650000 in
/-- Absorb the shell count and all polynomial-symbol truncation coefficients
in the prescribed arbitrary power loss for the first two E2 rows. -/
theorem cut_path_tri_two_poly_uniform (D : CutTrial) (hm : CutMixture D.α D.T D.g D.flow.Φ D.F) {n : ℕ} (hn : 0 < n) {δ ε : ℝ} (hδ : 0 < δ)
    {C₂ : ℝ} (hC₂ : 0 ≤ C₂)
    (hamp : ∀ᶠ N : ℕ in atTop, ∀ s ∈ Icc 0 D.T, ∀ i j : Fin N, i ≠ j →
      ∀ Z ∈ cut_tri_good_marks D s N δ, ∀ t ∈ Icc 0 (signH D.row N),
        ENNReal.ofReal |cut_raw D n N s i j t Z| ≤ ENNReal.ofReal (C₂ * (N : ℝ)^ε) *
          cut_tree_radial (signRstar D.row N) D.row.d (cut_tree_position D n N s i j t Z)) :
    ∃ C ≥ 0, ∀ᶠ N : ℕ in atTop, ∀ s ∈ Icc 0 D.T,
      ∀ i j k : Fin N, i ≠ j → k ∈ predictionIndexSet i j →
      ∀ u ∈ Icc (20 * signm D.row N) (signH D.row N),
      ∀ v ∈ Icc (20 * signm D.row N) (signH D.row N),
      ∀ a : Fin 3, a < 2 →
      (∫⁻ Z in cut_tri_good_marks D s N δ,
        ENNReal.ofReal (cut_tri_integrand D n N s i j k u v a Z) ∂productLaw (D.F N) s N) ≤
        ENNReal.ofReal (C * (N : ℝ)^(3*δ+2*ε) * cut_tri_scale D.row N * cut_tri_factor D.row N a) := by
  obtain ⟨C₀,hC₀,C₃,hC₃,hrows⟩ := cut_path_tri_polynomial_two_rows D hm hn δ ε hamp
  let ν := (volume : Measure Pos).withDensity (cut_chart_weight C₀)
  letI : IsFiniteMeasure ν := cut_chart_weight_finite C₀
  let d : ℝ := D.row.d
  let p := predictionP D.row
  let K := 4 * Real.pi * (2 : ℝ)^(1+d) / (1+d)
  have hd : 0 ≤ d := row_d_nonneg_of_isSignScaleRow D.hrow
  have hK : 0 ≤ K := by dsimp [K]; positivity [Real.pi_pos]
  have hp : 0 ≤ p := (predictionP_pos D.hrow).le
  obtain ⟨B₂,B₃,B₁,hB₂,hB₃,hB₁,hB⟩ := cut_tri_growth hp hC₃ (by norm_num : (0 : ℝ) ≤ 0)
  obtain ⟨Bₗ,hBₗ,hlog⟩ := cut_tri_log_loss hδ
  let K₀ := 1600 * (Bₗ+2)*B₂ + 270*B₃
  let K₁ := C₂ * K
  have hK₀ : 0 ≤ K₀ := by dsimp [K₀]; positivity
  have hK₁ : 0 ≤ K₁ := by dsimp [K₁]; positivity
  let C := 4096 * C₀ * ν.real univ * K₀ * K₁^2
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨C,hC,?_⟩
  filter_upwards [hrows,hlog,eventually_ge_atTop (1:ℕ)] with N hrows hlog hN
  intro s hs i j k hij hk u hu v hv a ha
  let P := (N : ℝ)^δ
  let R := signRstar D.row N ^ (1+d)
  have hP : 1 ≤ P := Real.one_le_rpow (by exact_mod_cast hN) hδ.le
  have hP₀ : 0 < P := zero_lt_one.trans_le hP
  have hR : 0 ≤ R := Real.rpow_nonneg (signRstar_pos D.row hN).le _
  let V := 2 * P
  let A := C₃ * (1 + V)
  let X := (N : ℝ)^ε
  let G₀ := 1600 * ((Nat.log 2 N + 3 : ℕ) + V) *
    (2 * (4*A+1)^2 + (6 * (4 : ℝ)^p)^2) * cut_tri_scale D.row N
  let G₁ := 270 * ((4*A)^3 + (12 * (Real.sqrt (1 + V^2))^p) ^ (3 / (1+p))) *
    cut_tri_scale D.row N
  obtain ⟨_,h₂,_,h₃⟩ := hB P hP
  have hcut : 0 ≤ cut_tri_scale D.row N := by
    have hb := signB_pos D.row hN
    have hm := signm_pos D.row hN
    have hθ := predictionTheta_pos D.row hN hb
    unfold cut_tri_scale
    exact add_nonneg (add_nonneg (add_nonneg (pow_nonneg (signH_pos D.row hN).le 4) (sq_nonneg _))
      (div_nonneg (mul_nonneg (sq_nonneg _) (Real.rpow_nonneg hθ.le _)) (sq_nonneg _)))
      (Real.rpow_nonneg (div_nonneg hb.le hm.le) _)
  have hG₀ : G₀ ≤ K₀ * P^3 * cut_tri_scale D.row N := by
    have ht : ((Nat.log 2 N + 3 : ℕ) : ℝ) + V ≤ (Bₗ+2)*P := by dsimp [V]; linarith
    dsimp [G₀,K₀]
    apply mul_le_mul_of_nonneg_right _ hcut
    have ha := mul_le_mul ht h₂ (by positivity) (by positivity : 0 ≤ (Bₗ + 2) * P)
    have hb := mul_nonneg (mul_nonneg (by norm_num : 0 ≤ (270 : ℝ)) hB₃) (pow_nonneg hP₀.le 3)
    nlinarith only [ha,hb]
  have hG₁ : G₁ ≤ K₀ * P^3 * cut_tri_scale D.row N := by
    dsimp [G₁,K₀]
    apply mul_le_mul_of_nonneg_right _ hcut
    have hb : 0 ≤ 1600 * (Bₗ+2)*B₂ * P^3 := by positivity
    nlinarith only [h₃,hb]
  obtain ⟨hrow₀,hrow₁⟩ := hrows s hs i j k hij hk u hu v hv
  have hmass : ν univ = ENNReal.ofReal (ν.real univ) := (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
  have hN₀ : 0 < (N : ℝ) := by exact_mod_cast (zero_lt_one.trans_le hN)
  have hX : 0 ≤ X := Real.rpow_nonneg hN₀.le _
  have he : P ^ 3 * X ^ 2 = (N : ℝ)^(3*δ+2*ε) := by
    dsimp [P,X]
    rw [← Real.rpow_natCast ((N : ℝ)^δ) 3, ← Real.rpow_natCast ((N : ℝ)^ε) 2,
      ← Real.rpow_mul hN₀.le, ← Real.rpow_mul hN₀.le, ← Real.rpow_add hN₀]
    congr 1
    ring
  have hfin (G : ℝ) (hG : G ≤ K₀ * P^3 * cut_tri_scale D.row N) :
      (4096 : ℝ≥0∞) * (ENNReal.ofReal C₀ * ENNReal.ofReal G * ν univ) *
        (ENNReal.ofReal (C₂*X) * ENNReal.ofReal (K*R))^2 ≤
      ENNReal.ofReal (C * (N : ℝ)^(3*δ+2*ε) * cut_tri_scale D.row N * R^2) := by
    rw [hmass, ← ENNReal.ofReal_mul (mul_nonneg hC₂ hX)]
    refine (mul_le_mul' (mul_le_mul' le_rfl (mul_le_mul' (mul_le_mul' le_rfl
      (ENNReal.ofReal_le_ofReal hG)) le_rfl))
      le_rfl).trans_eq ?_
    rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul hC₀,
      ← ENNReal.ofReal_mul (by positivity), show (4096 : ℝ≥0∞) = ENNReal.ofReal (4096 : ℝ) by norm_num,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), ← he]
    congr 1
    dsimp [C,K₁]
    ring
  fin_cases a
  · exact hrow₀.trans (hfin G₀ hG₀)
  · exact hrow₁.trans (hfin G₁ hG₁)
  · norm_num at ha

end RieszChaos.ProofsB
