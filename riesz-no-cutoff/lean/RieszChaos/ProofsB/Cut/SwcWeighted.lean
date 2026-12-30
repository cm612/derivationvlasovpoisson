module

public import RieszChaos.ProofsB.Cut.SwitchSecond
public import RieszChaos.ProofsB.Cut.SwitchWeightBase
public import RieszChaos.ProofsB.S11Aux

@[expose] public section
namespace RieszChaos.ProofsB

open MeasureTheory Filter Set
open scoped ENNReal

set_option maxHeartbeats 400000 in
/-- Uniform velocity derivative bound with the exact (m/b) factor. -/
theorem cut_swc_velocity_support {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    (row : ScalesRow) (hrow : IsSignScaleRow row) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 1 ≤ N → ∀ i k : Phase,
      ‖fderiv ℝ (fun v : Pos => switchC χ row N (i.1,v) k) i.2‖ ≤
        C * (signm row N / signB row N) * switchS row N i k := by
  obtain ⟨A, hA, hsharp⟩ := cut_switch_velocity_sharp hχ row hrow
  obtain ⟨c, hc, hscale⟩ := swi_scale_b_le_m_theta row hrow
  refine ⟨4 * A, by positivity, ?_⟩
  intro N hN i k
  let W := i.2 - k.2
  let Y := i.1 - k.1
  let b := signB row N
  let m := signm row N
  let θ := predictionTheta row N b
  let ρ := predictionRho row N b W
  let B := predictionRadius row N b W
  have hb : 0 < b := swi_signB_pos row hN
  have hm : 0 < m := swi_m_pos row hN
  have hθ : 0 < θ := predictionTheta_pos row hN hb
  have hθ1 : θ ≤ 1 := swi_theta_le_one row hrow hN
  have hρ : 0 < ρ := predictionRho_pos row N b W hθ
  have hB : b ≤ B :=
    swi_radius_ge row hN hb hθ1 (swi_predictionP_nonneg row hrow) W
  have hD := hsharp N hN i k
  change ‖fderiv ℝ (fun v : Pos => switchC χ row N (i.1,v) k) i.2‖ ≤
    A * switchS row N i k * (|switchMinimizer row N Y W| / B + ρ⁻¹) at hD
  by_cases hS : switchMinimum row N Y W ≤ 8
  · have hS1 : switchS row N i k = 1 := ite_eq_left hS
    rw [hS1, mul_one] at hD ⊢
    have hθρ : θ ≤ ρ := by
      dsimp [ρ, predictionRho]
      apply Real.le_sqrt_of_sq_le
      rw [le_div_iff₀ (by positivity)]
      have hθsq : θ ^ 2 ≤ 1 := by nlinarith
      nlinarith [mul_nonneg (sq_nonneg ‖W‖) (sub_nonneg.mpr hθsq)]
    have hpow : (N : ℝ) ^ (-c) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hN) (by linarith)
    have hbm : b / m ≤ θ := by
      have h := hscale N hN
      change b ≤ (N : ℝ) ^ (-c) * m * θ at h
      rw [div_le_iff₀ hm]
      calc
        b ≤ (N : ℝ) ^ (-c) * m * θ := h
        _ = (m * θ) * (N : ℝ) ^ (-c) := by ring
        _ ≤ θ * m := by simpa only [mul_comm θ m] using
          mul_le_of_le_one_right (mul_nonneg hm.le hθ.le) hpow
    have hρinv : ρ⁻¹ ≤ m / b := by
      have h := inv_anti₀ (div_pos hb hm) (hbm.trans hθρ)
      simpa only [inv_div] using h
    have hτ := swi_minimizer_le_on_support row hN Y W hS
    have hτB : |switchMinimizer row N Y W| / B ≤ (3 * m) / b :=
      div_le_div₀ (by positivity) hτ hb hB
    refine hD.trans ?_
    have hcost := mul_le_mul_of_nonneg_left (add_le_add hτB hρinv) hA
    convert hcost using 1
    ring
  · have hS0 : switchS row N i k = 0 := ite_eq_right hS
    simpa only [hS0, mul_zero, zero_mul] using hD

/-- The regular and force-weighted row means for both endpoint speed partials. -/
theorem cut_swc_velocity_rows {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hf : BaseProfile α T f) (hα1 : 1 ≤ α) (hα2 : α ≤ 2)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) (row : ScalesRow) (hrow : IsSignScaleRow row)
    {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop, ∀ s ∈ Icc (0 : ℝ) T, ∀ i : Phase,
      let D (k : Phase) :=
         ‖fderiv ℝ (fun v : Pos => switchC χ row N (i.1,v) k) i.2‖ +
         ‖fderiv ℝ (fun v : Pos => switchC χ row N i (k.1,v)) k.2‖
      (∫⁻ k, ENNReal.ofReal (D k) ∂vlasovMeasure f s) ≤
        ENNReal.ofReal (C * (1 + ‖i.2‖) * (signm row N / signB row N) * signM row N) ∧
      (∫⁻ k in {k : Phase | ‖i.2 - k.2‖ ≤ 2 * (N : ℝ) ^ min η (1 / 20)},
        ENNReal.ofReal (D k * ‖rieszKernel α (i.1 - k.1)‖) ∂vlasovMeasure f s) ≤
        ENNReal.ofReal (C * (1 + ‖i.2‖) * signB row N * (N : ℝ) ^ η) := by
  obtain ⟨A, hA, hgrad⟩ := cut_swc_velocity_support hχ row hrow
  obtain ⟨B, hB, hvisit⟩ := cut_switch_mean_base hf row hrow
  obtain ⟨W, hW, hweight⟩ := cut_switch_weighted_mean_base hf hα1 hα2 hχ row hrow hη
  refine ⟨2 * (A * B + W), by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop 1, hweight] with N hN hWrow
  intro s hs i D
  let δ (k : Phase) := ‖fderiv ℝ (fun v : Pos => switchC χ row N (i.1,v) k) i.2‖
  have hD (k : Phase) : D k = 2 * δ k := by
    dsimp only [D, δ]
    rw [cut_switch_second_velocity, norm_neg, two_mul]
  have hb : 0 ≤ signB row N := (swi_signB_pos row hN).le
  have hm : 0 ≤ signm row N := (swi_m_pos row hN).le
  have hM : 0 ≤ signM row N := by unfold signM; positivity
  have hcoef : 0 ≤ 2 * A * (signm row N / signB row N) := by positivity
  constructor
  · calc
      _ ≤ ∫⁻ k, ENNReal.ofReal (2 * A * (signm row N / signB row N)) *
            ENNReal.ofReal (switchS row N i k) ∂vlasovMeasure f s := by
        apply lintegral_mono
        intro k
        change ENNReal.ofReal (D k) ≤ ENNReal.ofReal _ * ENNReal.ofReal _
        rw [hD, ← ENNReal.ofReal_mul hcoef]
        exact ENNReal.ofReal_le_ofReal (by linarith only [hgrad N hN i k])
      _ = _ * (∫⁻ k, ENNReal.ofReal (switchS row N i k) ∂vlasovMeasure f s) :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ _ := by
        refine (mul_le_mul' le_rfl (hvisit N hN s hs i)).trans ?_
        rw [← ENNReal.ofReal_mul hcoef]
        apply ENNReal.ofReal_le_ofReal
        change 2 * A * (signm row N / signB row N) * (B * (1 + ‖i.2‖) * signM row N) ≤ _
        nlinarith only [show 0 ≤ 2 * W * (1 + ‖i.2‖) *
          (signm row N / signB row N) * signM row N by positivity]
  · have he : (fun k : Phase => ENNReal.ofReal (D k * ‖rieszKernel α (i.1 - k.1)‖)) =
        fun k : Phase => ENNReal.ofReal 2 * ENNReal.ofReal (δ k * ‖rieszKernel α (i.1 - k.1)‖) := by
      funext k
      rw [hD, mul_assoc, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
    rw [he]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine (mul_le_mul' le_rfl (hWrow s hs i)).trans ?_
    rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
    apply ENNReal.ofReal_le_ofReal
    nlinarith only [show 0 ≤ 2 * (A * B) * (1 + ‖i.2‖) * signB row N * (N : ℝ) ^ η by positivity]

end RieszChaos.ProofsB
