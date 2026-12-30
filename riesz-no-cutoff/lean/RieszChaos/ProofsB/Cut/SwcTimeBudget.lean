module

public import RieszChaos.ProofsB.Cut.SwcSum

@[expose] public section
namespace RieszChaos.ProofsB

open Set Filter MeasureTheory

set_option maxHeartbeats 500000 in
/-- Integration of the regular and bare force budgets at a fixed edge.
The logarithm on the Coulomb row is absorbed in the arbitrary loss. -/
theorem cut_swc_time_budget (r : ScalesRow) (hr : IsSignScaleRow r) {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,
      let h := signH r N
      let d : ℝ := r.d
      let R := signRstar r N
      let a := signA r N
      let b := signB r N
      let S := signm r N / b * signM r N
      let L := R ^ (1 + d) * (S * (N : ℝ) ^ (-(1 + d) / 3) + b / N)
      let Q := S * R ^ d / (N : ℝ)
      ∀ (A : ℝ), 0 ≤ A → ∀ J : ℝ → ℝ, IntervalIntegrable J volume 0 h →
      (∀ u ∈ Ioo 0 h, J u ≤ A * (N : ℝ) ^ (η / 2) *
        (L + Q * (a + u) ^ (-1 + d))) →
      (∫ u in (0 : ℝ)..h, J u) ≤ C * A * (N : ℝ) ^ η * cut_swc_edge_scale r N := by
  have hη₂ : 0 < η / 2 := by linarith
  obtain ⟨K,hK,hT⟩ := S11.eventually_integral_rpow_le_row r hr hη₂
  refine ⟨max 1 K, zero_le_one.trans (le_max_left _ _), ?_⟩
  filter_upwards [hT, eventually_ge_atTop (1 : ℕ)] with N hT hN
  intro h d R a b S L Q A hA J hJ hJle
  have hh : 0 < h := signH_pos r hN
  have ha : 0 < a := signA_pos r hN
  have hR : 0 < R := signRstar_pos r hN
  have hb : 0 < b := signB_pos r hN
  have hm : 0 < signm r N := signm_pos r hN
  have hS : 0 ≤ S := by dsimp [S]; unfold signM; positivity
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hQ : 0 ≤ Q := by dsimp [Q]; positivity
  let φ (u : ℝ) := (a + u) ^ (-1 + d)
  have hcont : ContinuousOn φ (uIcc 0 h) := by
    refine (continuous_const.add continuous_id).continuousOn.rpow_const ?_
    intro u hu
    have hu₀ : 0 ≤ u := (uIcc_of_le hh.le ▸ hu).1
    left
    change a + u ≠ 0
    exact (add_pos_of_pos_of_nonneg ha hu₀).ne'
  have hφ : IntervalIntegrable φ volume 0 h := hcont.intervalIntegrable
  have hF : IntervalIntegrable (fun u => A * (N : ℝ) ^ (η / 2) * (L + Q * φ u)) volume 0 h :=
    (intervalIntegrable_const.add (hφ.const_mul Q)).const_mul _
  have hgeom : h * L + Q * h ^ d = cut_swc_edge_scale r N := by
    unfold cut_swc_edge_scale
    dsimp [L, Q, d, h, R, S, b]
    ring
  let E := (N : ℝ) ^ (η / 2)
  have hE : 1 ≤ E := Real.one_le_rpow (by exact_mod_cast hN) hη₂.le
  have hEη : E * E = (N : ℝ) ^ η := by
    dsimp [E]
    rw [← Real.rpow_add (by positivity), add_halves]
  have hApos : 0 ≤ max 1 K := zero_le_one.trans (le_max_left _ _)
  calc
    _ ≤ ∫ u in (0 : ℝ)..h, A * E * (L + Q * φ u) :=
      intervalIntegral.integral_mono_on_of_le_Ioo hh.le hJ hF hJle
    _ = A * E * (h * L + Q * (∫ u in (0 : ℝ)..h, φ u)) := by
      have hConst : (∫ _u in (0 : ℝ)..h, L) = h * L := by
        rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
      have hmul : (∫ u in (0 : ℝ)..h, Q * φ u) = Q * (∫ u in (0 : ℝ)..h, φ u) :=
        intervalIntegral.integral_const_mul Q φ
      calc
        _ = (A * E) * (∫ u in (0 : ℝ)..h, L + Q * φ u) :=
          intervalIntegral.integral_const_mul _ _
        _ = _ := by
          rw [intervalIntegral.integral_add intervalIntegrable_const (hφ.const_mul Q), hConst, hmul]
    _ ≤ A * E * (h * L + Q * (K * E * h ^ d)) := by
      gcongr
    _ ≤ A * E * (max 1 K * E * (h * L + Q * h ^ d)) := by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have hE' : 1 ≤ max 1 K * E :=
        one_le_mul_of_one_le_of_one_le (le_max_left _ _) hE
      have hK' : K * E ≤ max 1 K * E :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) (zero_le_one.trans hE)
      calc
        _ ≤ (max 1 K * E) * (h * L) + Q * ((max 1 K * E) * h ^ d) :=
          add_le_add (le_mul_of_one_le_left (by positivity) hE')
            (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hK' (by positivity)) hQ)
        _ = _ := by ring
    _ = _ := by
      rw [← hEη, ← hgeom]
      ring

end RieszChaos.ProofsB
