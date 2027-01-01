module

public import VPFPChaos.Tracking.A2.Near2Part2

/-!
# A2: uniform strong `L^p` estimates near `p = 2` from weak `(1,1)` and strong `L^3`

Final split piece; split copy of the verified near-`L²` argument (original
`.ultramath/smyc7z2n7/m2/A2Near2Interp.lean`), divided into modules of at most 450
lines.  The interpolation uses the uniform strong `L^3` endpoint obtained by duality
from the `p = 3 / 2` endpoint, so the layer-cake denominator `3 - p` stays bounded
away from zero on `3 / 2 ≤ p < 2`.
-/

@[expose] public section

noncomputable section

open CoulombCutoff MeasureTheory Set Metric Filter
open scoped NNReal ENNReal Topology Pointwise

namespace VPFPChaos.Tracking.A2

open VPFPChaos.Tracking.Interface

/-- Strong `L^p` estimate (`1 < p < 2`) from weak `(1,1)` and strong `L^3` for smooth
compactly supported fields. -/
theorem trkA2_interp_strong_q3
    {φ : Pos → ℝ} (hφ : trkA2_Mollifier φ) {a A₁ C : ℝ} (ha : 0 < a)
    (hA₁ : 0 ≤ A₁) (hC : 0 ≤ C)
    (hweak : trkA2_WeakType11 (trkA2_DKQ φ a) A₁)
    (hL3 : ∀ Q : Pos → Pos, Measurable Q →
      trkA2_lp 3 (trkA2_DKQ φ a Q) ≤ ENNReal.ofReal C * trkA2_lp 3 Q)
    {p : ℝ} (hp1 : 1 < p) (hp2 : p < 2)
    {G : Pos → Pos} (hG : ContDiff ℝ 1 G) (hGs : HasCompactSupport G) :
    trkA2_lp p (trkA2_DKQ φ a G) ≤
      ENNReal.ofReal ((p * (2 * A₁ / (p - 1) + 8 * C ^ 3 / (3 - p))) ^ (1 / p)) *
        trkA2_lp p G := by
  have hp0 : 0 < p := by linarith
  have hlin : ∀ F G : Pos → Pos, Measurable F → Measurable G →
      Integrable (fun z : Pos => ‖F z‖ ^ 2) (volume : Measure Pos) →
      Integrable (fun z : Pos => ‖G z‖ ^ 2) (volume : Measure Pos) →
      trkA2_DKQ φ a (F + G) = trkA2_DKQ φ a F + trkA2_DKQ φ a G :=
    fun F G hF hG hF2 hG2 => trkA2_DKQ_add_of_L2 hφ ha hF hG hF2 hG2
  have hmeas : ∀ G : Pos → Pos, Measurable G →
      Integrable (fun z : Pos => ‖G z‖ ^ 2) (volume : Measure Pos) →
      AEMeasurable (fun y : Pos => ‖trkA2_DKQ φ a G y‖) (volume : Measure Pos) := by
    intro G hG hG2
    exact (trkA2_DKQ_measurable_of_L2 hφ ha hG hG2).norm.aemeasurable
  have hQm : Measurable G := hG.continuous.measurable
  have hQ2 : Integrable (fun z : Pos => ‖G z‖ ^ 2) (volume : Measure Pos) :=
    trkA2_integrable_norm_sq_of_cont_compact hG.continuous hGs
  have hbound := trkA2_interp_lintegral_bound_q3 (trkA2_DKQ φ a) hA₁ hC hweak hL3
    hlin hmeas hp1 hp2 hQm hQ2
  have hbase_nonneg : 0 ≤ p * (2 * A₁ / (p - 1) + 8 * C ^ 3 / (3 - p)) := by
    have h1 : 0 ≤ 2 * A₁ / (p - 1) := by positivity
    have h2 : 0 ≤ 8 * C ^ 3 / (3 - p) := by
      have h3p : 0 < 3 - p := by linarith
      have hC3 : 0 ≤ C ^ 3 := pow_nonneg hC 3
      positivity
    positivity
  unfold trkA2_lp
  calc (∫⁻ y : Pos, ENNReal.ofReal (‖trkA2_DKQ φ a G y‖ ^ p)) ^ (1 / p)
      ≤ (ENNReal.ofReal (p * (2 * A₁ / (p - 1) + 8 * C ^ 3 / (3 - p))) *
          ∫⁻ z : Pos, ENNReal.ofReal (‖G z‖ ^ p)) ^ (1 / p) :=
        ENNReal.rpow_le_rpow hbound (by positivity)
    _ = ENNReal.ofReal (p * (2 * A₁ / (p - 1) + 8 * C ^ 3 / (3 - p))) ^ (1 / p) *
          (∫⁻ z : Pos, ENNReal.ofReal (‖G z‖ ^ p)) ^ (1 / p) :=
        ENNReal.mul_rpow_of_nonneg _ _ (by positivity)
    _ = ENNReal.ofReal
          ((p * (2 * A₁ / (p - 1) + 8 * C ^ 3 / (3 - p))) ^ (1 / p)) *
          (∫⁻ z : Pos, ENNReal.ofReal (‖G z‖ ^ p)) ^ (1 / p) := by
        rw [ENNReal.ofReal_rpow_of_nonneg hbase_nonneg (by positivity)]

/-- Uniform strong `L^p` bound on `3/2 ≤ p < 2` for smooth compactly supported fields,
with the constant depending only on the mollifier `φ`. -/
theorem trkA2_hnear2_uniform {φ : Pos → ℝ} (hφ : trkA2_Mollifier φ) :
    ∃ E : ℝ, 0 < E ∧
      ∀ (a p : ℝ), 0 < a → 3 / 2 ≤ p → p < 2 →
        ∀ G : Pos → Pos, ContDiff ℝ 1 G → HasCompactSupport G →
          trkA2_lp p (trkA2_DKQ φ a G) ≤ ENNReal.ofReal E * trkA2_lp p G := by
  obtain ⟨A₁, hA₁pos, hweakA⟩ := trkA2_weak11_uniform hφ
  have hA₁ : 0 ≤ A₁ := hA₁pos.le
  let C : ℝ := ((3 / 2) * (2 * A₁ / ((3 : ℝ) / 2 - 1) +
    4 * (4 * Real.pi) ^ 2 / (2 - (3 : ℝ) / 2))) ^ (1 / ((3 : ℝ) / 2))
  have hCpos : 0 < C := by
    change 0 < ((3 / 2) * (2 * A₁ / ((3 : ℝ) / 2 - 1) +
      4 * (4 * Real.pi) ^ 2 / (2 - (3 : ℝ) / 2))) ^ (1 / ((3 : ℝ) / 2))
    apply Real.rpow_pos_of_pos
    have hden1 : (0 : ℝ) < (3 : ℝ) / 2 - 1 := by norm_num
    have hden2 : (0 : ℝ) < 2 - (3 : ℝ) / 2 := by norm_num
    have h1 : 0 ≤ 2 * A₁ / ((3 : ℝ) / 2 - 1) := by positivity
    have h2 : 0 < 4 * (4 * Real.pi) ^ 2 / (2 - (3 : ℝ) / 2) := by positivity
    have hsum : 0 < 2 * A₁ / ((3 : ℝ) / 2 - 1) +
        4 * (4 * Real.pi) ^ 2 / (2 - (3 : ℝ) / 2) := by linarith
    positivity
  have hC : 0 ≤ C := hCpos.le
  refine ⟨max (8 * A₁ + 16 * C ^ 3) 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), ?_⟩
  intro a p ha hp32 hp2 G hG hGs
  have hp1 : 1 < p := by linarith
  have hstrong32 : ∀ H : Pos → Pos, ContDiff ℝ 1 H → HasCompactSupport H →
      trkA2_lp (3 / 2) (trkA2_DKQ φ a H) ≤
        ENNReal.ofReal C * trkA2_lp (3 / 2) H := by
    intro H hH hHs
    have htmp := trkA2_interp_smooth_p_bound hφ ha hA₁ (hweakA a ha)
      (p := (3 : ℝ) / 2) (by norm_num) (by norm_num) hH hHs
    have hceq : C = ((3 / 2) * (2 * A₁ / ((3 : ℝ) / 2 - 1) +
        4 * (4 * Real.pi) ^ 2 / (2 - (3 : ℝ) / 2))) ^ (1 / ((3 : ℝ) / 2)) := rfl
    rw [hceq]
    exact htmp
  have hL3 : ∀ Q : Pos → Pos, Measurable Q →
      trkA2_lp 3 (trkA2_DKQ φ a Q) ≤ ENNReal.ofReal C * trkA2_lp 3 Q := by
    intro Q hQ
    exact trkA2_duality_measurable_r hφ ha (by norm_num : (1 : ℝ) < 3 / 2)
      (by norm_num : (2 : ℝ) < 3) (by norm_num : (3 : ℝ) / 2 = 3 / (3 - 1))
      hCpos hstrong32 hQ
  have hbound := trkA2_interp_strong_q3 hφ ha hA₁ hC (hweakA a ha) hL3 hp1 hp2 hG hGs
  have h3p : 1 ≤ 3 - p := by linarith
  have hpm1 : 1 / 2 ≤ p - 1 := by linarith
  have hC3 : 0 ≤ C ^ 3 := pow_nonneg hC 3
  have hp_le2 : p ≤ 2 := by linarith
  have hterm1 : p * (2 * A₁ / (p - 1)) ≤ 8 * A₁ := by
    have hden : 0 < p - 1 := by linarith
    have hdiv : 2 * A₁ / (p - 1) ≤ 4 * A₁ := by
      rw [div_le_iff₀ hden]
      nlinarith [hA₁, hpm1]
    calc p * (2 * A₁ / (p - 1)) ≤ 2 * (2 * A₁ / (p - 1)) :=
          mul_le_mul_of_nonneg_right hp_le2 (by positivity)
      _ ≤ 2 * (4 * A₁) := by nlinarith [hdiv, hA₁]
      _ = 8 * A₁ := by ring
  have hterm2 : p * (8 * C ^ 3 / (3 - p)) ≤ 16 * C ^ 3 := by
    have hden : 0 < 3 - p := by linarith
    have hdiv : 8 * C ^ 3 / (3 - p) ≤ 8 * C ^ 3 := by
      rw [div_le_iff₀ hden]
      nlinarith [hC3, h3p]
    calc p * (8 * C ^ 3 / (3 - p)) ≤ 2 * (8 * C ^ 3 / (3 - p)) :=
          mul_le_mul_of_nonneg_right hp_le2 (by positivity)
      _ ≤ 2 * (8 * C ^ 3) := by nlinarith [hdiv, hC3]
      _ = 16 * C ^ 3 := by ring
  have hbase_le : p * (2 * A₁ / (p - 1) + 8 * C ^ 3 / (3 - p)) ≤
      8 * A₁ + 16 * C ^ 3 := by
    calc p * (2 * A₁ / (p - 1) + 8 * C ^ 3 / (3 - p))
        = p * (2 * A₁ / (p - 1)) + p * (8 * C ^ 3 / (3 - p)) := by ring
      _ ≤ 8 * A₁ + 16 * C ^ 3 := add_le_add hterm1 hterm2
  have hbase_nonneg : 0 ≤ p * (2 * A₁ / (p - 1) + 8 * C ^ 3 / (3 - p)) := by
    have h1 : 0 ≤ 2 * A₁ / (p - 1) := by positivity
    have h2 : 0 ≤ 8 * C ^ 3 / (3 - p) := by
      have h3p' : 0 < 3 - p := by linarith
      positivity
    positivity
  have hM_nonneg : 0 ≤ 8 * A₁ + 16 * C ^ 3 := by positivity
  have hpow_le : (p * (2 * A₁ / (p - 1) + 8 * C ^ 3 / (3 - p))) ^ (1 / p) ≤
      max (8 * A₁ + 16 * C ^ 3) 1 := by
    have h1 := Real.rpow_le_rpow hbase_nonneg hbase_le (by positivity : (0 : ℝ) ≤ 1 / p)
    have h2 := Real.rpow_le_rpow hM_nonneg (le_max_left (8 * A₁ + 16 * C ^ 3) 1)
      (by positivity : (0 : ℝ) ≤ 1 / p)
    have hp_inv_le : 1 / p ≤ 1 := by
      rw [div_le_iff₀ (by linarith : (0 : ℝ) < p)]
      linarith
    have h3 := Real.rpow_le_self_of_one_le (le_max_right (8 * A₁ + 16 * C ^ 3) 1) hp_inv_le
    linarith
  have hconst_le : ENNReal.ofReal
      ((p * (2 * A₁ / (p - 1) + 8 * C ^ 3 / (3 - p))) ^ (1 / p)) ≤
      ENNReal.ofReal (max (8 * A₁ + 16 * C ^ 3) 1) :=
    ENNReal.ofReal_le_ofReal hpow_le
  calc trkA2_lp p (trkA2_DKQ φ a G)
      ≤ ENNReal.ofReal
          ((p * (2 * A₁ / (p - 1) + 8 * C ^ 3 / (3 - p))) ^ (1 / p)) *
          trkA2_lp p G := hbound
    _ ≤ ENNReal.ofReal (max (8 * A₁ + 16 * C ^ 3) 1) * trkA2_lp p G := by
        gcongr

/-- **Exact block A2 interface**: `Interface.trkA2All` follows unconditionally from the
uniform weak `(1,1)` estimate and the uniform near-`L²` strong estimate proved above. -/
theorem trkA2_exact_interface : VPFPChaos.Tracking.Interface.trkA2All := by
  refine trkA2All_of_weak_near2 ?_ ?_
  · intro φ hφ
    obtain ⟨A, hApos, hweak⟩ := trkA2_weak11_uniform hφ
    exact ⟨A, hApos.le, hweak⟩
  · intro φ hφ
    exact trkA2_hnear2_uniform hφ


end VPFPChaos.Tracking.A2
