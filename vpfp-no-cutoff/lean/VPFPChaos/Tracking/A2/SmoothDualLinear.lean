module

public import VPFPChaos.Tracking.A2.Duality

/-!
# A2: linear-in-`r` dual estimate for smooth fields when `r ≥ 3`

The layer-cake interpolation constant produced by `trkA2_interp_smooth_p_bound` is
controlled by `C r` for `r ≥ 3`: with `p = r/(r-1)` we have `p - 1 = 1/(r-1)` and
`2 - p ≥ 1/2`, so both denominator terms are bounded linearly in `r`.  Combining
this arithmetical bound with the self-adjoint duality step gives the smooth dual
`L^r` estimate with constant `C r`, uniform in the mollifier scale `a`.
-/

@[expose] public section

noncomputable section

open CoulombCutoff MeasureTheory Set Metric Filter
open scoped NNReal ENNReal Topology Pointwise

namespace VPFPChaos.Tracking.A2

open VPFPChaos.Tracking.Interface

/-- Explicit arithmetic bound: for `r ≥ 3` and `p = r/(r-1)`, the interpolation
constant is at most `max (3 A₁ + 4 A₂²) 1 * r`. -/
lemma trkA2_interpConstant_le_linear
    {A₁ A₂ p r : ℝ} (hA₁ : 0 ≤ A₁) (hA₂ : 0 ≤ A₂)
    (hr : 3 ≤ r) (hp : p = r / (r - 1)) :
    (p * (2 * A₁ / (p - 1) + 4 * A₂ ^ 2 / (2 - p))) ^ (1 / p) ≤
      max (3 * A₁ + 4 * A₂ ^ 2) 1 * r := by
  have hrm1 : 0 < r - 1 := by linarith
  have hrpos : 0 < r := by linarith
  have hp1 : 1 < p := by
    rw [hp, lt_div_iff₀ hrm1]
    linarith
  have hp2 : p < 2 := by
    rw [hp, div_lt_iff₀ hrm1]
    linarith
  have hp32 : p ≤ 3 / 2 := by
    rw [hp, div_le_iff₀ hrm1]
    linarith
  have hp_sub1_pos : 0 < p - 1 := by linarith
  have hsub2_pos : 0 < 2 - p := by linarith
  have hp_sub1_eq : p - 1 = 1 / (r - 1) := by
    rw [hp]
    field_simp [hrm1.ne']
    ring
  have hsub2_eq : 2 - p = (r - 2) / (r - 1) := by
    rw [hp]
    field_simp [hrm1.ne']
    ring
  have hinv1 : 1 / (p - 1) = r - 1 := by
    rw [hp_sub1_eq]
    field_simp [hrm1.ne']
  have hr2pos : 0 < r - 2 := by linarith
  have hinv2_eq : 1 / (2 - p) = (r - 1) / (r - 2) := by
    rw [hsub2_eq]
    field_simp [hr2pos.ne']
  have hinv2_le : 1 / (2 - p) ≤ 2 := by
    rw [hinv2_eq, div_le_iff₀ hr2pos]
    linarith
  have hinv1_inv : (p - 1)⁻¹ = r - 1 := by simpa [one_div] using hinv1
  have hinv2_inv_le : (2 - p)⁻¹ ≤ 2 := by simpa [one_div] using hinv2_le
  have hfirst_eq : 2 * A₁ / (p - 1) = 2 * A₁ * (r - 1) := by
    rw [div_eq_mul_inv, hinv1_inv]
  have hsecond_eq : 4 * A₂ ^ 2 / (2 - p) = 4 * A₂ ^ 2 * (2 - p)⁻¹ := by
    rw [div_eq_mul_inv]
  have hterm1 : p * (2 * A₁ / (p - 1)) ≤ 3 * A₁ * r := by
    rw [hfirst_eq]
    have hrm1_nonneg : 0 ≤ r - 1 := by linarith
    calc p * (2 * A₁ * (r - 1))
        = 2 * A₁ * (r - 1) * p := by ring
      _ ≤ 2 * A₁ * (r - 1) * (3 / 2) := by
          exact mul_le_mul_of_nonneg_left hp32 (by positivity)
      _ = 3 * A₁ * (r - 1) := by ring
      _ ≤ 3 * A₁ * r := by
          exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hterm2 : p * (4 * A₂ ^ 2 / (2 - p)) ≤ 4 * A₂ ^ 2 * r := by
    rw [hsecond_eq]
    have h4 : 0 ≤ 4 * A₂ ^ 2 := mul_nonneg (by norm_num) (pow_nonneg hA₂ 2)
    calc p * (4 * A₂ ^ 2 * (2 - p)⁻¹)
        = 4 * A₂ ^ 2 * (2 - p)⁻¹ * p := by ring
      _ ≤ 4 * A₂ ^ 2 * 2 * p := by
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hinv2_inv_le h4) (by linarith)
      _ ≤ 4 * A₂ ^ 2 * 2 * (3 / 2) := by
          exact mul_le_mul_of_nonneg_left hp32 (by positivity)
      _ = 12 * A₂ ^ 2 := by ring
      _ ≤ 4 * A₂ ^ 2 * r := by
          have hA2sq : 0 ≤ A₂ ^ 2 := by positivity
          nlinarith [hA2sq, hr]
  have hinner_nonneg : 0 ≤ p * (2 * A₁ / (p - 1) + 4 * A₂ ^ 2 / (2 - p)) := by
    have h1 : 0 ≤ 2 * A₁ / (p - 1) := by positivity
    have h2 : 0 ≤ 4 * A₂ ^ 2 / (2 - p) := by positivity
    positivity
  have hinner_le :
      p * (2 * A₁ / (p - 1) + 4 * A₂ ^ 2 / (2 - p)) ≤
        (3 * A₁ + 4 * A₂ ^ 2) * r := by
    calc p * (2 * A₁ / (p - 1) + 4 * A₂ ^ 2 / (2 - p))
        = p * (2 * A₁ / (p - 1)) + p * (4 * A₂ ^ 2 / (2 - p)) := by ring
      _ ≤ 3 * A₁ * r + 4 * A₂ ^ 2 * r := add_le_add hterm1 hterm2
      _ = (3 * A₁ + 4 * A₂ ^ 2) * r := by ring
  have hK0_nonneg : 0 ≤ 3 * A₁ + 4 * A₂ ^ 2 := by positivity
  have hK_nonneg : 0 ≤ max (3 * A₁ + 4 * A₂ ^ 2) 1 := le_trans zero_le_one (le_max_right _ _)
  have hK_le : 3 * A₁ + 4 * A₂ ^ 2 ≤ max (3 * A₁ + 4 * A₂ ^ 2) 1 :=
    le_max_left _ _
  have hr_nonneg : 0 ≤ r := by linarith
  have hbase_le :
      p * (2 * A₁ / (p - 1) + 4 * A₂ ^ 2 / (2 - p)) ≤
        max (3 * A₁ + 4 * A₂ ^ 2) 1 * r := by
    refine le_trans hinner_le ?_
    exact mul_le_mul_of_nonneg_right hK_le hr_nonneg
  have hbase_ge_one : 1 ≤ max (3 * A₁ + 4 * A₂ ^ 2) 1 * r := by
    have hK_ge_one : 1 ≤ max (3 * A₁ + 4 * A₂ ^ 2) 1 := le_max_right _ _
    nlinarith
  have hrpow_le := Real.rpow_le_rpow hinner_nonneg hbase_le (by positivity : 0 ≤ 1 / p)
  have hexp_le_one : 1 / p ≤ 1 := by
    rw [div_le_one (by linarith : 0 < p)]
    exact hp1.le
  have hself := Real.rpow_le_self_of_one_le hbase_ge_one hexp_le_one
  exact hrpow_le.trans hself

/-- Smooth dual `L^r` bound for `r ≥ 3` with linear constant in `r`, conditional on a
weak `(1,1)` estimate uniform in the mollifier scale `a`. -/
theorem trkA2_duality_smooth_r_ge3
    {φ : Pos → ℝ} (hφ : trkA2_Mollifier φ) {A₁ : ℝ} (hA₁ : 0 ≤ A₁)
    (hweak : ∀ a : ℝ, 0 < a → trkA2_WeakType11 (trkA2_DKQ φ a) A₁)
    {a r : ℝ} (ha : 0 < a) (hr : 3 ≤ r)
    {Q : Pos → Pos} (hQ : ContDiff ℝ 1 Q) (hQs : HasCompactSupport Q) :
    trkA2_lp r (trkA2_DKQ φ a Q) ≤
      ENNReal.ofReal (max (3 * A₁ + 4 * (4 * Real.pi) ^ 2) 1 * r) *
        trkA2_lp r Q := by
  let p : ℝ := r / (r - 1)
  have hp_def : p = r / (r - 1) := rfl
  have hrm1 : 0 < r - 1 := by linarith
  have hp1 : 1 < p := by
    rw [hp_def, lt_div_iff₀ hrm1]
    linarith
  have hp2 : p < 2 := by
    rw [hp_def, div_lt_iff₀ hrm1]
    linarith
  have hp_sub1_pos : 0 < p - 1 := by linarith
  have hsub2_pos : 0 < 2 - p := by linarith
  have hinner_nonneg :
      0 ≤ p * (2 * A₁ / (p - 1) + 4 * (4 * Real.pi) ^ 2 / (2 - p)) := by
    have h1 : 0 ≤ 2 * A₁ / (p - 1) := by positivity
    have h2 : 0 ≤ 4 * (4 * Real.pi) ^ 2 / (2 - p) := by positivity
    positivity
  have hB_nonneg :
      0 ≤ (p * (2 * A₁ / (p - 1) + 4 * (4 * Real.pi) ^ 2 / (2 - p))) ^ (1 / p) :=
    Real.rpow_nonneg hinner_nonneg _
  have hstrong : ∀ G : Pos → Pos, ContDiff ℝ 1 G → HasCompactSupport G →
      trkA2_lp p (trkA2_DKQ φ a G) ≤
        ENNReal.ofReal
          ((p * (2 * A₁ / (p - 1) + 4 * (4 * Real.pi) ^ 2 / (2 - p))) ^ (1 / p)) *
          trkA2_lp p G := by
    intro G hG hGs
    exact trkA2_interp_smooth_p_bound hφ ha hA₁ (hweak a ha) hp1 hp2 hG hGs
  have hdual := trkA2_duality_smooth_r hφ ha hp1 (by linarith) hp_def hB_nonneg hstrong hQ hQs
  have hB_le := trkA2_interpConstant_le_linear hA₁ (by positivity : 0 ≤ (4 * Real.pi))
    hr hp_def
  calc trkA2_lp r (trkA2_DKQ φ a Q)
      ≤ ENNReal.ofReal
          ((p * (2 * A₁ / (p - 1) + 4 * (4 * Real.pi) ^ 2 / (2 - p))) ^ (1 / p)) *
          trkA2_lp r Q := hdual
    _ ≤ ENNReal.ofReal (max (3 * A₁ + 4 * (4 * Real.pi) ^ 2) 1 * r) *
          trkA2_lp r Q := by
        gcongr

end VPFPChaos.Tracking.A2
