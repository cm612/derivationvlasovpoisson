module

public import RieszChaos.ProofsB.MaxwellLayer.MxkE0
public import RieszChaos.ProofsB.MaxwellLayer.MxkE2

/-! # Short and long parts of the velocity kernel: bounds, symmetry, measurability -/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology InnerProductSpace ENNReal

namespace RieszChaos.ProofsB.Mxw

/-- The velocity potential kernel `L = K + ∇Y` as a vector field. -/
noncomputable def mxkL (χ : ℝ → ℝ) (τ r : ℝ) (y : Pos) : Pos :=
  rieszKernel 2 y + gradient (Y χ τ r) y

/-- The short part of `L`, supported in `‖y‖ ≤ 2r`. -/
noncomputable def mxkL1 (χ : ℝ → ℝ) (τ r : ℝ) (y : Pos) : Pos :=
  if ‖y‖ ≤ 2 * r then mxkL χ τ r y else 0

/-- The long part of `L`, supported in `2r < ‖y‖`. -/
noncomputable def mxkL2 (χ : ℝ → ℝ) (τ r : ℝ) (y : Pos) : Pos :=
  if 2 * r < ‖y‖ then mxkL χ τ r y else 0

/-- The velocity pair kernel `⟪v - v', L_1(x - x')⟫`. -/
noncomputable def mxkP1 (χ : ℝ → ℝ) (τ r : ℝ) (z w : Phase) : ℝ :=
  ⟪z.2 - w.2, mxkL1 χ τ r (z.1 - w.1)⟫_ℝ

/-- The velocity pair kernel `⟪v - v', L_2(x - x')⟫`. -/
noncomputable def mxkP2 (χ : ℝ → ℝ) (τ r : ℝ) (z w : Phase) : ℝ :=
  ⟪z.2 - w.2, mxkL2 χ τ r (z.1 - w.1)⟫_ℝ

lemma mxkL_odd {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {τ r : ℝ} (hτ : 0 < τ) (hr : 0 < r)
    (h2r : 2 * r ≤ τ) (y : Pos) : mxkL χ τ r (-y) = -mxkL χ τ r y := by
  unfold mxkL
  rw [rieszKernel_neg, mxk_gradient_odd hχ hτ hr h2r y, ← neg_add]

lemma mxkL1_odd {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {τ r : ℝ} (hτ : 0 < τ) (hr : 0 < r)
    (h2r : 2 * r ≤ τ) (y : Pos) : mxkL1 χ τ r (-y) = -mxkL1 χ τ r y := by
  unfold mxkL1
  rw [norm_neg]
  by_cases h : ‖y‖ ≤ 2 * r
  · rw [if_pos h, if_pos h, mxkL_odd hχ hτ hr h2r]
  · rw [if_neg h, if_neg h, neg_zero]

lemma mxkL2_odd {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {τ r : ℝ} (hτ : 0 < τ) (hr : 0 < r)
    (h2r : 2 * r ≤ τ) (y : Pos) : mxkL2 χ τ r (-y) = -mxkL2 χ τ r y := by
  unfold mxkL2
  rw [norm_neg]
  by_cases h : 2 * r < ‖y‖
  · rw [if_pos h, if_pos h, mxkL_odd hχ hτ hr h2r]
  · rw [if_neg h, if_neg h, neg_zero]

lemma mxkP1_symm {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {τ r : ℝ} (hτ : 0 < τ) (hr : 0 < r)
    (h2r : 2 * r ≤ τ) (z w : Phase) : mxkP1 χ τ r w z = mxkP1 χ τ r z w := by
  unfold mxkP1
  have e1 : w.2 - z.2 = -(z.2 - w.2) := (neg_sub _ _).symm
  have e2 : w.1 - z.1 = -(z.1 - w.1) := (neg_sub _ _).symm
  rw [e1, e2, mxkL1_odd hχ hτ hr h2r, inner_neg_neg]

lemma mxkP2_symm {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {τ r : ℝ} (hτ : 0 < τ) (hr : 0 < r)
    (h2r : 2 * r ≤ τ) (z w : Phase) : mxkP2 χ τ r w z = mxkP2 χ τ r z w := by
  unfold mxkP2
  have e1 : w.2 - z.2 = -(z.2 - w.2) := (neg_sub _ _).symm
  have e2 : w.1 - z.1 = -(z.1 - w.1) := (neg_sub _ _).symm
  rw [e1, e2, mxkL2_odd hχ hτ hr h2r, inner_neg_neg]

lemma mxk_rpow_sq {x : ℝ} (hx : 0 ≤ x) : (x ^ (-(2 : ℝ))) ^ 2 = x ^ (-(4 : ℝ)) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
  norm_num

/-- The short part of `L` is bounded by the short envelope. -/
lemma mxkL1_norm_le {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {CL : ℝ}
    (hCL : ∀ (τ r : ℝ), 0 < r → 2 * r ≤ τ → ∀ y : Pos,
      ‖rieszKernel 2 y + gradient (Y χ τ r) y‖ ≤ CL * ‖y‖ ^ (-(2 : ℝ)))
    {τ r : ℝ} (hr : 0 < r) (h2r : 2 * r ≤ τ) (y : Pos) :
    ‖mxkL1 χ τ r y‖ ≤ CL * mxkKS r y := by
  unfold mxkL1 mxkKS
  by_cases h : ‖y‖ ≤ 2 * r
  · have hy : y ∈ Metric.closedBall (0 : Pos) (2 * r) := by
      rw [Metric.mem_closedBall, dist_zero_right]; exact h
    rw [if_pos h, Set.indicator_of_mem hy]
    exact hCL τ r hr h2r y
  · have hy : y ∉ Metric.closedBall (0 : Pos) (2 * r) := by
      rw [Metric.mem_closedBall, dist_zero_right]; exact h
    rw [if_neg h, Set.indicator_of_notMem hy, norm_zero, mul_zero]

/-- The long part of `L` squared is bounded by the long envelope. -/
lemma mxkL2_norm_sq_le {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {CL : ℝ}
    (hCL : ∀ (τ r : ℝ), 0 < r → 2 * r ≤ τ → ∀ y : Pos,
      ‖rieszKernel 2 y + gradient (Y χ τ r) y‖ ≤ CL * ‖y‖ ^ (-(2 : ℝ)))
    {τ r : ℝ} (hCL0 : 0 ≤ CL) (hr : 0 < r) (h2r : 2 * r ≤ τ) (y : Pos) :
    ‖mxkL2 χ τ r y‖ ^ 2 ≤ CL ^ 2 * mxkKL τ y := by
  unfold mxkL2 mxkKL
  by_cases h : 2 * r < ‖y‖
  · rw [if_pos h]
    by_cases hτy : τ ≤ ‖y‖
    · rw [Set.indicator_of_mem (show y ∈ {u : Pos | τ ≤ ‖u‖} from hτy)]
      have hy0 : y ≠ 0 := by
        intro hc; rw [hc, norm_zero] at h; linarith
      have hs : 0 < ‖y‖ := norm_pos_iff.mpr hy0
      have hb := hCL τ r hr h2r y
      have hn : 0 ≤ ‖mxkL χ τ r y‖ := norm_nonneg _
      calc ‖mxkL χ τ r y‖ ^ 2 ≤ (CL * ‖y‖ ^ (-(2 : ℝ))) ^ 2 := by
            apply pow_le_pow_left₀ hn hb
        _ = CL ^ 2 * (‖y‖ ^ (-(2 : ℝ))) ^ 2 := by ring
        _ = CL ^ 2 * ‖y‖ ^ (-(4 : ℝ)) := by rw [mxk_rpow_sq (norm_nonneg _)]
    · rw [Set.indicator_of_notMem (show y ∉ {u : Pos | τ ≤ ‖u‖} from hτy)]
      have hlt : ‖y‖ < τ := lt_of_not_ge hτy
      have hz : mxkL χ τ r y = 0 := by
        unfold mxkL
        exact mxk_L_eq_zero_annulus hχ hr h2r h hlt
      rw [hz, norm_zero]
      simp
  · rw [if_neg h, norm_zero]
    have : 0 ≤ CL ^ 2 * (Set.indicator {u : Pos | τ ≤ ‖u‖} (fun u => ‖u‖ ^ (-(4 : ℝ))) y) := by
      apply mul_nonneg (sq_nonneg _)
      exact Set.indicator_nonneg (fun u _ => by positivity) y
    simpa using this

end RieszChaos.ProofsB.Mxw
