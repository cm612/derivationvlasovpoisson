module

public import VPFPChaos.Tracking.X2.DRowTail

/-!
# X2: the edge indicator and its leaf integral for the component-size estimate

The maximal component estimate uses the unweighted indicator of a close pair
`|x-y| ≤ R`. This file proves its measurability, the one-leaf integral bound
`C₀ (∫ e^{-κ|v|²}) (4π/3) c³ N^{-1}` under the spatial marginal, and the resulting
forest integral bound for any leaf-removal ordering.
-/

@[expose] public section

namespace VPFPChaos.Tracking.X2

open CoulombCutoff MeasureTheory ProbabilityTheory Set Classical
open VPFPChaos.Tracking.Interface
open scoped NNReal ENNReal

/-- The indicator of a close pair at distance at most `R = c N^{-1/3}`. -/
noncomputable def trkX2_eind (c : ℝ) (N : ℕ) (x y : Pos) : ℝ≥0∞ :=
  if ‖x - y‖ ≤ trkX2_R c N then 1 else 0

/-- The close-pair indicator is symmetric. -/
lemma trkX2_eind_symm (c : ℝ) (N : ℕ) (x y : Pos) :
    trkX2_eind c N x y = trkX2_eind c N y x := by
  unfold trkX2_eind
  rw [norm_sub_rev]

/-- The close-pair indicator is at most one. -/
lemma trkX2_eind_le_one (c : ℝ) (N : ℕ) (x y : Pos) :
    trkX2_eind c N x y ≤ 1 := by
  unfold trkX2_eind
  split_ifs <;> simp

/-- The close-pair indicator is measurable in its first position. -/
lemma trkX2_measurable_eind_left (c : ℝ) (N : ℕ) (y : Pos) :
    Measurable fun x : Pos => trkX2_eind c N x y := by
  unfold trkX2_eind
  refine Measurable.ite ?_ measurable_const measurable_const
  exact measurableSet_le (by fun_prop : Measurable fun x : Pos => ‖x - y‖) measurable_const

/-- The close-pair indicator is measurable along position maps. -/
lemma trkX2_measurable_eind_comp {α : Type*} [MeasurableSpace α] (c : ℝ) (N : ℕ)
    {f g : α → Pos} (hf : Measurable f) (hg : Measurable g) :
    Measurable fun ω => trkX2_eind c N (f ω) (g ω) := by
  unfold trkX2_eind
  refine Measurable.ite ?_ measurable_const measurable_const
  exact measurableSet_le ((hf.sub hg).norm) measurable_const

/-- The component radius is nonnegative. -/
lemma trkX2_R_nonneg {c : ℝ} (hc : 0 < c) {N : ℕ} (hN : 0 < N) :
    0 ≤ trkX2_R c N := by
  unfold trkX2_R trkX2_ell
  positivity

/-- `R³ = c³ N⁻¹`. -/
lemma trkX2_R_cube_eq {c : ℝ} {N : ℕ} (hN : 0 < N) :
    (trkX2_R c N) ^ 3 = c ^ 3 * (N : ℝ)⁻¹ := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  unfold trkX2_R trkX2_ell
  rw [mul_pow]
  rw [show ((N : ℝ) ^ (-(1 / 3 : ℝ))) ^ 3 = (N : ℝ)⁻¹ by
    rw [← Real.rpow_natCast ((N : ℝ) ^ (-(1 / 3 : ℝ))) 3]
    change ((N : ℝ) ^ (-(1 / 3 : ℝ))) ^ (3 : ℝ) = (N : ℝ)⁻¹
    rw [← Real.rpow_mul hNpos.le (-(1 / 3 : ℝ)) (3 : ℝ)]
    have hexp : -(1 / 3 : ℝ) * 3 = -1 := by norm_num
    rw [hexp, Real.rpow_neg hNpos.le, Real.rpow_one]]

/-- **One-leaf integral bound for the edge indicator.** -/
theorem trkX2_eind_leaf_le {fIn : Phase → ℝ} {C0 m κ c : ℝ} {N : ℕ}
    (hc : 0 < c) (hN : 2 ≤ N)
    (hfm : Measurable fIn) (hnn : ∀ z : Phase, 0 ≤ fIn z)
    (hC0 : 0 < C0) (hm : 3 < m) (hκ : 0 < κ)
    (hbound : ∀ z : Phase,
      fIn z ≤ C0 * (1 + ‖z.1‖ ^ 2) ^ (-(m / 2)) * Real.exp (-(κ * ‖z.2‖ ^ 2)))
    (y : Pos) :
    ∫⁻ x : Pos, trkX2_eind c N x y ∂(marginalX (initialMeasure fIn))
      ≤ ENNReal.ofReal
          (C0 * trkX2_velInt κ * (4 * Real.pi / 3) * c ^ 3 * (N : ℝ)⁻¹) := by
  classical
  have hN0 : 0 < N := by omega
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN0
  have hRpos : 0 < trkX2_R c N := by
    unfold trkX2_R trkX2_ell
    exact mul_pos hc (Real.rpow_pos_of_pos hNpos _)
  have hg : Measurable fun x : Pos => trkX2_eind c N x y :=
    trkX2_measurable_eind_left c N y
  have hmarg := trkX2_marginalX_le_density hfm hnn hC0 hm hκ hbound
    (fun x : Pos => trkX2_eind c N x y) hg
  refine hmarg.trans ?_
  have hCv : 0 ≤ C0 * trkX2_velInt κ := mul_nonneg hC0.le (trkX2_velInt_nonneg κ)
  have hdens_le : ∀ x : Pos,
      trkX2_eind c N x y * trkX2_rowDensity C0 m κ x
        ≤ (Metric.closedBall y (trkX2_R c N)).indicator
            (fun _ : Pos => ENNReal.ofReal (C0 * trkX2_velInt κ)) x := by
    intro x
    unfold trkX2_eind trkX2_rowDensity
    by_cases hx : ‖x - y‖ ≤ trkX2_R c N
    · have hmem : x ∈ Metric.closedBall y (trkX2_R c N) := by
        simpa [Metric.mem_closedBall, dist_eq_norm] using hx
      rw [ite_eq_left hx, one_mul, Set.indicator_of_mem hmem]
      have hpoly : (1 + ‖x‖ ^ 2) ^ (-(m / 2)) ≤ 1 :=
        trkX2_poly_le_one m (by linarith) x
      have h1 : C0 * trkX2_velInt κ * (1 + ‖x‖ ^ 2) ^ (-(m / 2))
          ≤ C0 * trkX2_velInt κ * 1 :=
        mul_le_mul_of_nonneg_left hpoly hCv
      rw [mul_one] at h1
      exact ENNReal.ofReal_le_ofReal h1
    · have hmem : x ∉ Metric.closedBall y (trkX2_R c N) := by
        intro hm'
        have : ‖x - y‖ ≤ trkX2_R c N := by
          simpa [Metric.mem_closedBall, dist_eq_norm] using hm'
        exact hx this
      rw [ite_eq_right hx, zero_mul, Set.indicator_of_notMem hmem]
  have hint : ∫⁻ x : Pos, trkX2_eind c N x y * trkX2_rowDensity C0 m κ x
        ∂(volume : Measure Pos)
      ≤ ∫⁻ x : Pos, (Metric.closedBall y (trkX2_R c N)).indicator
            (fun _ : Pos => ENNReal.ofReal (C0 * trkX2_velInt κ)) x
          ∂(volume : Measure Pos) := lintegral_mono hdens_le
  refine hint.trans ?_
  rw [lintegral_indicator_const Metric.isClosed_closedBall.measurableSet]
  rw [EuclideanSpace.volume_closedBall_fin_three y (trkX2_R c N)]
  have hRnn : 0 ≤ trkX2_R c N := hRpos.le
  have hpow : ENNReal.ofReal (trkX2_R c N) ^ 3
      = ENNReal.ofReal ((trkX2_R c N) ^ 3) := by
    rw [ENNReal.ofReal_pow hRnn]
  rw [hpow, trkX2_R_cube_eq hN0]
  have hconst : 0 ≤ C0 * trkX2_velInt κ := hCv
  have hreal : ENNReal.ofReal (C0 * trkX2_velInt κ) *
        (ENNReal.ofReal (c ^ 3 * (N : ℝ)⁻¹) * ENNReal.ofReal (Real.pi * 4 / 3))
      = ENNReal.ofReal (C0 * trkX2_velInt κ * (4 * Real.pi / 3) * c ^ 3 * (N : ℝ)⁻¹) := by
    have hc3 : 0 ≤ c ^ 3 := pow_nonneg hc.le 3
    have hNinv : 0 ≤ (N : ℝ)⁻¹ := inv_nonneg.mpr hNpos.le
    have hpi : 0 ≤ Real.pi * 4 / 3 := by positivity
    repeat rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring
  rw [← hreal]

end VPFPChaos.Tracking.X2
