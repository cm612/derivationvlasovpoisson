module

public import VPFPChaos.Tracking.X2.DRowStar
public import VPFPChaos.Tracking.X2.OmegaEstimates
public import VPFPChaos.Tracking.X2.TailMoment
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# X2: deterministic and probabilistic estimates for the maximal row

This file prepares the maximal-row summand of `trkX2_D`: the pointwise real kernel
`trkX2_rowPhi`, its uniform mean bound under the spatial marginal of `initialMeasure fIn`,
and the identity of the `ℝ≥0∞` row with the `ofReal` of its real counterpart.
-/

@[expose] public section

namespace VPFPChaos.Tracking.X2

open CoulombCutoff MeasureTheory ProbabilityTheory Set Classical
open VPFPChaos.Tracking.Interface
open scoped NNReal ENNReal

/-- The real-valued row of particle `i`. -/
noncomputable def trkX2_rowReal (R : ℝ) (N : ℕ) (X : Fin N → Pos) (i : Fin N) : ℝ :=
  (N : ℝ)⁻¹ * ∑ j : Fin N, trkX2_rowPhi R (X i) (X j)

/-- A row summand casts to `ENNReal.ofReal` of its real expression. -/
lemma trkX2_rowTerm_eq_ofReal (R : ℝ) (hR : 0 ≤ R) {N : ℕ} (X : Fin N → Pos) (i j : Fin N) :
    (if R < trkX2_dist X i j then
        (ENNReal.ofReal (trkX2_dist X i j) ^ 2)⁻¹ else 0)
      = ENNReal.ofReal (trkX2_rowPhi R (X i) (X j)) := by
  unfold trkX2_dist trkX2_rowPhi
  by_cases hd0 : ‖X i - X j‖ = 0
  · have hnot : ¬ R < 0 := by linarith
    rw [hd0, ite_eq_right hnot, ite_eq_right hnot]
    simp
  · have hd : 0 < ‖X i - X j‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hd0)
    by_cases h : R < ‖X i - X j‖
    · rw [ite_eq_left h, ite_eq_left h]
      rw [← ENNReal.ofReal_pow hd.le 2, ENNReal.ofReal_inv_of_pos (pow_pos hd 2)]
    · rw [ite_eq_right h, ite_eq_right h]
      simp

/-- The `ℝ≥0∞` row is the `ofReal` of the real row. -/
lemma trkX2_row_eq_ofReal {N : ℕ} (hN : 0 < N) (R : ℝ) (hR : 0 ≤ R) (X : Fin N → Pos) (i : Fin N) :
    trkX2_row R N X i = ENNReal.ofReal (trkX2_rowReal R N X i) := by
  unfold trkX2_row trkX2_rowReal
  rw [ENNReal.ofReal_mul (by positivity : 0 ≤ (N : ℝ)⁻¹)]
  rw [ENNReal.ofReal_sum_of_nonneg (fun j _ => trkX2_rowPhi_nonneg R (X i) (X j))]
  congr 1
  · rw [ENNReal.ofReal_inv_of_pos (by exact_mod_cast hN), ENNReal.ofReal_natCast]
  · apply Finset.sum_congr rfl
    intro j _
    exact trkX2_rowTerm_eq_ofReal R hR X i j

/-- Convexity bound for the exponential of a bounded nonnegative quantity. -/
lemma trkX2_exp_bound_of_mem_Icc {t b y : ℝ} (ht : 0 ≤ t) (hb : 0 < b)
    (hy0 : 0 ≤ y) (hyb : y ≤ b) :
    Real.exp (t * y) ≤ 1 + ((Real.exp (t * b) - 1) / b) * y := by
  have hs0 : 0 ≤ y / b := div_nonneg hy0 hb.le
  have hs1 : y / b ≤ 1 := (div_le_one hb).2 hyb
  have hconv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (t * b))
    (by linarith : (0 : ℝ) ≤ 1 - y / b) hs0 (by ring : (1 - y / b) + y / b = 1)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at hconv
  have hleft : y / b * (t * b) = t * y := by
    field_simp [hb.ne']
  have hright : 1 - y / b + y / b * Real.exp (t * b)
      = 1 + ((Real.exp (t * b) - 1) / b) * y := by
    field_simp [hb.ne']
    ring
  rw [hleft, hright] at hconv
  exact hconv

/-- Pointwise exponential bound for the row kernel. -/
lemma trkX2_exp_rowPhi_le {R t : ℝ} (hR : 0 < R) (ht : 0 ≤ t) (x y : Pos) :
    Real.exp (t * trkX2_rowPhi R x y)
      ≤ 1 + ((Real.exp (t * (R ^ 2)⁻¹) - 1) * R ^ 2) * trkX2_rowPhi R x y := by
  have hb : 0 < (R ^ 2)⁻¹ := inv_pos.mpr (pow_pos hR 2)
  have hyb : trkX2_rowPhi R x y ≤ (R ^ 2)⁻¹ := by
    unfold trkX2_rowPhi
    split_ifs with h
    · exact inv_anti₀ (pow_pos hR 2) (pow_le_pow_left₀ hR.le h.le 2)
    · positivity
  have h := trkX2_exp_bound_of_mem_Icc (t := t) (b := (R ^ 2)⁻¹) (y := trkX2_rowPhi R x y)
    ht hb (trkX2_rowPhi_nonneg R x y) hyb
  have hcoef : (Real.exp (t * (R ^ 2)⁻¹) - 1) / (R ^ 2)⁻¹
      = (Real.exp (t * (R ^ 2)⁻¹) - 1) * R ^ 2 := by
    rw [div_inv_eq_mul]
  rwa [hcoef] at h

/-- **Exponential moment of one row factor.** -/
theorem trkX2_row_center_mgf_le {fIn : Phase → ℝ} {C0 m κ : ℝ}
    (hmass : ∫⁻ z : Phase, ENNReal.ofReal (fIn z) = 1)
    (hfm : Measurable fIn) (hnn : ∀ z : Phase, 0 ≤ fIn z)
    (hC0 : 0 < C0) (hm : 3 < m) (hκ : 0 < κ)
    (hbound : ∀ z : Phase,
      fIn z ≤ C0 * (1 + ‖z.1‖ ^ 2) ^ (-(m / 2)) * Real.exp (-(κ * ‖z.2‖ ^ 2)))
    {R t : ℝ} (hR : 0 < R) (ht : 0 ≤ t) (x : Pos) :
    ∫⁻ y : Pos, ENNReal.ofReal (Real.exp (t * trkX2_rowPhi R x y))
        ∂(marginalX (initialMeasure fIn))
      ≤ ENNReal.ofReal (Real.exp
          (((Real.exp (t * (R ^ 2)⁻¹) - 1) * R ^ 2) * trkX2_rowMeanConst C0 m κ)) := by
  classical
  haveI hμprob : IsProbabilityMeasure (initialMeasure fIn) :=
    trkX2_initialMeasure_isProb fIn hmass
  haveI hνprob : IsProbabilityMeasure (marginalX (initialMeasure fIn)) :=
    (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).2 hμprob
  set c : ℝ := (Real.exp (t * (R ^ 2)⁻¹) - 1) * R ^ 2 with hc
  have hc0 : 0 ≤ c := by
    rw [hc]
    have htR : 0 ≤ t * (R ^ 2)⁻¹ := mul_nonneg ht (inv_pos.mpr (pow_pos hR 2)).le
    have hexp1 : 1 ≤ Real.exp (t * (R ^ 2)⁻¹) := Real.one_le_exp htR
    exact mul_nonneg (by linarith) (sq_nonneg R)
  have hmean := trkX2_rowPhi_mean_le hfm hnn hC0 hm hκ hbound R x
  have hgmeas : Measurable fun y : Pos => ENNReal.ofReal (trkX2_rowPhi R x y) := by
    unfold trkX2_rowPhi
    refine ENNReal.measurable_ofReal.comp ?_
    refine Measurable.ite ?_ ?_ measurable_const
    · exact measurableSet_lt measurable_const (by fun_prop : Measurable fun y : Pos => ‖x - y‖)
    · fun_prop
  have hpt : ∀ y : Pos,
      ENNReal.ofReal (Real.exp (t * trkX2_rowPhi R x y))
        ≤ 1 + ENNReal.ofReal c * ENNReal.ofReal (trkX2_rowPhi R x y) := by
    intro y
    have hb := trkX2_exp_rowPhi_le (R := R) (t := t) hR ht x y
    have h0 : 0 ≤ c * trkX2_rowPhi R x y := mul_nonneg hc0 (trkX2_rowPhi_nonneg R x y)
    calc ENNReal.ofReal (Real.exp (t * trkX2_rowPhi R x y))
        ≤ ENNReal.ofReal (1 + c * trkX2_rowPhi R x y) := ENNReal.ofReal_le_ofReal hb
      _ = ENNReal.ofReal 1 + ENNReal.ofReal (c * trkX2_rowPhi R x y) :=
            ENNReal.ofReal_add zero_le_one h0
      _ = 1 + ENNReal.ofReal c * ENNReal.ofReal (trkX2_rowPhi R x y) := by
            rw [ENNReal.ofReal_one]
            congr 1
            rw [ENNReal.ofReal_mul hc0]
  have hint : ∫⁻ y : Pos, ENNReal.ofReal (Real.exp (t * trkX2_rowPhi R x y))
        ∂(marginalX (initialMeasure fIn))
      ≤ ∫⁻ y : Pos, (1 + ENNReal.ofReal c * ENNReal.ofReal (trkX2_rowPhi R x y))
          ∂(marginalX (initialMeasure fIn)) := lintegral_mono hpt
  have hconst : ∫⁻ y : Pos, (1 + ENNReal.ofReal c * ENNReal.ofReal (trkX2_rowPhi R x y))
        ∂(marginalX (initialMeasure fIn))
      = 1 + ENNReal.ofReal c *
          ∫⁻ y : Pos, ENNReal.ofReal (trkX2_rowPhi R x y) ∂(marginalX (initialMeasure fIn)) := by
    rw [lintegral_add_left measurable_const _]
    rw [show ∫⁻ _y : Pos, (1 : ℝ≥0∞) ∂(marginalX (initialMeasure fIn)) = 1 from by
      rw [lintegral_const]
      simp]
    rw [lintegral_const_mul'' (ENNReal.ofReal c) hgmeas.aemeasurable]
  refine hint.trans ?_
  rw [hconst]
  calc (1 : ℝ≥0∞) + ENNReal.ofReal c *
        ∫⁻ y : Pos, ENNReal.ofReal (trkX2_rowPhi R x y) ∂(marginalX (initialMeasure fIn))
      ≤ 1 + ENNReal.ofReal c * ENNReal.ofReal (trkX2_rowMeanConst C0 m κ) := by
        exact add_le_add le_rfl (mul_le_mul_right hmean _)
    _ = ENNReal.ofReal (1 + c * trkX2_rowMeanConst C0 m κ) := by
        rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_mul hc0,
          ← ENNReal.ofReal_add zero_le_one (mul_nonneg hc0 (trkX2_rowMeanConst_nonneg hC0.le))]
    _ ≤ ENNReal.ofReal (Real.exp (c * trkX2_rowMeanConst C0 m κ)) := by
        apply ENNReal.ofReal_le_ofReal
        have hz : 0 ≤ c * trkX2_rowMeanConst C0 m κ :=
          mul_nonneg hc0 (trkX2_rowMeanConst_nonneg hC0.le)
        linarith [Real.add_one_le_exp (c * trkX2_rowMeanConst C0 m κ)]
/-- **Exponential moment of the full row sum** under the product of spatial marginals. -/
theorem trkX2_row_sum_mgf_le {fIn : Phase → ℝ} {C0 m κ : ℝ}
    (hmass : ∫⁻ z : Phase, ENNReal.ofReal (fIn z) = 1)
    (hfm : Measurable fIn) (hnn : ∀ z : Phase, 0 ≤ fIn z)
    (hC0 : 0 < C0) (hm : 3 < m) (hκ : 0 < κ)
    (hbound : ∀ z : Phase,
      fIn z ≤ C0 * (1 + ‖z.1‖ ^ 2) ^ (-(m / 2)) * Real.exp (-(κ * ‖z.2‖ ^ 2)))
    {R t : ℝ} (hR : 0 < R) (ht : 0 ≤ t) {n : ℕ} (i : Fin (n + 1)) :
    ∫⁻ X : Fin (n + 1) → Pos,
        ENNReal.ofReal (Real.exp (t * ∑ j : Fin (n + 1), trkX2_rowPhi R (X i) (X j)))
        ∂(Measure.pi fun _ : Fin (n + 1) => marginalX (initialMeasure fIn))
      ≤ ENNReal.ofReal (Real.exp
          ((n : ℝ) * (((Real.exp (t * (R ^ 2)⁻¹) - 1) * R ^ 2) *
            trkX2_rowMeanConst C0 m κ))) := by
  classical
  set ν : Measure Pos := marginalX (initialMeasure fIn) with hν
  haveI hμprob : IsProbabilityMeasure (initialMeasure fIn) :=
    trkX2_initialMeasure_isProb fIn hmass
  haveI hνprob : IsProbabilityMeasure ν := by
    rw [hν]
    exact (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).2 hμprob
  set c : ℝ := (Real.exp (t * (R ^ 2)⁻¹) - 1) * R ^ 2 with hc
  set K : ℝ := trkX2_rowMeanConst C0 m κ with hK
  set B : ℝ≥0∞ := ENNReal.ofReal (Real.exp (c * K)) with hBdef
  let g : Pos → Pos → ℝ≥0∞ := fun x y =>
    ENNReal.ofReal (Real.exp (t * trkX2_rowPhi R x y))
  have hg : Measurable fun p : Pos × Pos => g p.1 p.2 := by
    unfold g trkX2_rowPhi
    refine ENNReal.measurable_ofReal.comp ?_
    refine Real.continuous_exp.measurable.comp ?_
    refine measurable_const.mul ?_
    refine Measurable.ite ?_ ?_ measurable_const
    · exact measurableSet_lt measurable_const (by fun_prop : Measurable fun p : Pos × Pos => ‖p.1 - p.2‖)
    · fun_prop
  have hB : ∀ x : Pos, ∫⁻ y : Pos, g x y ∂ν ≤ B := by
    intro x
    rw [hν, hBdef, hK, hc]
    exact trkX2_row_center_mgf_le hmass hfm hnn hC0 hm hκ hbound hR ht x
  have hstar := trkX2_star_integral_le (ν := ν) g hg hB i
  have hEq : (fun X : Fin (n + 1) → Pos =>
        ENNReal.ofReal (Real.exp (t * ∑ j : Fin (n + 1), trkX2_rowPhi R (X i) (X j))))
      = fun X : Fin (n + 1) → Pos =>
          ∏ j : Fin n, g (X i) (X (i.succAbove j)) := by
    funext X
    rw [Fin.sum_univ_succAbove (fun j : Fin (n + 1) => trkX2_rowPhi R (X i) (X j)) i,
      trkX2_rowPhi_zero_self, zero_add]
    simp only [g]
    rw [← ENNReal.ofReal_prod_of_nonneg (fun j _ => (Real.exp_pos _).le)]
    congr 1
    rw [Finset.mul_sum, Real.exp_sum]
  rw [hEq]
  refine hstar.trans ?_
  rw [hBdef]
  have hexp : B ^ n = ENNReal.ofReal (Real.exp (c * K)) ^ n := rfl
  rw [hexp, ← ENNReal.ofReal_pow (Real.exp_pos _).le n, ← Real.exp_nat_mul]


end VPFPChaos.Tracking.X2
