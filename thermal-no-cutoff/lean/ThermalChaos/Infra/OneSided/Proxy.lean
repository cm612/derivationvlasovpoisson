module
public import ThermalChaos.Infra.OneSided.Expectation
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Algebra.QuadraticDiscriminant
public import Mathlib.Analysis.Calculus.FDeriv.Measurable

@[expose] public section
namespace ThermalChaos.OneSidedProofs
open ThermalChaos MeasureTheory Set
open scoped ENNReal

universe u

/-- OE helper: `psi` is differentiable. -/
theorem oe_psi_differentiable : Differentiable ℝ psi :=
  oa_psi_smooth_convex.2.1.differentiable (by simp)

/-- OE helper: `|psi'| ≤ 1`. -/
theorem oe_deriv_abs_le (x : ℝ) : |deriv psi x| ≤ 1 := by
  rw [oa_psi_smooth_convex.2.2 x, abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]
  have hpos : 0 < Real.sqrt (1 + x ^ 2) := Real.sqrt_pos.mpr (by positivity)
  rw [div_le_one hpos]
  exact Real.abs_le_sqrt (by nlinarith [sq_abs x])

/-- OE helper: `psi'` is measurable. -/
theorem oe_deriv_measurable : Measurable (deriv psi) :=
  measurable_deriv psi

/-- OE1. Convexity step: `psi u − psi w ≤ |deriv psi u| · |u − w|` (mean value theorem and monotonicity of `psi'`). -/
theorem oe_convex_diff (u w : ℝ) : psi u - psi w ≤ |deriv psi u| * |u - w| := by
  have hmono : MonotoneOn (deriv psi) univ :=
    oa_psi_smooth_convex.1.monotoneOn_deriv (fun x _ => oe_psi_differentiable x)
  have hcont : Continuous psi := oa_psi_smooth_convex.2.1.continuous
  rcases lt_trichotomy w u with hwu | rfl | hwu
  · obtain ⟨c, hc, hdc⟩ := exists_hasDerivAt_eq_slope psi (deriv psi) hwu hcont.continuousOn
      (fun x _ => (oe_psi_differentiable x).hasDerivAt)
    have hsub : psi u - psi w = deriv psi c * (u - w) := by
      rw [hdc, div_mul_cancel₀ _ (sub_ne_zero.mpr hwu.ne')]
    have hcu : deriv psi c ≤ deriv psi u := hmono (mem_univ c) (mem_univ u) hc.2.le
    have hpos : (0:ℝ) < u - w := by linarith
    rw [hsub, abs_of_pos hpos]
    nlinarith [le_abs_self (deriv psi u), mul_nonneg (by linarith [le_abs_self (deriv psi u)] : (0:ℝ) ≤ |deriv psi u| - deriv psi c) hpos.le]
  · simp
  · obtain ⟨c, hc, hdc⟩ := exists_hasDerivAt_eq_slope psi (deriv psi) hwu hcont.continuousOn
      (fun x _ => (oe_psi_differentiable x).hasDerivAt)
    have hne : w - u ≠ 0 := sub_ne_zero.mpr hwu.ne'
    have hsub : psi u - psi w = deriv psi c * (u - w) := by
      have e : u - w = -(w - u) := by ring
      rw [hdc, e, mul_neg, div_mul_cancel₀ _ hne]; ring
    have hcu : deriv psi u ≤ deriv psi c := hmono (mem_univ u) (mem_univ c) hc.1.le
    have hneg : u - w ≤ 0 := by linarith
    have hwpos : (0:ℝ) < w - u := by linarith
    have h1 : deriv psi c * (u - w) ≤ deriv psi u * (u - w) := mul_le_mul_of_nonpos_right hcu hneg
    rw [hsub, abs_sub_comm, abs_of_pos hwpos]
    nlinarith [neg_le_abs (deriv psi u), mul_nonneg (by linarith [neg_le_abs (deriv psi u)] : (0:ℝ) ≤ |deriv psi u| + deriv psi u) hwpos.le]

/-- OE2. Centred difference: `|c(x,y) − c(y',y)| ≤ h(x,y) + h(y',y) + 2b`. -/
theorem oe_centered_diff {α : Type u} [MeasurableSpace α] (ν : Measure α) (h : α → α → ℝ) (b v : ℝ) [IsProbabilityMeasure ν]
    (hh : KernelData ν h b v) (x y' y : α) :
    |centered ν h x y - centered ν h y' y| ≤ h x y + h y' y + 2 * b := by
  have hx := oa_rowMean_bounds ν h b v hh x
  have hy := oa_rowMean_bounds ν h b v hh y'
  have h1 := hh.nonneg x y
  have h2 := hh.nonneg y' y
  unfold centered
  rw [abs_le]
  constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]

/-- OE3. Reverse centring: `2|lam| q Σ_{i<m} h(X_i,y) ≤ |zStep X m y| + 4|lam| b`. -/
theorem oe_reverse_centering {α : Type u} [MeasurableSpace α] (ν : Measure α) [IsProbabilityMeasure ν] (h : α → α → ℝ) (b v : ℝ)
    (hh : KernelData ν h b v) (N n : ℕ) (hN : 1 ≤ N) (hn : n ≤ N) (lam : ℝ) (X : Fin n → α) (m : Fin n) (y : α) :
    2 * |lam| * q N * ∑ i ∈ Finset.Iio m, h (X i) y ≤ |zStep ν h N lam X m y| + 4 * |lam| * b := by
  set M := ∫ z, rowMean ν h z ∂ν with hM
  have hM0 : 0 ≤ M := integral_nonneg (fun z => (oa_rowMean_bounds ν h b v hh z).1)
  have hq0 : 0 ≤ q N := by unfold q; positivity
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hqm : q N * ((m : ℕ) : ℝ) ≤ 1 := by
    unfold q
    rw [inv_mul_eq_div, div_le_one hNpos]
    have hmN : (m : ℕ) ≤ N := le_of_lt (lt_of_lt_of_le m.isLt hn)
    exact_mod_cast hmN
  have hterm : ∀ i ∈ Finset.Iio m, h (X i) y
      = centered ν h (X i) y + (rowMean ν h (X i) + rowMean ν h y - M) := by
    intro i _
    unfold centered
    rw [← hM]
    ring
  have he : ∑ i ∈ Finset.Iio m, (rowMean ν h (X i) + rowMean ν h y - M) ≤ ((m : ℕ) : ℝ) * (2 * b) := by
    calc ∑ i ∈ Finset.Iio m, (rowMean ν h (X i) + rowMean ν h y - M)
        ≤ ∑ _i ∈ Finset.Iio m, (2 * b) := by
          apply Finset.sum_le_sum
          intro i _
          linarith [(oa_rowMean_bounds ν h b v hh (X i)).2, (oa_rowMean_bounds ν h b v hh y).2]
      _ = ((m : ℕ) : ℝ) * (2 * b) := by
          rw [Finset.sum_const, Fin.card_Iio, nsmul_eq_mul]
  have hz : 2 * |lam| * q N * ∑ i ∈ Finset.Iio m, centered ν h (X i) y ≤ |zStep ν h N lam X m y| := by
    have habs : |zStep ν h N lam X m y| = 2 * |lam| * q N * |∑ i ∈ Finset.Iio m, centered ν h (X i) y| := by
      unfold zStep
      rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hq0, abs_of_pos (by norm_num : (0:ℝ) < 2)]
    rw [habs]
    exact mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity)
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, mul_add]
  have hA : 2 * |lam| * q N * ∑ i ∈ Finset.Iio m, (rowMean ν h (X i) + rowMean ν h y - M)
      ≤ 2 * |lam| * q N * (((m : ℕ) : ℝ) * (2 * b)) :=
    mul_le_mul_of_nonneg_left he (by positivity)
  have hB : 2 * |lam| * q N * (((m : ℕ) : ℝ) * (2 * b)) = 4 * |lam| * b * (q N * ((m : ℕ) : ℝ)) := by ring
  have hC : 4 * |lam| * b * (q N * ((m : ℕ) : ℝ)) ≤ 4 * |lam| * b :=
    mul_le_of_le_one_right (by have := hh.b_nonneg; positivity) hqm
  linarith

/-- OE helper: `y ↦ h x y` is measurable. -/
theorem oe_row_meas {α : Type u} [MeasurableSpace α] (ν : Measure α) [IsProbabilityMeasure ν] (h : α → α → ℝ) (b v : ℝ)
    (hh : KernelData ν h b v) (x : α) : Measurable (fun y => h x y) :=
  hh.measurable.comp (measurable_const.prodMk measurable_id)

/-- OE helper: `y ↦ zStep X m y` is measurable. -/
theorem oe_zmeas {α : Type u} [MeasurableSpace α] (ν : Measure α) [IsProbabilityMeasure ν] (h : α → α → ℝ) (b v : ℝ)
    (hh : KernelData ν h b v) (N n : ℕ) (lam : ℝ) (X : Fin n → α) (m : Fin n) :
    Measurable (fun y => zStep ν h N lam X m y) :=
  ((oc_zStep ν h b v hh N n lam).1 m).comp (measurable_const.prodMk measurable_id)

/-- OE helper: `y ↦ psi (zStep X m y)` is integrable. -/
theorem oe_psi_int {α : Type u} [MeasurableSpace α] (ν : Measure α) [IsProbabilityMeasure ν] (h : α → α → ℝ) (b v : ℝ)
    (hh : KernelData ν h b v) (N n : ℕ) (lam : ℝ) (X : Fin n → α) (m : Fin n) :
    Integrable (fun y => psi (zStep ν h N lam X m y)) ν :=
  Integrable.mono' ((oc_zStep ν h b v hh N n lam).2.1 m X).1.abs
    ((oa_psi_smooth_convex.2.1.continuous.measurable.comp (oe_zmeas ν h b v hh N n lam X m)).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun y => by
      rw [Real.norm_eq_abs, abs_of_nonneg (oa_psi_basic _).1]
      exact (oa_psi_basic _).2.1)

/-- OE helper: `y ↦ zStep X m y − zStep X' m y` is integrable. -/
theorem oe_zdiff_int {α : Type u} [MeasurableSpace α] (ν : Measure α) [IsProbabilityMeasure ν] (h : α → α → ℝ) (b v : ℝ)
    (hh : KernelData ν h b v) (N n : ℕ) (lam : ℝ) (X X' : Fin n → α) (m : Fin n) :
    Integrable (fun y => zStep ν h N lam X m y - zStep ν h N lam X' m y) ν :=
  ((oc_zStep ν h b v hh N n lam).2.1 m X).1.sub ((oc_zStep ν h b v hh N n lam).2.1 m X').1

/-- OE helper: a bounded measurable factor times an integrable function is integrable. -/
theorem oe_bdd_mul {α : Type u} [MeasurableSpace α] (ν : Measure α) [IsProbabilityMeasure ν] (f g : α → ℝ)
    (hf : Measurable f) (hfb : ∀ y, |f y| ≤ 1) (hg : Integrable g ν) :
    Integrable (fun y => f y * g y) ν :=
  Integrable.mono' hg.abs (hf.aestronglyMeasurable.mul hg.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun y => by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) (hfb y))

/-- OE helper: Cauchy-Schwarz for a weighted family of bounded functions (quadratic discriminant). -/
theorem oe_cauchy_int {α : Type u} [MeasurableSpace α] {ι : Type*} (ν : Measure α) [IsProbabilityMeasure ν]
    (s : Finset ι) (f : ι → α → ℝ) (W : α → ℝ) (hW : Integrable W ν) (hW0 : ∀ y, 0 ≤ W y)
    (hWm : Measurable W) (hf : ∀ j, Measurable (f j)) (hfb : ∀ j y, |f j y| ≤ 1) :
    (∑ j ∈ s, ∫ y, |f j y| * W y ∂ν) ^ 2 ≤
      (∑ j ∈ s, ∫ y, (f j y) ^ 2 * W y ∂ν) * ∑ j ∈ s, ∫ y, W y ∂ν := by
  have hi1 : ∀ j, Integrable (fun y => (f j y) ^ 2 * W y) ν := fun j => by
    refine Integrable.mono' hW (((hf j).pow_const 2).mul hWm).aestronglyMeasurable
      (Filter.Eventually.of_forall fun y => ?_)
    have hsq : (f j y) ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one _).mpr (hfb j y)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (hW0 y))]
    exact mul_le_of_le_one_left (hW0 y) hsq
  have hi2 : ∀ j, Integrable (fun y => |f j y| * W y) ν := fun j =>
    oe_bdd_mul ν (fun y => |f j y|) W (continuous_abs.measurable.comp (hf j)) (fun y => by rw [abs_abs]; exact hfb j y) hW
  have hquad : ∀ x : ℝ, 0 ≤ x * x * (∑ j ∈ s, ∫ y, (f j y) ^ 2 * W y ∂ν)
      - 2 * x * (∑ j ∈ s, ∫ y, |f j y| * W y ∂ν) + ∑ j ∈ s, ∫ y, W y ∂ν := by
    intro x
    have per : ∀ j, ∫ y, (x * |f j y| - 1) ^ 2 * W y ∂ν
        = x * x * (∫ y, (f j y) ^ 2 * W y ∂ν) - 2 * x * (∫ y, |f j y| * W y ∂ν) + ∫ y, W y ∂ν := by
      intro j
      have e : (fun y => (x * |f j y| - 1) ^ 2 * W y)
          = fun y => x * x * ((f j y) ^ 2 * W y) - 2 * x * (|f j y| * W y) + W y := by
        funext y
        have hsa : (f j y) ^ 2 = |f j y| ^ 2 := (sq_abs _).symm
        rw [hsa]
        ring
      have i1 : Integrable (fun y => x * x * ((f j y) ^ 2 * W y)) ν := (hi1 j).const_mul (x * x)
      have i2 : Integrable (fun y => 2 * x * (|f j y| * W y)) ν := (hi2 j).const_mul (2 * x)
      have i12 : Integrable (fun y => x * x * ((f j y) ^ 2 * W y) - 2 * x * (|f j y| * W y)) ν := i1.sub i2
      rw [e, integral_add i12 hW, integral_sub i1 i2, integral_const_mul, integral_const_mul]
    have h0 : 0 ≤ ∑ j ∈ s, ∫ y, (x * |f j y| - 1) ^ 2 * W y ∂ν :=
      Finset.sum_nonneg (fun j _ => integral_nonneg (fun y => mul_nonneg (sq_nonneg _) (hW0 y)))
    have heq : ∑ j ∈ s, ∫ y, (x * |f j y| - 1) ^ 2 * W y ∂ν
        = x * x * (∑ j ∈ s, ∫ y, (f j y) ^ 2 * W y ∂ν) - 2 * x * (∑ j ∈ s, ∫ y, |f j y| * W y ∂ν)
          + ∑ j ∈ s, ∫ y, W y ∂ν := by
      rw [Finset.sum_congr rfl (fun j _ => per j), Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, ← Finset.mul_sum]
    linarith
  have hd := discrim_le_zero (a := ∑ j ∈ s, ∫ y, (f j y) ^ 2 * W y ∂ν)
    (b := -2 * ∑ j ∈ s, ∫ y, |f j y| * W y ∂ν) (c := ∑ j ∈ s, ∫ y, W y ∂ν)
    (fun x => by
      have h1 := hquad x
      ring_nf at h1 ⊢
      linarith)
  unfold discrim at hd
  nlinarith [hd]

/-- OE helper: `zStep` at `m ≤ i` does not see the replaced coordinate `i`. -/
theorem oe_zstep_update {α : Type u} [MeasurableSpace α] (ν : Measure α) [IsProbabilityMeasure ν] (h : α → α → ℝ) (b v : ℝ)
    (hh : KernelData ν h b v) (N n : ℕ) (lam : ℝ) (X : Fin n → α) (i : Fin n) (y' : α) (m : Fin n) (hmi : m ≤ i) :
    zStep ν h N lam (Function.update X i y') m = zStep ν h N lam X m :=
  ((oc_zStep ν h b v hh N n lam).2.2 m X (Function.update X i y')
    (fun j hj => (Function.update_of_ne (ne_of_lt (lt_of_lt_of_le hj hmi)) y' X).symm)).symm

/-- OE helper: the difference of `zStep` for `m > i` after replacing `X i` by `y'`. -/
theorem oe_zstep_diff {α : Type u} [MeasurableSpace α] (ν : Measure α) (h : α → α → ℝ) (N : ℕ) (lam : ℝ) {n : ℕ}
    (X : Fin n → α) (i : Fin n) (y' : α) (m : Fin n) (him : i < m) (y : α) :
    zStep ν h N lam X m y - zStep ν h N lam (Function.update X i y') m y
      = 2 * lam * q N * (centered ν h (X i) y - centered ν h y' y) := by
  have hi : i ∈ Finset.Iio m := Finset.mem_Iio.mpr him
  have e1 : centered ν h (X i) y + ∑ j ∈ (Finset.Iio m).erase i, centered ν h (X j) y
      = ∑ j ∈ Finset.Iio m, centered ν h (X j) y :=
    Finset.add_sum_erase (Finset.Iio m) (fun j => centered ν h (X j) y) hi
  have e2 : centered ν h y' y + ∑ j ∈ (Finset.Iio m).erase i, centered ν h (Function.update X i y' j) y
      = ∑ j ∈ Finset.Iio m, centered ν h (Function.update X i y' j) y := by
    have := Finset.add_sum_erase (Finset.Iio m) (fun j => centered ν h (Function.update X i y' j) y) hi
    simp only [Function.update_self] at this
    exact this
  have e3 : ∑ j ∈ (Finset.Iio m).erase i, centered ν h (Function.update X i y' j) y
      = ∑ j ∈ (Finset.Iio m).erase i, centered ν h (X j) y := by
    apply Finset.sum_congr rfl
    intro j hj
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  unfold zStep
  linear_combination (2 * lam * q N) * (-e1 + e2 - e3)

/-- OE helper: pointwise bound `|z_m − z'_m| ≤ 2|lam| q (h(X_i,y) + h(y',y) + 2b)` for `m > i`. -/
theorem oe_zstep_diff_abs {α : Type u} [MeasurableSpace α] (ν : Measure α) [IsProbabilityMeasure ν] (h : α → α → ℝ) (b v : ℝ)
    (hh : KernelData ν h b v) (N n : ℕ) (lam : ℝ) (X : Fin n → α) (i : Fin n) (y' : α) (m : Fin n) (him : i < m) (y : α) :
    |zStep ν h N lam X m y - zStep ν h N lam (Function.update X i y') m y|
      ≤ 2 * |lam| * q N * (h (X i) y + h y' y + 2 * b) := by
  have hq0 : 0 ≤ q N := by unfold q; positivity
  rw [oe_zstep_diff ν h N lam X i y' m him y]
  have hc : |2 * lam * q N * (centered ν h (X i) y - centered ν h y' y)|
      = 2 * |lam| * q N * |centered ν h (X i) y - centered ν h y' y| := by
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hq0, abs_of_pos (by norm_num : (0:ℝ) < 2)]
  rw [hc]
  exact mul_le_mul_of_nonneg_left (oe_centered_diff ν h b v hh (X i) y' y)
    (mul_nonneg (mul_nonneg (by norm_num) (abs_nonneg _)) hq0)

/-- OE helper: the remainder difference is bounded by the sum over `m > i` of `∫ |ψ'(z_m)| |z_m − z'_m|`. -/
theorem oe_F_diff_le {α : Type u} [MeasurableSpace α] (ν : Measure α) [IsProbabilityMeasure ν] (h : α → α → ℝ) (b v : ℝ)
    (hh : KernelData ν h b v) (N n : ℕ) (lam : ℝ) (X : Fin n → α) (i : Fin n) (y' : α) :
    remainder ν h N lam X - remainder ν h N lam (Function.update X i y')
      ≤ ∑ m ∈ Finset.Ioi i, ∫ y, |deriv psi (zStep ν h N lam X m y)|
          * |zStep ν h N lam X m y - zStep ν h N lam (Function.update X i y') m y| ∂ν := by
  have hzero : ∀ m : Fin n, m ∉ Finset.Ioi i →
      ∫ y, (psi (zStep ν h N lam X m y) - psi (zStep ν h N lam (Function.update X i y') m y)) ∂ν = 0 := by
    intro m hm
    have hmi : m ≤ i := not_lt.mp (fun h' => hm (Finset.mem_Ioi.mpr h'))
    rw [oe_zstep_update ν h b v hh N n lam X i y' m hmi]
    simp
  have hsplit : remainder ν h N lam X - remainder ν h N lam (Function.update X i y')
      = ∑ m : Fin n, ∫ y, (psi (zStep ν h N lam X m y) - psi (zStep ν h N lam (Function.update X i y') m y)) ∂ν := by
    unfold remainder
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro m _
    rw [integral_sub (oe_psi_int ν h b v hh N n lam X m)
      (oe_psi_int ν h b v hh N n lam (Function.update X i y') m)]
  rw [hsplit]
  calc ∑ m : Fin n, ∫ y, (psi (zStep ν h N lam X m y) - psi (zStep ν h N lam (Function.update X i y') m y)) ∂ν
      = ∑ m ∈ Finset.Ioi i, ∫ y, (psi (zStep ν h N lam X m y) - psi (zStep ν h N lam (Function.update X i y') m y)) ∂ν :=
        (Finset.sum_subset (Finset.subset_univ _) (fun m _ hm => hzero m hm)).symm
    _ ≤ ∑ m ∈ Finset.Ioi i, ∫ y, |deriv psi (zStep ν h N lam X m y)|
          * |zStep ν h N lam X m y - zStep ν h N lam (Function.update X i y') m y| ∂ν := by
        apply Finset.sum_le_sum
        intro m _
        have hI1 := (oe_psi_int ν h b v hh N n lam X m).sub (oe_psi_int ν h b v hh N n lam (Function.update X i y') m)
        have hI2 : Integrable (fun y => |deriv psi (zStep ν h N lam X m y)|
            * |zStep ν h N lam X m y - zStep ν h N lam (Function.update X i y') m y|) ν :=
          oe_bdd_mul ν (fun y => |deriv psi (zStep ν h N lam X m y)|)
            (fun y => |zStep ν h N lam X m y - zStep ν h N lam (Function.update X i y') m y|)
            (continuous_abs.measurable.comp ((oe_deriv_measurable.comp (oe_zmeas ν h b v hh N n lam X m))))
            (fun y => by simp only [abs_abs]; exact oe_deriv_abs_le _)
            (oe_zdiff_int ν h b v hh N n lam X (Function.update X i y') m).abs
        have hpt : ∀ y, psi (zStep ν h N lam X m y) - psi (zStep ν h N lam (Function.update X i y') m y)
            ≤ |deriv psi (zStep ν h N lam X m y)|
              * |zStep ν h N lam X m y - zStep ν h N lam (Function.update X i y') m y| :=
          fun y => oe_convex_diff _ _
        exact integral_mono hI1 hI2 hpt

/-- OE4 [R]. One replacement: `(F X − F (update X i y'))_+² ≤ 8|lam| b · Σ_{m>i} ∫ |ψ'(z_m(y))|² w dν(y)`,
`w = 2|lam| q (h(X_i,y) + h(y',y) + 2b)`. Cauchy-Schwarz (discriminant) with `∫ w ≤ 8|lam| b q n ≤ 8|lam| b`. -/
theorem oe_one_replacement {α : Type u} [MeasurableSpace α] (ν : Measure α) [IsProbabilityMeasure ν] (h : α → α → ℝ) (b v : ℝ)
    (hh : KernelData ν h b v) (N n : ℕ) (hN : 1 ≤ N) (hn : n ≤ N) (lam : ℝ) (X : Fin n → α) (i : Fin n) (y' : α) :
    (max (remainder ν h N lam X - remainder ν h N lam (Function.update X i y')) 0) ^ 2 ≤
      8 * |lam| * b * ∑ m ∈ Finset.Ioi i, ∫ y, (deriv psi (zStep ν h N lam X m y)) ^ 2 *
        (2 * |lam| * q N * (h (X i) y + h y' y + 2 * b)) ∂ν := by
  have hq0 : 0 ≤ q N := by unfold q; positivity
  have hb0 := hh.b_nonneg
  have hnq : (n : ℝ) * q N ≤ 1 := by
    have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    unfold q
    rw [← div_eq_mul_inv, div_le_one hNpos]
    exact_mod_cast hn
  have hWi : Integrable (fun y => 2 * |lam| * q N * (h (X i) y + h y' y + 2 * b)) ν :=
    (((hh.rowInt (X i)).add (hh.rowInt y')).add (integrable_const (2 * b))).const_mul _
  have hWm : Measurable (fun y => 2 * |lam| * q N * (h (X i) y + h y' y + 2 * b)) :=
    (((oe_row_meas ν h b v hh (X i)).add (oe_row_meas ν h b v hh y')).add measurable_const).const_mul _
  have hW0 : ∀ y, 0 ≤ 2 * |lam| * q N * (h (X i) y + h y' y + 2 * b) := fun y =>
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (abs_nonneg lam)) hq0)
      (by linarith [hh.nonneg (X i) y, hh.nonneg y' y])
  -- Step A: the positive part is bounded by the sum of `∫ |ψ'| w`
  have hA : max (remainder ν h N lam X - remainder ν h N lam (Function.update X i y')) 0
      ≤ ∑ m ∈ Finset.Ioi i, ∫ y, |deriv psi (zStep ν h N lam X m y)|
          * (2 * |lam| * q N * (h (X i) y + h y' y + 2 * b)) ∂ν := by
    apply max_le
    · refine le_trans (oe_F_diff_le ν h b v hh N n lam X i y') (Finset.sum_le_sum (fun m hm => ?_))
      have him : i < m := Finset.mem_Ioi.mp hm
      have hI1 : Integrable (fun y => |deriv psi (zStep ν h N lam X m y)|
          * |zStep ν h N lam X m y - zStep ν h N lam (Function.update X i y') m y|) ν :=
        oe_bdd_mul ν (fun y => |deriv psi (zStep ν h N lam X m y)|)
          (fun y => |zStep ν h N lam X m y - zStep ν h N lam (Function.update X i y') m y|)
          (continuous_abs.measurable.comp (oe_deriv_measurable.comp (oe_zmeas ν h b v hh N n lam X m)))
          (fun y => by simp only [abs_abs]; exact oe_deriv_abs_le _)
          (oe_zdiff_int ν h b v hh N n lam X (Function.update X i y') m).abs
      have hI2 : Integrable (fun y => |deriv psi (zStep ν h N lam X m y)|
          * (2 * |lam| * q N * (h (X i) y + h y' y + 2 * b))) ν :=
        oe_bdd_mul ν (fun y => |deriv psi (zStep ν h N lam X m y)|)
          (fun y => 2 * |lam| * q N * (h (X i) y + h y' y + 2 * b))
          (continuous_abs.measurable.comp (oe_deriv_measurable.comp (oe_zmeas ν h b v hh N n lam X m)))
          (fun y => by simp only [abs_abs]; exact oe_deriv_abs_le _) hWi
      have hpt : ∀ y, |deriv psi (zStep ν h N lam X m y)|
            * |zStep ν h N lam X m y - zStep ν h N lam (Function.update X i y') m y|
          ≤ |deriv psi (zStep ν h N lam X m y)|
            * (2 * |lam| * q N * (h (X i) y + h y' y + 2 * b)) :=
        fun y => mul_le_mul_of_nonneg_left (oe_zstep_diff_abs ν h b v hh N n lam X i y' m him y) (abs_nonneg _)
      exact integral_mono hI1 hI2 hpt
    · exact Finset.sum_nonneg (fun m _ => integral_nonneg (fun y => mul_nonneg (abs_nonneg _) (hW0 y)))
  -- Step B: Cauchy-Schwarz
  have hCS : (∑ m ∈ Finset.Ioi i, ∫ y, |deriv psi (zStep ν h N lam X m y)|
          * (2 * |lam| * q N * (h (X i) y + h y' y + 2 * b)) ∂ν) ^ 2
      ≤ (∑ m ∈ Finset.Ioi i, ∫ y, (deriv psi (zStep ν h N lam X m y)) ^ 2
          * (2 * |lam| * q N * (h (X i) y + h y' y + 2 * b)) ∂ν)
        * ∑ m ∈ Finset.Ioi i, ∫ y, (2 * |lam| * q N * (h (X i) y + h y' y + 2 * b)) ∂ν :=
    oe_cauchy_int ν (Finset.Ioi i) (fun m y => deriv psi (zStep ν h N lam X m y))
      (fun y => 2 * |lam| * q N * (h (X i) y + h y' y + 2 * b)) hWi hW0 hWm
      (fun m => oe_deriv_measurable.comp (oe_zmeas ν h b v hh N n lam X m))
      (fun m y => oe_deriv_abs_le _)
  -- Step C: total weight `∫ w ≤ 8|lam| b`
  have hWint : ∫ y, 2 * |lam| * q N * (h (X i) y + h y' y + 2 * b) ∂ν
      = 2 * |lam| * q N * (rowMean ν h (X i) + rowMean ν h y' + 2 * b) := by
    have i1 : Integrable (fun y => h (X i) y + h y' y) ν := (hh.rowInt (X i)).add (hh.rowInt y')
    rw [integral_const_mul, integral_add i1 (integrable_const _),
      integral_add (hh.rowInt (X i)) (hh.rowInt y'), integral_const]
    simp [rowMean]
  have hr1 : rowMean ν h (X i) ≤ b := (oa_rowMean_bounds ν h b v hh (X i)).2
  have hr2 : rowMean ν h y' ≤ b := (oa_rowMean_bounds ν h b v hh y').2
  have hr1' : 0 ≤ rowMean ν h (X i) := (oa_rowMean_bounds ν h b v hh (X i)).1
  have hr2' : 0 ≤ rowMean ν h y' := (oa_rowMean_bounds ν h b v hh y').1
  have hSle : ∑ m ∈ Finset.Ioi i, ∫ y, 2 * |lam| * q N * (h (X i) y + h y' y + 2 * b) ∂ν ≤ 8 * |lam| * b := by
    rw [Finset.sum_congr rfl (fun m _ => hWint), Finset.sum_const, nsmul_eq_mul]
    have hcard : (Finset.Ioi i).card ≤ n := by simpa using Finset.card_le_univ (Finset.Ioi i)
    have hcardR : ((Finset.Ioi i).card : ℝ) ≤ n := by exact_mod_cast hcard
    have hL : 0 ≤ 2 * |lam| * q N := mul_nonneg (mul_nonneg (by norm_num) (abs_nonneg lam)) hq0
    have hval0 : 0 ≤ 2 * |lam| * q N * (rowMean ν h (X i) + rowMean ν h y' + 2 * b) :=
      mul_nonneg hL (by linarith)
    have hval : 2 * |lam| * q N * (rowMean ν h (X i) + rowMean ν h y' + 2 * b)
        ≤ 8 * |lam| * q N * b := by
      have h4 : rowMean ν h (X i) + rowMean ν h y' + 2 * b ≤ 4 * b := by linarith
      have := mul_le_mul_of_nonneg_left h4 hL
      nlinarith
    have hnb : 0 ≤ 8 * |lam| * q N * b := by positivity
    calc ((Finset.Ioi i).card : ℝ) * (2 * |lam| * q N * (rowMean ν h (X i) + rowMean ν h y' + 2 * b))
        ≤ (n : ℝ) * (8 * |lam| * q N * b) := mul_le_mul hcardR hval hval0 (by positivity)
      _ = 8 * |lam| * b * ((n : ℝ) * q N) := by ring
      _ ≤ 8 * |lam| * b * 1 := mul_le_mul_of_nonneg_left hnq (by positivity)
      _ = 8 * |lam| * b := mul_one _
  -- Step D: assemble
  have hT0 : 0 ≤ ∑ m ∈ Finset.Ioi i, ∫ y, (deriv psi (zStep ν h N lam X m y)) ^ 2
          * (2 * |lam| * q N * (h (X i) y + h y' y + 2 * b)) ∂ν :=
    Finset.sum_nonneg (fun m _ => integral_nonneg (fun y => mul_nonneg (sq_nonneg _) (hW0 y)))
  have hP0 : 0 ≤ ∑ m ∈ Finset.Ioi i, ∫ y, |deriv psi (zStep ν h N lam X m y)|
          * (2 * |lam| * q N * (h (X i) y + h y' y + 2 * b)) ∂ν :=
    Finset.sum_nonneg (fun m _ => integral_nonneg (fun y => mul_nonneg (abs_nonneg _) (hW0 y)))
  have hM0 : 0 ≤ max (remainder ν h N lam X - remainder ν h N lam (Function.update X i y')) 0 :=
    le_max_right _ _
  calc (max (remainder ν h N lam X - remainder ν h N lam (Function.update X i y')) 0) ^ 2
      = max (remainder ν h N lam X - remainder ν h N lam (Function.update X i y')) 0
        * max (remainder ν h N lam X - remainder ν h N lam (Function.update X i y')) 0 := sq _
    _ ≤ _ * _ := mul_le_mul hA hA hM0 hP0
    _ = _ ^ 2 := (sq _).symm
    _ ≤ _ := hCS
    _ ≤ (∑ m ∈ Finset.Ioi i, ∫ y, (deriv psi (zStep ν h N lam X m y)) ^ 2
          * (2 * |lam| * q N * (h (X i) y + h y' y + 2 * b)) ∂ν) * (8 * |lam| * b) :=
        mul_le_mul_of_nonneg_left hSle hT0 |>.trans_eq' rfl |> fun _ => by
          exact mul_le_mul_of_nonneg_left hSle hT0
    _ = 8 * |lam| * b * ∑ m ∈ Finset.Ioi i, ∫ y, (deriv psi (zStep ν h N lam X m y)) ^ 2
          * (2 * |lam| * q N * (h (X i) y + h y' y + 2 * b)) ∂ν := by ring

/-- OE helper: the column integral `∫ h(y', y) dν(y') = rowMean y` (symmetry). -/
theorem oe_col_int {α : Type u} [MeasurableSpace α] (ν : Measure α) (h : α → α → ℝ) (y : α)
    (hsym : ∀ x y, h x y = h y x) :
    ∫ y', h y' y ∂ν = rowMean ν h y := by
  unfold rowMean
  congr 1
  funext y'
  exact hsym y' y

/-- OE helper: `h` is integrable on the product (Tonelli-free, from `rowInt` and `rowBound`). -/
theorem oe_uncurry_int {α : Type u} [MeasurableSpace α] (ν : Measure α) [IsProbabilityMeasure ν] (h : α → α → ℝ) (b v : ℝ)
    (hh : KernelData ν h b v) : Integrable (Function.uncurry h) (ν.prod ν) := by
  have hnorm : Integrable (fun x => ∫ y, ‖Function.uncurry h (x, y)‖ ∂ν) ν := by
    have e : (fun x => ∫ y, ‖Function.uncurry h (x, y)‖ ∂ν) = rowMean ν h := by
      funext x
      unfold rowMean
      congr 1
      funext y
      rw [Function.uncurry_apply_pair, Real.norm_of_nonneg (hh.nonneg x y)]
    rw [e]
    exact oa_rowMean_int ν h b v hh
  exact (integrable_prod_iff hh.measurable.aestronglyMeasurable).2
    ⟨Filter.Eventually.of_forall fun x => hh.rowInt x, hnorm⟩

/-- OE helper: the weight `2|lam| q (h(x,y) + h(y',y) + 2b)` is integrable on the product. -/
theorem oe_weight_prod_int {α : Type u} [MeasurableSpace α] (ν : Measure α) [IsProbabilityMeasure ν] (h : α → α → ℝ) (b v : ℝ)
    (hh : KernelData ν h b v) (N : ℕ) (lam : ℝ) (x : α) :
    Integrable (fun p : α × α => 2 * |lam| * q N * (h x p.2 + Function.uncurry h p + 2 * b)) (ν.prod ν) := by
  have hA : Integrable (fun p : α × α => h x p.2) (ν.prod ν) := (hh.rowInt x).comp_snd ν
  have hsum : Integrable (fun p : α × α => h x p.2 + Function.uncurry h p + 2 * b) (ν.prod ν) :=
    (hA.add (oe_uncurry_int ν h b v hh)).add (integrable_const _)
  exact hsum.const_mul _

/-- OE helper: the product integrand `(ψ'(z_m(y)))² · w(y', y)` is integrable on the product. -/
theorem oe_prod_int {α : Type u} [MeasurableSpace α] (ν : Measure α) [IsProbabilityMeasure ν] (h : α → α → ℝ) (b v : ℝ)
    (hh : KernelData ν h b v) (N n : ℕ) (lam : ℝ) (X : Fin n → α) (i m : Fin n) :
    Integrable (Function.uncurry (fun y' y => (deriv psi (zStep ν h N lam X m y)) ^ 2
      * (2 * |lam| * q N * (h (X i) y + h y' y + 2 * b)))) (ν.prod ν) := by
  have hq0 : 0 ≤ q N := by unfold q; positivity
  have hW := oe_weight_prod_int ν h b v hh N lam (X i)
  have hwnn : ∀ p : α × α, 0 ≤ 2 * |lam| * q N * (h (X i) p.2 + Function.uncurry h p + 2 * b) := fun p =>
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (abs_nonneg lam)) hq0)
      (by
        have h1 := hh.nonneg (X i) p.2
        have h2 := hh.nonneg p.1 p.2
        have h3 := hh.b_nonneg
        show 0 ≤ h (X i) p.2 + h p.1 p.2 + 2 * b
        linarith)
  have hmeas : Measurable (fun p : α × α => (deriv psi (zStep ν h N lam X m p.2)) ^ 2) :=
    ((oe_deriv_measurable.comp (oe_zmeas ν h b v hh N n lam X m)).pow_const 2).comp measurable_snd
  refine Integrable.mono' hW (hmeas.aestronglyMeasurable.mul hW.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun p => ?_)
  show ‖(deriv psi (zStep ν h N lam X m p.2)) ^ 2
      * (2 * |lam| * q N * (h (X i) p.2 + Function.uncurry h p + 2 * b))‖
      ≤ 2 * |lam| * q N * (h (X i) p.2 + Function.uncurry h p + 2 * b)
  have hsq : (deriv psi (zStep ν h N lam X m p.2)) ^ 2 ≤ 1 :=
    (sq_le_one_iff_abs_le_one _).mpr (oe_deriv_abs_le _)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (hwnn p))]
  exact mul_le_of_le_one_left (hwnn p) hsq

/-- OE helper: pointwise `(ψ')² B ≤ 60 ψ` when `B ≤ |z| + 10`. -/
theorem oe_pointwise_weight (z B : ℝ) (hB : B ≤ |z| + 10) :
    (deriv psi z) ^ 2 * B ≤ 60 * psi z := by
  have h1 : (deriv psi z) ^ 2 * B ≤ (deriv psi z) ^ 2 * (|z| + 10) :=
    mul_le_mul_of_nonneg_left hB (sq_nonneg _)
  have h2 : (1 + |z|) * (deriv psi z) ^ 2 ≤ 6 * psi z := by
    have := oa_psi_deriv_sq z
    rwa [sq_abs] at this
  have h3 : (deriv psi z) ^ 2 * (|z| + 10) ≤ 10 * ((1 + |z|) * (deriv psi z) ^ 2) := by
    nlinarith [mul_nonneg (abs_nonneg z) (sq_nonneg (deriv psi z))]
  linarith

/-- OE helper: per-`m` Fubini bound `∫_{y'} ∫_y ψ'² w ≤ ∫_y ψ'² · 2|lam| q (h(X_i,y) + 3b)`. -/
theorem oe_per_m {α : Type u} [MeasurableSpace α] (ν : Measure α) [IsProbabilityMeasure ν] (h : α → α → ℝ) (b v : ℝ)
    (hh : KernelData ν h b v) (N n : ℕ) (lam : ℝ) (X : Fin n → α) (i m : Fin n) :
    ∫ y, (∫ y', (deriv psi (zStep ν h N lam X m y)) ^ 2
        * (2 * |lam| * q N * (h (X i) y + h y' y + 2 * b)) ∂ν) ∂ν
      ≤ ∫ y, (deriv psi (zStep ν h N lam X m y)) ^ 2 * (2 * |lam| * q N * (h (X i) y + 3 * b)) ∂ν := by
  have hq0 : 0 ≤ q N := by unfold q; positivity
  have hL : 0 ≤ 2 * |lam| * q N := mul_nonneg (mul_nonneg (by norm_num) (abs_nonneg lam)) hq0
  have hinner : ∀ y, ∫ y', (deriv psi (zStep ν h N lam X m y)) ^ 2
        * (2 * |lam| * q N * (h (X i) y + h y' y + 2 * b)) ∂ν
      = (deriv psi (zStep ν h N lam X m y)) ^ 2 * (2 * |lam| * q N * (h (X i) y + rowMean ν h y + 2 * b)) := by
    intro y
    have hcol : Integrable (fun y' => h y' y) ν := by
      have e : (fun y' => h y' y) = h y := funext fun y' => hh.symmetric y' y
      rw [e]
      exact hh.rowInt y
    have hc1 : Integrable (fun y' => h (X i) y + h y' y) ν := (integrable_const _).add hcol
    have hG : ∫ y', (h (X i) y + h y' y + 2 * b) ∂ν = h (X i) y + rowMean ν h y + 2 * b := by
      rw [integral_add hc1 (integrable_const _), integral_add (integrable_const _) hcol, integral_const,
        integral_const, oe_col_int ν h y hh.symmetric]
      simp
    rw [integral_const_mul, integral_const_mul, hG]
  have hLeq : ∫ y, (∫ y', (deriv psi (zStep ν h N lam X m y)) ^ 2
        * (2 * |lam| * q N * (h (X i) y + h y' y + 2 * b)) ∂ν) ∂ν
      = ∫ y, (deriv psi (zStep ν h N lam X m y)) ^ 2 * (2 * |lam| * q N * (h (X i) y + rowMean ν h y + 2 * b)) ∂ν :=
    integral_congr_ae (Filter.Eventually.of_forall hinner)
  rw [hLeq]
  have hmeas : Measurable (fun y => (deriv psi (zStep ν h N lam X m y)) ^ 2) :=
    (oe_deriv_measurable.comp (oe_zmeas ν h b v hh N n lam X m)).pow_const 2
  have hbd : ∀ y, |(deriv psi (zStep ν h N lam X m y)) ^ 2| ≤ 1 := fun y => by
    rw [abs_of_nonneg (sq_nonneg _)]
    exact (sq_le_one_iff_abs_le_one _).mpr (oe_deriv_abs_le _)
  have hg1 : Integrable (fun y => 2 * |lam| * q N * (h (X i) y + rowMean ν h y + 2 * b)) ν := by
    have hA : Integrable (fun y => h (X i) y + rowMean ν h y) ν :=
      (hh.rowInt (X i)).add (oa_rowMean_int ν h b v hh)
    exact (hA.add (integrable_const _)).const_mul _
  have hg2 : Integrable (fun y => 2 * |lam| * q N * (h (X i) y + 3 * b)) ν := by
    have hA : Integrable (fun y => h (X i) y + 3 * b) ν := (hh.rowInt (X i)).add (integrable_const _)
    exact hA.const_mul _
  have hF1 := oe_bdd_mul ν (fun y => (deriv psi (zStep ν h N lam X m y)) ^ 2)
    (fun y => 2 * |lam| * q N * (h (X i) y + rowMean ν h y + 2 * b)) hmeas hbd hg1
  have hF2 := oe_bdd_mul ν (fun y => (deriv psi (zStep ν h N lam X m y)) ^ 2)
    (fun y => 2 * |lam| * q N * (h (X i) y + 3 * b)) hmeas hbd hg2
  have hpt : ∀ y, (deriv psi (zStep ν h N lam X m y)) ^ 2 * (2 * |lam| * q N * (h (X i) y + rowMean ν h y + 2 * b))
      ≤ (deriv psi (zStep ν h N lam X m y)) ^ 2 * (2 * |lam| * q N * (h (X i) y + 3 * b)) := fun y => by
    have hr := (oa_rowMean_bounds ν h b v hh y).2
    have hin : 2 * |lam| * q N * (h (X i) y + rowMean ν h y + 2 * b)
        ≤ 2 * |lam| * q N * (h (X i) y + 3 * b) := mul_le_mul_of_nonneg_left (by linarith) hL
    exact mul_le_mul_of_nonneg_left hin (sq_nonneg _)
  exact integral_mono hF1 hF2 hpt

/-- OE5. Summation: `replacementProxy F X ≤ 480 |lam| b · remainder`. Uses OE4, Fubini, OE3, OA(ψ'² bound). -/
theorem oe_remainder_proxy_explicit {α : Type u} [MeasurableSpace α] (ν : Measure α) [IsProbabilityMeasure ν] (h : α → α → ℝ)
    (b v : ℝ) (hh : KernelData ν h b v) (N n : ℕ) (hN : 1 ≤ N) (hn : n ≤ N) (lam : ℝ) (hl : |lam| * b ≤ 1)
    (X : Fin n → α) :
    replacementProxy ν (remainder ν h N lam) X ≤ 480 * |lam| * b * remainder ν h N lam X := by
  have hq0 : 0 ≤ q N := by unfold q; positivity
  have hb0 := hh.b_nonneg
  have hlam0 : 0 ≤ |lam| := abs_nonneg lam
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hqm1 : ∀ m : Fin n, q N * ((m : ℕ) : ℝ) ≤ 1 := fun m => by
    unfold q
    rw [inv_mul_eq_div, div_le_one hNpos]
    have hmN : (m : ℕ) ≤ N := le_of_lt (lt_of_lt_of_le m.isLt hn)
    exact_mod_cast hmN
  have hstepI : ∀ i : Fin n,
      ∫ y, (max (remainder ν h N lam X - remainder ν h N lam (Function.update X i y)) 0) ^ 2 ∂ν
      ≤ 8 * |lam| * b * ∑ m ∈ Finset.Ioi i,
          ∫ y, (deriv psi (zStep ν h N lam X m y)) ^ 2 * (2 * |lam| * q N * (h (X i) y + 3 * b)) ∂ν := by
    intro i
    have hRint : Integrable (fun y' => 8 * |lam| * b * ∑ m ∈ Finset.Ioi i,
        ∫ y, (deriv psi (zStep ν h N lam X m y)) ^ 2 * (2 * |lam| * q N * (h (X i) y + h y' y + 2 * b)) ∂ν) ν :=
      (integrable_finsetSum _ (fun m _ =>
        (oe_prod_int ν h b v hh N n lam X i m).integral_prod_left)).const_mul _
    calc ∫ y, (max (remainder ν h N lam X - remainder ν h N lam (Function.update X i y)) 0) ^ 2 ∂ν
        ≤ ∫ y', 8 * |lam| * b * ∑ m ∈ Finset.Ioi i,
            ∫ y, (deriv psi (zStep ν h N lam X m y)) ^ 2 * (2 * |lam| * q N * (h (X i) y + h y' y + 2 * b)) ∂ν ∂ν :=
          integral_mono_of_nonneg (Filter.Eventually.of_forall fun y' => sq_nonneg _) hRint
            (Filter.Eventually.of_forall fun y' => oe_one_replacement ν h b v hh N n hN hn lam X i y')
      _ = 8 * |lam| * b * ∑ m ∈ Finset.Ioi i, ∫ y', ∫ y, (deriv psi (zStep ν h N lam X m y)) ^ 2
            * (2 * |lam| * q N * (h (X i) y + h y' y + 2 * b)) ∂ν ∂ν := by
          have hint_sum : ∀ m ∈ Finset.Ioi i, Integrable (fun y' => ∫ y, (deriv psi (zStep ν h N lam X m y)) ^ 2
              * (2 * |lam| * q N * (h (X i) y + h y' y + 2 * b)) ∂ν) ν :=
            fun m _ => (oe_prod_int ν h b v hh N n lam X i m).integral_prod_left
          rw [integral_const_mul, integral_finsetSum _ hint_sum]
      _ = 8 * |lam| * b * ∑ m ∈ Finset.Ioi i, ∫ y, ∫ y', (deriv psi (zStep ν h N lam X m y)) ^ 2
            * (2 * |lam| * q N * (h (X i) y + h y' y + 2 * b)) ∂ν ∂ν := by
          congr 1
          apply Finset.sum_congr rfl
          intro m _
          exact integral_integral_swap (oe_prod_int ν h b v hh N n lam X i m)
      _ ≤ 8 * |lam| * b * ∑ m ∈ Finset.Ioi i,
            ∫ y, (deriv psi (zStep ν h N lam X m y)) ^ 2 * (2 * |lam| * q N * (h (X i) y + 3 * b)) ∂ν := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          apply Finset.sum_le_sum
          intro m _
          exact oe_per_m ν h b v hh N n lam X i m
  -- per-m bound
  have hperm : ∀ m : Fin n, ∑ i ∈ Finset.Iio m,
      ∫ y, (deriv psi (zStep ν h N lam X m y)) ^ 2 * (2 * |lam| * q N * (h (X i) y + 3 * b)) ∂ν
      ≤ 60 * ∫ y, psi (zStep ν h N lam X m y) ∂ν := by
    intro m
    have hgi : ∀ i ∈ Finset.Iio m, Integrable (fun y => (deriv psi (zStep ν h N lam X m y)) ^ 2
        * (2 * |lam| * q N * (h (X i) y + 3 * b))) ν := by
      intro i _
      have hA : Integrable (fun y => h (X i) y + 3 * b) ν := (hh.rowInt (X i)).add (integrable_const _)
      exact oe_bdd_mul ν (fun y => (deriv psi (zStep ν h N lam X m y)) ^ 2)
        (fun y => 2 * |lam| * q N * (h (X i) y + 3 * b))
        ((oe_deriv_measurable.comp (oe_zmeas ν h b v hh N n lam X m)).pow_const 2)
        (fun y => by
          rw [abs_of_nonneg (sq_nonneg _)]
          exact (sq_le_one_iff_abs_le_one _).mpr (oe_deriv_abs_le _))
        (hA.const_mul _)
    have hsplit : ∑ i ∈ Finset.Iio m,
        ∫ y, (deriv psi (zStep ν h N lam X m y)) ^ 2 * (2 * |lam| * q N * (h (X i) y + 3 * b)) ∂ν
        = ∫ y, (deriv psi (zStep ν h N lam X m y)) ^ 2
            * ∑ i ∈ Finset.Iio m, (2 * |lam| * q N * (h (X i) y + 3 * b)) ∂ν := by
      rw [← integral_finsetSum _ hgi]
      congr 1
      funext y
      rw [Finset.mul_sum]
    rw [hsplit]
    have hBsum : ∀ y, ∑ i ∈ Finset.Iio m, (2 * |lam| * q N * (h (X i) y + 3 * b))
        ≤ |zStep ν h N lam X m y| + 10 := by
      intro y
      have hr := oe_reverse_centering ν h b v hh N n hN hn lam X m y
      have e : ∑ i ∈ Finset.Iio m, (2 * |lam| * q N * (h (X i) y + 3 * b))
          = 2 * |lam| * q N * ∑ i ∈ Finset.Iio m, h (X i) y
            + 2 * |lam| * q N * (((m : ℕ) : ℝ) * (3 * b)) := by
        simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_const, Fin.card_Iio, nsmul_eq_mul]
        ring
      have hq2 : 2 * |lam| * q N * (((m : ℕ) : ℝ) * (3 * b)) ≤ 6 * |lam| * b := by
        have e2 : 2 * |lam| * q N * (((m : ℕ) : ℝ) * (3 * b)) = 6 * |lam| * b * (q N * ((m : ℕ) : ℝ)) := by ring
        rw [e2]
        exact mul_le_of_le_one_right (mul_nonneg (mul_nonneg (by norm_num) hlam0) hb0) (hqm1 m)
      have h10 : 4 * |lam| * b + 6 * |lam| * b ≤ 10 := by nlinarith [hl]
      rw [e]
      linarith [hr, hq2, h10]
    have hBint : Integrable (fun y => ∑ i ∈ Finset.Iio m, (2 * |lam| * q N * (h (X i) y + 3 * b))) ν :=
      integrable_finsetSum _ (fun i _ => ((hh.rowInt (X i)).add (integrable_const _)).const_mul _)
    calc ∫ y, (deriv psi (zStep ν h N lam X m y)) ^ 2
            * ∑ i ∈ Finset.Iio m, (2 * |lam| * q N * (h (X i) y + 3 * b)) ∂ν
        ≤ ∫ y, 60 * psi (zStep ν h N lam X m y) ∂ν := by
          apply integral_mono
          · exact oe_bdd_mul ν (fun y => (deriv psi (zStep ν h N lam X m y)) ^ 2)
              (fun y => ∑ i ∈ Finset.Iio m, (2 * |lam| * q N * (h (X i) y + 3 * b)))
              ((oe_deriv_measurable.comp (oe_zmeas ν h b v hh N n lam X m)).pow_const 2)
              (fun y => by
                rw [abs_of_nonneg (sq_nonneg _)]
                exact (sq_le_one_iff_abs_le_one _).mpr (oe_deriv_abs_le _))
              hBint
          · exact (oe_psi_int ν h b v hh N n lam X m).const_mul _
          · intro y
            exact oe_pointwise_weight _ _ (hBsum y)
        _ = 60 * ∫ y, psi (zStep ν h N lam X m y) ∂ν := by
          rw [integral_const_mul]
  have hcomm : ∑ i : Fin n, ∑ m ∈ Finset.Ioi i, ∫ y, (deriv psi (zStep ν h N lam X m y)) ^ 2 * (2 * |lam| * q N * (h (X i) y + 3 * b)) ∂ν
      = ∑ m : Fin n, ∑ i ∈ Finset.Iio m, ∫ y, (deriv psi (zStep ν h N lam X m y)) ^ 2 * (2 * |lam| * q N * (h (X i) y + 3 * b)) ∂ν :=
    Finset.sum_comm' (fun i m => by simp [Finset.mem_Ioi, Finset.mem_Iio])
  have hc0 : 0 ≤ 8 * |lam| * b := mul_nonneg (mul_nonneg (by norm_num) hlam0) hb0
  calc replacementProxy ν (remainder ν h N lam) X
      = ∑ i, ∫ y, (max (remainder ν h N lam X - remainder ν h N lam (Function.update X i y)) 0) ^ 2 ∂ν := rfl
    _ ≤ ∑ i, 8 * |lam| * b * ∑ m ∈ Finset.Ioi i, ∫ y, (deriv psi (zStep ν h N lam X m y)) ^ 2 * (2 * |lam| * q N * (h (X i) y + 3 * b)) ∂ν :=
        Finset.sum_le_sum (fun i _ => hstepI i)
    _ = 8 * |lam| * b * ∑ m : Fin n, ∑ i ∈ Finset.Iio m, ∫ y, (deriv psi (zStep ν h N lam X m y)) ^ 2 * (2 * |lam| * q N * (h (X i) y + 3 * b)) ∂ν := by
        rw [← Finset.mul_sum, hcomm]
    _ = ∑ m : Fin n, 8 * |lam| * b * ∑ i ∈ Finset.Iio m, ∫ y, (deriv psi (zStep ν h N lam X m y)) ^ 2 * (2 * |lam| * q N * (h (X i) y + 3 * b)) ∂ν := by
        rw [Finset.mul_sum]
    _ ≤ ∑ m : Fin n, 8 * |lam| * b * (60 * ∫ y, psi (zStep ν h N lam X m y) ∂ν) :=
        Finset.sum_le_sum (fun m _ => mul_le_mul_of_nonneg_left (hperm m) hc0)
    _ = 480 * |lam| * b * remainder ν h N lam X := by
        unfold remainder
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun m _ => by ring)

/-- P3 (OE): one-sided self-bounding proxy with constant `C = 480`. -/
theorem remainder_proxy_proof :
    ∃ C : ℝ, 0 < C ∧ ∀ (α : Type u) [MeasurableSpace α] (ν : Measure α)
      [IsProbabilityMeasure ν] (h : α → α → ℝ) (b v : ℝ),
      KernelData ν h b v → ∀ N n : ℕ, 1 ≤ N → n ≤ N → ∀ lam : ℝ, |lam| *b ≤ 1 →
      ∀ X : Fin n → α,
        replacementProxy ν (remainder ν h N lam) X ≤ C*|lam| *b*remainder ν h N lam X := by
  refine ⟨480, by norm_num, ?_⟩
  intro α _ ν _ h b v hh N n hN hn lam hl X
  exact oe_remainder_proxy_explicit ν h b v hh N n hN hn lam hl X

end ThermalChaos.OneSidedProofs
