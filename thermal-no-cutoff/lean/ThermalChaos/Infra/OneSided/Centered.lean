module
public import ThermalChaos.Infra.OneSidedDefs
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.Convex.Integral

@[expose] public section
namespace ThermalChaos.OneSidedProofs
open ThermalChaos MeasureTheory Set
open scoped ENNReal

universe u

/-- OB helper: Jensen for the square, `(∫ f)² ≤ ∫ f²` on a probability space. -/
theorem oa_sq_le_integral {α : Type u} [MeasurableSpace α] (ν : Measure α) [IsProbabilityMeasure ν]
    (f : α → ℝ) (hf : Integrable f ν) (hf2 : Integrable (fun y => f y ^ 2) ν) :
    (∫ y, f y ∂ν) ^ 2 ≤ ∫ y, f y ^ 2 ∂ν :=
  ConvexOn.map_integral_le (g := fun t : ℝ => t ^ 2) (s := univ) (f := f)
    (even_two.convexOn_pow) (continuous_pow 2).continuousOn isClosed_univ
    (Filter.Eventually.of_forall fun _ => mem_univ _) hf hf2

/-- OB helper: row means are measurable. -/
theorem oa_rowMean_meas {α : Type u} [MeasurableSpace α] (ν : Measure α) [IsProbabilityMeasure ν]
    (h : α → α → ℝ) (hm : Measurable (Function.uncurry h)) : Measurable (rowMean ν h) :=
  (hm.stronglyMeasurable.integral_prod_right' (ν := ν)).measurable

/-- OB helper: row means are nonnegative and at most `b`. -/
theorem oa_rowMean_bounds {α : Type u} [MeasurableSpace α] (ν : Measure α) [IsProbabilityMeasure ν]
    (h : α → α → ℝ) (b v : ℝ) (hh : KernelData ν h b v) (x : α) :
    0 ≤ rowMean ν h x ∧ rowMean ν h x ≤ b :=
  ⟨integral_nonneg (fun y => hh.nonneg x y), hh.rowBound x⟩

/-- OB helper: row means are integrable. -/
theorem oa_rowMean_int {α : Type u} [MeasurableSpace α] (ν : Measure α) [IsProbabilityMeasure ν]
    (h : α → α → ℝ) (b v : ℝ) (hh : KernelData ν h b v) : Integrable (rowMean ν h) ν :=
  Integrable.mono' (integrable_const b) (oa_rowMean_meas ν h hh.measurable).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (oa_rowMean_bounds ν h b v hh x).1]
      exact (oa_rowMean_bounds ν h b v hh x).2)

/-- OB helper: pointwise `r(x)² ≤ v`. -/
theorem oa_rowMean_sq_pt {α : Type u} [MeasurableSpace α] (ν : Measure α) [IsProbabilityMeasure ν]
    (h : α → α → ℝ) (b v : ℝ) (hh : KernelData ν h b v) (x : α) : rowMean ν h x ^ 2 ≤ v :=
  le_trans (oa_sq_le_integral ν (h x) (hh.rowInt x) (hh.rowSqInt x)) (hh.rowSqBound x)

/-- OB helper: `∫ r² ≤ v` and integrability of `r²`. -/
theorem oa_rowMean_sq_int {α : Type u} [MeasurableSpace α] (ν : Measure α) [IsProbabilityMeasure ν]
    (h : α → α → ℝ) (b v : ℝ) (hh : KernelData ν h b v) :
    Integrable (fun x => rowMean ν h x ^ 2) ν ∧ ∫ x, rowMean ν h x ^ 2 ∂ν ≤ v := by
  have hI : Integrable (fun x => rowMean ν h x ^ 2) ν :=
    Integrable.mono' (integrable_const v) ((oa_rowMean_meas ν h hh.measurable).pow_const 2).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact oa_rowMean_sq_pt ν h b v hh x)
  refine ⟨hI, ?_⟩
  have := integral_mono hI (integrable_const v) (fun x => oa_rowMean_sq_pt ν h b v hh x)
  simpa using this

/-- OB1. Row means: `r x = rowMean ν h x` is measurable (`Measurable.integral_prod_right'`-type with `uncurry h` measurable),
`0 ≤ r ≤ b`, `0 ≤ ∫ r ≤ b`, `r x ^ 2 ≤ v` (Cauchy-Schwarz, probability measure: `(∫ h)² ≤ ∫ h²`), `(∫ r)² ≤ ∫ r² ≤ v`.  40 lines.
Hidden: `ν` probability (otherwise `(∫h)² ≤ ν(univ) ∫h²`). -/
theorem ob_rowMean {α : Type u} [MeasurableSpace α] (ν : Measure α) [IsProbabilityMeasure ν] (h : α → α → ℝ) (b v : ℝ)
    (hh : KernelData ν h b v) :
    Measurable (rowMean ν h) ∧ (∀ x, 0 ≤ rowMean ν h x ∧ rowMean ν h x ≤ b) ∧
      (0 ≤ ∫ x, rowMean ν h x ∂ν ∧ ∫ x, rowMean ν h x ∂ν ≤ b) ∧
      (∀ x, rowMean ν h x ^ 2 ≤ v) ∧ (∫ x, rowMean ν h x ∂ν) ^ 2 ≤ v := by
  have hr := oa_rowMean_int ν h b v hh
  have hint : 0 ≤ ∫ x, rowMean ν h x ∂ν ∧ ∫ x, rowMean ν h x ∂ν ≤ b := by
    refine ⟨integral_nonneg (fun x => (oa_rowMean_bounds ν h b v hh x).1), ?_⟩
    have := integral_mono hr (integrable_const b) (fun x => (oa_rowMean_bounds ν h b v hh x).2)
    simpa using this
  obtain ⟨hI, hIv⟩ := oa_rowMean_sq_int ν h b v hh
  exact ⟨oa_rowMean_meas ν h hh.measurable, oa_rowMean_bounds ν h b v hh, hint,
    oa_rowMean_sq_pt ν h b v hh, le_trans (oa_sq_le_integral ν _ hr hI) hIv⟩

/-- OB2. Measurability, symmetry and the lower bound `centered ≥ −2b` (`h ≥ 0`, `r ≤ b`, `r̄ ≥ 0`).  20 lines. -/
theorem ob_centered_basic {α : Type u} [MeasurableSpace α] (ν : Measure α) [IsProbabilityMeasure ν] (h : α → α → ℝ) (b v : ℝ)
    (hh : KernelData ν h b v) :
    Measurable (Function.uncurry (centered ν h)) ∧
      ∀ x y, centered ν h x y = centered ν h y x ∧ -2 * b ≤ centered ν h x y := by
  obtain ⟨hr, hb, hbI, -, -⟩ := ob_rowMean ν h b v hh
  refine ⟨?_, ?_⟩
  · have e : Function.uncurry (centered ν h) = fun p : α × α =>
        h p.1 p.2 - rowMean ν h p.1 - rowMean ν h p.2 + ∫ z, rowMean ν h z ∂ν := rfl
    rw [e]
    exact ((hh.measurable.sub (hr.comp measurable_fst)).sub (hr.comp measurable_snd)).add measurable_const
  · intro x y
    refine ⟨?_, ?_⟩
    · unfold centered
      rw [hh.symmetric x y]
      ring
    · unfold centered
      linarith [(hb x).2, (hb y).2, hbI.1, hh.nonneg x y]

/-- OB helper: `(a - b - c + d)² ≤ 4(a² + b² + c² + d²)`. -/
theorem oa_four (a b c d : ℝ) : (a - b - c + d) ^ 2 ≤ 4 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) := by
  nlinarith [sq_nonneg (a + b), sq_nonneg (a + c), sq_nonneg (a - d), sq_nonneg (b - c), sq_nonneg (b + d), sq_nonneg (c + d)]

/-- OB3. Row of the centred kernel: integrable (sum of four integrable terms, `ν` probability so constants are integrable),
mean zero (`∫h(x,·) − r(x) − ∫r + r̄ = 0`, uses `ν univ = 1`), `∫|c| ≤ 4b`, and the uniform second moment
`∫ c(x,y)² dν(y) ≤ 16 v` (pointwise in `x`, from `(a+b+c+d)² ≤ 4(a²+b²+c²+d²)` and OB1).  35 lines. -/
theorem ob_centered_row {α : Type u} [MeasurableSpace α] (ν : Measure α) [IsProbabilityMeasure ν] (h : α → α → ℝ) (b v : ℝ)
    (hh : KernelData ν h b v) (x : α) :
    Integrable (centered ν h x) ν ∧ (∫ y, centered ν h x y ∂ν) = 0 ∧ (∫ y, |centered ν h x y| ∂ν) ≤ 4 * b ∧
      Integrable (fun y => (centered ν h x y) ^ 2) ν ∧ (∫ y, (centered ν h x y) ^ 2 ∂ν) ≤ 16 * v := by
  have hr := oa_rowMean_int ν h b v hh
  obtain ⟨hsqI, hsqv⟩ := oa_rowMean_sq_int ν h b v hh
  obtain ⟨hb1, hb2⟩ := oa_rowMean_bounds ν h b v hh x
  obtain ⟨-, -, hbI, -, hI2⟩ := ob_rowMean ν h b v hh
  have hI0 : 0 ≤ ∫ z, rowMean ν h z ∂ν := hbI.1
  have hA0 : Integrable (fun y => h x y - rowMean ν h x) ν := (hh.rowInt x).sub (integrable_const _)
  have hB : Integrable (fun y => h x y - rowMean ν h x - rowMean ν h y) ν := hA0.sub hr
  have hC : Integrable (fun y => h x y - rowMean ν h x - rowMean ν h y + ∫ z, rowMean ν h z ∂ν) ν :=
    hB.add (integrable_const _)
  have hcI : Integrable (centered ν h x) ν := hC
  have hmean : (∫ y, centered ν h x y ∂ν) = 0 := by
    have e : (∫ y, centered ν h x y ∂ν) = ∫ y, h x y ∂ν - rowMean ν h x := by
      unfold centered
      rw [integral_add hB (integrable_const _), integral_sub hA0 hr,
        integral_sub (hh.rowInt x) (integrable_const _)]
      simp [rowMean]
    rw [e]
    exact sub_eq_zero.mpr rfl
  have habs : (∫ y, |centered ν h x y| ∂ν) ≤ 4 * b := by
    have A1 : Integrable (fun y => h x y + rowMean ν h x) ν := (hh.rowInt x).add (integrable_const _)
    have A2 : Integrable (fun y => h x y + rowMean ν h x + rowMean ν h y) ν := A1.add hr
    have A3 : Integrable (fun y => h x y + rowMean ν h x + rowMean ν h y + ∫ z, rowMean ν h z ∂ν) ν :=
      A2.add (integrable_const _)
    have hpt : ∀ y, |centered ν h x y| ≤ h x y + rowMean ν h x + rowMean ν h y + ∫ z, rowMean ν h z ∂ν := by
      intro y
      have h0 := hh.nonneg x y
      have hy := oa_rowMean_bounds ν h b v hh y
      unfold centered
      rw [abs_le]
      constructor <;> linarith [hy.1, hy.2]
    have hmono := integral_mono hcI.abs A3 hpt
    have hcalc : ∫ y, (h x y + rowMean ν h x + rowMean ν h y + ∫ z, rowMean ν h z ∂ν) ∂ν
        = rowMean ν h x + rowMean ν h x + (∫ z, rowMean ν h z ∂ν) + (∫ z, rowMean ν h z ∂ν) := by
      rw [integral_add A2 (integrable_const _), integral_add A1 hr,
        integral_add (hh.rowInt x) (integrable_const _)]
      simp [rowMean]
    rw [hcalc] at hmono
    linarith
  have hG : Integrable (fun y => 4 * (h x y ^ 2 + rowMean ν h x ^ 2 + rowMean ν h y ^ 2
      + (∫ z, rowMean ν h z ∂ν) ^ 2)) ν := by
    have B1 : Integrable (fun y => h x y ^ 2 + rowMean ν h x ^ 2) ν :=
      (hh.rowSqInt x).add (integrable_const _)
    have B2 : Integrable (fun y => h x y ^ 2 + rowMean ν h x ^ 2 + rowMean ν h y ^ 2) ν := B1.add hsqI
    exact (B2.add (integrable_const _)).const_mul 4
  have hpt2 : ∀ y, (centered ν h x y) ^ 2 ≤ 4 * (h x y ^ 2 + rowMean ν h x ^ 2 + rowMean ν h y ^ 2
      + (∫ z, rowMean ν h z ∂ν) ^ 2) := by
    intro y
    have := oa_four (h x y) (rowMean ν h x) (rowMean ν h y) (∫ z, rowMean ν h z ∂ν)
    unfold centered
    linarith
  have hc2 : Integrable (fun y => (centered ν h x y) ^ 2) ν := by
    refine Integrable.mono' hG (hcI.aestronglyMeasurable.pow 2) (Filter.Eventually.of_forall fun y => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact hpt2 y
  have hGint : ∫ y, 4 * (h x y ^ 2 + rowMean ν h x ^ 2 + rowMean ν h y ^ 2
      + (∫ z, rowMean ν h z ∂ν) ^ 2) ∂ν
      = 4 * ((∫ y, h x y ^ 2 ∂ν) + rowMean ν h x ^ 2 + (∫ y, rowMean ν h y ^ 2 ∂ν)
        + (∫ z, rowMean ν h z ∂ν) ^ 2) := by
    have B1 : Integrable (fun y => h x y ^ 2 + rowMean ν h x ^ 2) ν :=
      (hh.rowSqInt x).add (integrable_const _)
    have B2 : Integrable (fun y => h x y ^ 2 + rowMean ν h x ^ 2 + rowMean ν h y ^ 2) ν := B1.add hsqI
    rw [integral_const_mul, integral_add B2 (integrable_const _), integral_add B1 hsqI,
      integral_add (hh.rowSqInt x) (integrable_const _), integral_const, integral_const]
    simp
  refine ⟨hcI, hmean, habs, hc2, ?_⟩
  calc (∫ y, (centered ν h x y) ^ 2 ∂ν)
      ≤ ∫ y, 4 * (h x y ^ 2 + rowMean ν h x ^ 2 + rowMean ν h y ^ 2
          + (∫ z, rowMean ν h z ∂ν) ^ 2) ∂ν := integral_mono hc2 hG hpt2
    _ = 4 * ((∫ y, h x y ^ 2 ∂ν) + rowMean ν h x ^ 2 + (∫ y, rowMean ν h y ^ 2 ∂ν)
        + (∫ z, rowMean ν h z ∂ν) ^ 2) := hGint
    _ ≤ 16 * v := by
      have h1 := hh.rowSqBound x
      have h2 := oa_rowMean_sq_pt ν h b v hh x
      have h3 := hsqv
      have h4 := hI2
      linarith

/-- OB4. Constant shift invariance, used to make the Coulomb kernel non-negative (`G + C`): `centered ν (h + k) = centered ν h`
for integrable rows and a probability `ν`.  (`KernelData` needs `h ≥ 0`; the true kernel is only bounded below.)  15 lines.
DEVIATION: the frozen plan hypothesis `∀ x, Integrable (h x) ν` is replaced by `KernelData ν h b v`; with integrable rows only, the row means
may be non-measurable (then `∫ rowMean = 0` by convention) and the shift identity fails. -/
theorem ob_centered_shift {α : Type u} [MeasurableSpace α] (ν : Measure α) [IsProbabilityMeasure ν] (h : α → α → ℝ)
    (b v : ℝ) (hh : KernelData ν h b v) (k : ℝ) (x y : α) :
    centered ν (fun x y => h x y + k) x y = centered ν h x y := by
  have hsh : ∀ z, rowMean ν (fun x y => h x y + k) z = rowMean ν h z + k := fun z => by
    show ∫ y, (h z y + k) ∂ν = (∫ y, h z y ∂ν) + k
    rw [integral_add (hh.rowInt z) (integrable_const k)]
    simp
  have hI : ∫ z, rowMean ν (fun x y => h x y + k) z ∂ν = (∫ z, rowMean ν h z ∂ν) + k := by
    simp only [hsh]
    rw [integral_add (oa_rowMean_int ν h b v hh) (integrable_const k)]
    simp
  unfold centered
  rw [hI, hsh x, hsh y]
  ring

/-- P1: degeneracy and bounds after double centring (`centered_facts_proof`). -/
theorem centered_facts_proof {α : Type u} [MeasurableSpace α] (ν : Measure α)
    [IsProbabilityMeasure ν] (h : α → α → ℝ) (b v : ℝ)
    (hh : KernelData ν h b v) :
    Measurable (Function.uncurry (centered ν h)) ∧
    (∀ x y, centered ν h x y = centered ν h y x ∧ -2*b ≤ centered ν h x y) ∧
    (∀ x, Integrable (centered ν h x) ν ∧ (∫ y, centered ν h x y ∂ν)=0 ∧
      (∫ y, |centered ν h x y| ∂ν) ≤ 4*b) ∧
    (∫ x, ∫ y, (centered ν h x y)^2 ∂ν ∂ν) ≤ 16*v := by
  obtain ⟨hm, hs⟩ := ob_centered_basic ν h b v hh
  refine ⟨hm, hs, fun x => ?_, ?_⟩
  · obtain ⟨h1, h2, h3, -, -⟩ := ob_centered_row ν h b v hh x
    exact ⟨h1, h2, h3⟩
  · have hnn : ∀ x, 0 ≤ ∫ y, centered ν h x y ^ 2 ∂ν := fun x => integral_nonneg (fun y => sq_nonneg _)
    have := integral_mono_of_nonneg (Filter.Eventually.of_forall hnn) (integrable_const (μ := ν) (16 * v))
      (Filter.Eventually.of_forall fun x => (ob_centered_row ν h b v hh x).2.2.2.2)
    simpa using this

end ThermalChaos.OneSidedProofs
