module

public import RieszChaos.ProofsB.SoftReverse.SdgL2

/-! # Weighted Schur bound in `L²(μ⊗μ)` (prefix `sdx_`, item (C))

For a nonnegative bounded measurable kernel `k` with `∫ k w z dw ≤ a₁` and `∫ k w z dz ≤ a₂`, and a bounded
measurable `F`, the `L²(μ⊗μ)` norm of `(z,z') ↦ ∫ k w z F w z' dw` is at most `√(a₁ a₂)` times that of `F`.
Proof: weighted Cauchy–Schwarz `(∫ k f)² ≤ (∫ k)(∫ k f²)` pointwise, then Fubini. -/

set_option linter.unusedSectionVars false

@[expose] public section

open MeasureTheory Set

namespace RieszChaos.ProofsB

variable {μ : Measure Phase} [IsProbabilityMeasure μ]

/-- Bounded measurable functions on `Phase` are integrable. -/
lemma sdx_bdd_int {g : Phase → ℝ} (hg : Measurable g) {D : ℝ} (hD : ∀ w, |g w| ≤ D) :
    Integrable g μ :=
  Integrable.of_bound hg.aestronglyMeasurable D
    (ae_of_all _ fun w => by rw [Real.norm_eq_abs]; exact hD w)

/-- Bounded measurable functions on `Phase × Phase` are integrable for `μ ⊗ μ`. -/
lemma sdx_bdd_int2 {g : Phase × Phase → ℝ} (hg : Measurable g) {D : ℝ} (hD : ∀ p, |g p| ≤ D) :
    Integrable g (μ.prod μ) :=
  Integrable.of_bound hg.aestronglyMeasurable D
    (ae_of_all _ fun p => by rw [Real.norm_eq_abs]; exact hD p)

/-- Measurability of a parametric integral `x ↦ ∫ f x y dμ(y)`. -/
lemma sdx_meas_int {α : Type*} [MeasurableSpace α] {f : α → Phase → ℝ}
    (hf : Measurable (fun p : α × Phase => f p.1 p.2)) :
    Measurable (fun x : α => ∫ y, f x y ∂μ) :=
  (hf.stronglyMeasurable.integral_prod_right' (ν := μ)).measurable

/-- Weighted Cauchy–Schwarz: `(∫ κ f)² ≤ (∫ κ)(∫ κ f²)` for `κ ≥ 0`. -/
lemma sdx_cs_weight {κ f : Phase → ℝ} (hκ0 : ∀ w, 0 ≤ κ w) (hκm : Measurable κ) {B : ℝ}
    (hκB : ∀ w, |κ w| ≤ B) (hfm : Measurable f) {C : ℝ} (hfB : ∀ w, |f w| ≤ C) :
    (∫ w, κ w * f w ∂μ) ^ 2 ≤ (∫ w, κ w ∂μ) * ∫ w, κ w * f w ^ 2 ∂μ := by
  have hA : Integrable (fun w => κ w * f w ^ 2) μ :=
    sdx_bdd_int (hκm.mul (hfm.pow_const 2)) (D := B * C ^ 2) (fun w => by
      rw [abs_mul, abs_pow]
      exact mul_le_mul (hκB w) (pow_le_pow_left₀ (abs_nonneg _) (hfB w) 2)
        (sq_nonneg _) ((abs_nonneg _).trans (hκB w)))
  have hBi : Integrable (fun w => κ w * f w) μ :=
    sdx_bdd_int (hκm.mul hfm) (D := B * C) (fun w => by
      rw [abs_mul]
      exact mul_le_mul (hκB w) (hfB w) (abs_nonneg _) ((abs_nonneg _).trans (hκB w)))
  have hCi : Integrable κ μ := sdx_bdd_int hκm (D := B) hκB
  have e : ∀ x : ℝ, ∫ w, κ w * (f w - x) ^ 2 ∂μ
      = (∫ w, κ w * f w ^ 2 ∂μ) - 2 * x * (∫ w, κ w * f w ∂μ) + x ^ 2 * ∫ w, κ w ∂μ := by
    intro x
    have h1 : ∀ w, κ w * (f w - x) ^ 2 = (κ w * f w ^ 2 - 2 * x * (κ w * f w)) + x ^ 2 * κ w :=
      fun w => by ring
    simp_rw [h1]
    have hI1 : Integrable (fun w => κ w * f w ^ 2 - 2 * x * (κ w * f w)) μ :=
      hA.sub (hBi.const_mul (2 * x))
    have hI2 : Integrable (fun w => x ^ 2 * κ w) μ := hCi.const_mul (x ^ 2)
    have hI3 : Integrable (fun w => 2 * x * (κ w * f w)) μ := hBi.const_mul (2 * x)
    rw [integral_add hI1 hI2, integral_sub hA hI3, integral_const_mul (2 * x),
      integral_const_mul (x ^ 2)]
  have h : ∀ x : ℝ, 0 ≤ (∫ w, κ w * f w ^ 2 ∂μ) - 2 * x * (∫ w, κ w * f w ∂μ)
      + x ^ 2 * ∫ w, κ w ∂μ := by
    intro x
    rw [← e x]
    exact integral_nonneg fun w => mul_nonneg (hκ0 w) (sq_nonneg _)
  have hd := sdg_disc (∫ w, κ w ∂μ) (∫ w, κ w * f w ∂μ) (∫ w, κ w * f w ^ 2 ∂μ)
    (fun x => by linarith [h x])
  linarith [hd]

/-- **Weighted Schur bound in `L²(μ⊗μ)`.** -/
theorem sdx_schur_L2 {k F : Phase → Phase → ℝ} (hk0 : ∀ w z, 0 ≤ k w z)
    (hkm : Measurable (fun p : Phase × Phase => k p.1 p.2)) {B : ℝ} (hkB : ∀ w z, |k w z| ≤ B)
    (hFm : Measurable (fun p : Phase × Phase => F p.1 p.2)) {C : ℝ} (hFB : ∀ w z, |F w z| ≤ C)
    {a₁ a₂ : ℝ} (h₁ : ∀ z, ∫ w, k w z ∂μ ≤ a₁) (h₂ : ∀ w, ∫ z, k w z ∂μ ≤ a₂) :
    ∫ z, ∫ z', (∫ w, k w z * F w z' ∂μ) ^ 2 ∂μ ∂μ
      ≤ a₁ * a₂ * ∫ w, ∫ z', (F w z') ^ 2 ∂μ ∂μ := by
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hkB 0 0)
  have ha₁ : 0 ≤ a₁ := (integral_nonneg fun w => hk0 w 0).trans (h₁ 0)
  -- measurability of the basic kernels and their swaps
  have hk1 : ∀ z : Phase, Measurable (fun w : Phase => k w z) := fun z =>
    hkm.comp (measurable_id.prodMk measurable_const)
  have hF1 : ∀ z' : Phase, Measurable (fun w : Phase => F w z') := fun z' =>
    hFm.comp (measurable_id.prodMk measurable_const)
  have hFswap : Measurable (fun p : Phase × Phase => F p.2 p.1) := hFm.comp measurable_swap
  have hkswap : Measurable (fun p : Phase × Phase => k p.2 p.1) := hkm.comp measurable_swap
  -- the `μ`-integrals
  have mS : Measurable (fun q : Phase × Phase => ∫ w, k w q.1 * F w q.2 ∂μ) :=
    sdx_meas_int (f := fun (q : Phase × Phase) (w : Phase) => k w q.1 * F w q.2)
      ((hkm.comp (measurable_snd.prodMk (measurable_fst.fst))).mul
        (hFm.comp (measurable_snd.prodMk (measurable_fst.snd))))
  have hSb : ∀ q : Phase × Phase, |∫ w, k w q.1 * F w q.2 ∂μ| ≤ B * C := fun q =>
    sdg_int_const_bound (fun w => by
      rw [abs_mul]
      exact mul_le_mul (hkB w q.1) (hFB w q.2) (abs_nonneg _) hB0)
  have mG : Measurable (fun w : Phase => ∫ z', (F w z') ^ 2 ∂μ) :=
    sdx_meas_int (f := fun (w z' : Phase) => (F w z') ^ 2) (hFm.pow_const 2)
  have hGb : ∀ w, |∫ z', (F w z') ^ 2 ∂μ| ≤ C ^ 2 := fun w =>
    sdg_int_const_bound (fun z' => by
      rw [abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (hFB w z') 2)
  have hG0 : ∀ w, 0 ≤ ∫ z', (F w z') ^ 2 ∂μ := fun w => integral_nonneg fun z' => sq_nonneg _
  have mR : Measurable (fun q : Phase × Phase => ∫ w, k w q.1 * (F w q.2) ^ 2 ∂μ) :=
    sdx_meas_int (f := fun (q : Phase × Phase) (w : Phase) => k w q.1 * (F w q.2) ^ 2)
      ((hkm.comp (measurable_snd.prodMk (measurable_fst.fst))).mul
        ((hFm.comp (measurable_snd.prodMk (measurable_fst.snd))).pow_const 2))
  have hRb : ∀ q : Phase × Phase, |∫ w, k w q.1 * (F w q.2) ^ 2 ∂μ| ≤ B * C ^ 2 := fun q =>
    sdg_int_const_bound (fun w => by
      rw [abs_mul, abs_pow]
      exact mul_le_mul (hkB w q.1) (pow_le_pow_left₀ (abs_nonneg _) (hFB w q.2) 2)
        (sq_nonneg _) hB0)
  -- pointwise Cauchy–Schwarz
  have hpt : ∀ z z' : Phase,
      (∫ w, k w z * F w z' ∂μ) ^ 2 ≤ a₁ * ∫ w, k w z * (F w z') ^ 2 ∂μ := by
    intro z z'
    have hA := sdx_cs_weight (μ := μ) (κ := fun w => k w z) (f := fun w => F w z')
      (fun w => hk0 w z) (hk1 z) (B := B) (fun w => hkB w z) (hF1 z') (C := C)
      (fun w => hFB w z')
    have hnn : 0 ≤ ∫ w, k w z * (F w z') ^ 2 ∂μ :=
      integral_nonneg fun w => mul_nonneg (hk0 w z) (sq_nonneg _)
    exact hA.trans (mul_le_mul_of_nonneg_right (h₁ z) hnn)
  -- integrability of the outer integrands
  have hS2 : Measurable (fun q : Phase × Phase => (∫ w, k w q.1 * F w q.2 ∂μ) ^ 2) :=
    mS.pow_const 2
  have hS2b : ∀ q : Phase × Phase, |(∫ w, k w q.1 * F w q.2 ∂μ) ^ 2| ≤ (B * C) ^ 2 := fun q => by
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (hSb q) 2
  have hRaM : Measurable (fun q : Phase × Phase => a₁ * ∫ w, k w q.1 * (F w q.2) ^ 2 ∂μ) :=
    mR.const_mul a₁
  have hRab : ∀ q : Phase × Phase, |a₁ * ∫ w, k w q.1 * (F w q.2) ^ 2 ∂μ| ≤ |a₁| * (B * C ^ 2) :=
    fun q => by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hRb q) (abs_nonneg _)
  have hOut1 : Integrable (fun z : Phase => ∫ z', (∫ w, k w z * F w z' ∂μ) ^ 2 ∂μ) μ :=
    sdx_bdd_int (sdx_meas_int (f := fun z z' : Phase => (∫ w, k w z * F w z' ∂μ) ^ 2) hS2)
      (D := (B * C) ^ 2) (fun z => sdg_int_const_bound (fun z' => hS2b (z, z')))
  have hOut2 : Integrable (fun z : Phase => ∫ z', a₁ * ∫ w, k w z * (F w z') ^ 2 ∂μ ∂μ) μ :=
    sdx_bdd_int (sdx_meas_int (f := fun z z' : Phase => a₁ * ∫ w, k w z * (F w z') ^ 2 ∂μ) hRaM)
      (D := |a₁| * (B * C ^ 2)) (fun z => sdg_int_const_bound (fun z' => hRab (z, z')))
  -- Fubini: `∫ z ∫ z' R = ∫ w (∫ z k w z) G w`
  have E1 : ∀ z : Phase, ∫ z', ∫ w, k w z * (F w z') ^ 2 ∂μ ∂μ
      = ∫ w, k w z * ∫ z', (F w z') ^ 2 ∂μ ∂μ := by
    intro z
    have hint : Integrable (Function.uncurry (fun (z' w : Phase) => k w z * (F w z') ^ 2))
        (μ.prod μ) := by
      refine sdx_bdd_int2 (D := B * C ^ 2) ?_ (fun p => ?_)
      · exact ((hk1 z).comp measurable_snd).mul (hFswap.pow_const 2)
      · show |k p.2 z * (F p.2 p.1) ^ 2| ≤ B * C ^ 2
        rw [abs_mul, abs_pow]
        exact mul_le_mul (hkB p.2 z) (pow_le_pow_left₀ (abs_nonneg _) (hFB p.2 p.1) 2)
          (sq_nonneg _) hB0
    refine (integral_integral_swap hint).trans ?_
    simp only [integral_const_mul]
  have E2 : ∫ z, ∫ z', ∫ w, k w z * (F w z') ^ 2 ∂μ ∂μ ∂μ
      = ∫ w, (∫ z, k w z ∂μ) * ∫ z', (F w z') ^ 2 ∂μ ∂μ := by
    simp_rw [E1]
    have hint : Integrable (Function.uncurry (fun (z w : Phase) => k w z * ∫ z', (F w z') ^ 2 ∂μ))
        (μ.prod μ) := by
      refine sdx_bdd_int2 (D := B * C ^ 2) ?_ (fun p => ?_)
      · exact hkswap.mul (mG.comp measurable_snd)
      · show |k p.2 p.1 * ∫ z', (F p.2 z') ^ 2 ∂μ| ≤ B * C ^ 2
        rw [abs_mul]
        exact mul_le_mul (hkB p.2 p.1) (hGb p.2) (abs_nonneg _) hB0
    refine (integral_integral_swap hint).trans ?_
    simp only [integral_mul_const]
  -- the chain of inequalities
  have hMk : Measurable (fun w : Phase => ∫ z, k w z ∂μ) :=
    sdx_meas_int (f := fun (w z : Phase) => k w z) hkm
  have hI3 : Integrable (fun w : Phase => (∫ z, k w z ∂μ) * ∫ z', (F w z') ^ 2 ∂μ) μ :=
    sdx_bdd_int (hMk.mul mG) (D := B * C ^ 2) (fun w => by
      rw [abs_mul]
      exact mul_le_mul (sdg_int_const_bound (fun z => hkB w z)) (hGb w) (abs_nonneg _) hB0)
  have hI4 : Integrable (fun w : Phase => a₂ * ∫ z', (F w z') ^ 2 ∂μ) μ :=
    sdx_bdd_int (mG.const_mul a₂) (D := |a₂| * C ^ 2) (fun w => by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hGb w) (abs_nonneg _))
  calc ∫ z, ∫ z', (∫ w, k w z * F w z' ∂μ) ^ 2 ∂μ ∂μ
      ≤ ∫ z, ∫ z', a₁ * ∫ w, k w z * (F w z') ^ 2 ∂μ ∂μ ∂μ :=
        integral_mono hOut1 hOut2 (fun z => integral_mono
          (sdx_bdd_int (hS2.comp (measurable_const.prodMk measurable_id))
            (fun z' => hS2b (z, z')))
          (sdx_bdd_int (hRaM.comp (measurable_const.prodMk measurable_id))
            (fun z' => hRab (z, z')))
          (fun z' => hpt z z'))
    _ = a₁ * ∫ z, ∫ z', ∫ w, k w z * (F w z') ^ 2 ∂μ ∂μ ∂μ := by
        simp only [integral_const_mul]
    _ = a₁ * ∫ w, (∫ z, k w z ∂μ) * ∫ z', (F w z') ^ 2 ∂μ ∂μ := by rw [E2]
    _ ≤ a₁ * ∫ w, a₂ * ∫ z', (F w z') ^ 2 ∂μ ∂μ :=
        mul_le_mul_of_nonneg_left (integral_mono hI3 hI4 fun w =>
          mul_le_mul_of_nonneg_right (h₂ w) (hG0 w)) ha₁
    _ = a₁ * a₂ * ∫ w, ∫ z', (F w z') ^ 2 ∂μ ∂μ := by
        rw [integral_const_mul]
        ring

end RieszChaos.ProofsB
