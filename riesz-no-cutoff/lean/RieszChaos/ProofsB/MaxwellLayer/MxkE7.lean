module

public import RieszChaos.ProofsB.MaxwellLayer.MxkE6
public import RieszChaos.ProofsB.MaxwellLayer.MxkA

/-! # Long velocity kernel `P2`: weighted bounds, and the Cauchy-Schwarz step -/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology InnerProductSpace ENNReal

namespace RieszChaos.ProofsB.Mxw

/-- The total mass `∫ κ_L` of the long envelope at unit scale. -/
noncomputable def mxkJ : ℝ := ∫ u, mxkKL 1 u

lemma mxkKL_nonneg (τ : ℝ) (u : Pos) : 0 ≤ mxkKL τ u := by
  unfold mxkKL
  exact Set.indicator_nonneg (fun u _ => by positivity) u

lemma mxkJ_nonneg : 0 ≤ mxkJ := integral_nonneg fun u => mxkKL_nonneg 1 u

/-- Long-range weighted bound, uniform in the centre, with the `τ^{-1}` factor. -/
lemma mxk_GL {T : ℝ} {f : ℝ → Phase → ℝ} (h : PolyProfile T f) {A : ℝ} (hA : 0 ≤ A)
    (hpt : ∀ t ∈ profileTimeInterval T, ∀ z : Phase,
      f t z * (1 + ‖z.2‖) ^ (2 * (1 : ℕ)) ≤ A * (mxkPhi z.1 * mxkPhi z.2))
    {τ : ℝ} (hτ : 0 < τ) {t : ℝ} (ht : t ∈ profileTimeInterval T) (x : Pos) :
    ∫⁻ w : Phase, mxkWv w * ENNReal.ofReal (mxkKL τ (x - w.1)) ∂(vlasovMeasure f t)
      ≤ ENNReal.ofReal A * (ENNReal.ofReal (τ⁻¹ * mxkJ) * mxkI) := by
  have hm : Measurable (fun y : Pos => ENNReal.ofReal (mxkKL τ y)) :=
    ENNReal.measurable_ofReal.comp (mxkKL_measurable τ)
  have h1 := mxk_vel_G1 h hA hpt hm ht x
  refine h1.trans (le_of_eq ?_)
  simp only [mxk_tail_lintegral hτ]
  rfl

lemma mxk_P2_pt {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {CL : ℝ} (hCL0 : 0 ≤ CL)
    (hCL : ∀ (τ r : ℝ), 0 < r → 2 * r ≤ τ → ∀ y : Pos,
      ‖rieszKernel 2 y + gradient (Y χ τ r) y‖ ≤ CL * ‖y‖ ^ (-(2 : ℝ)))
    {τ r : ℝ} (hr : 0 < r) (h2r : 2 * r ≤ τ) (z w : Phase) :
    ENNReal.ofReal (mxkP2 χ τ r z w ^ 2) ≤ ENNReal.ofReal (CL ^ 2) *
      (mxkWv z * (mxkWv w * ENNReal.ofReal (mxkKL τ (z.1 - w.1)))) := by
  have hs := mxkP2_sq_le hχ hCL0 hCL hr h2r z w
  have hk := mxkKL_nonneg τ (z.1 - w.1)
  have hc : (0:ℝ) ≤ CL ^ 2 := sq_nonneg _
  have hsa : (0:ℝ) ≤ (1 + ‖z.2‖) ^ 2 := by positivity
  have hsb : (0:ℝ) ≤ (1 + ‖w.2‖) ^ 2 := by positivity
  calc ENNReal.ofReal (mxkP2 χ τ r z w ^ 2)
      ≤ ENNReal.ofReal (CL ^ 2 * ((1 + ‖z.2‖) ^ 2 * ((1 + ‖w.2‖) ^ 2 * mxkKL τ (z.1 - w.1)))) :=
        ENNReal.ofReal_le_ofReal (hs.trans (le_of_eq (by ring)))
    _ = ENNReal.ofReal (CL ^ 2) * (ENNReal.ofReal ((1 + ‖z.2‖) ^ 2) *
          (ENNReal.ofReal ((1 + ‖w.2‖) ^ 2) * ENNReal.ofReal (mxkKL τ (z.1 - w.1)))) := by
        rw [ENNReal.ofReal_mul hc, ENNReal.ofReal_mul hsa, ENNReal.ofReal_mul hsb]
    _ = ENNReal.ofReal (CL ^ 2) * (mxkWv z * (mxkWv w * ENNReal.ofReal (mxkKL τ (z.1 - w.1)))) := by
        simp only [mxkWv, mxk_sq_one]

/-- Row bound of the squared long velocity kernel. -/
lemma mxk_P2_row {T : ℝ} {f : ℝ → Phase → ℝ} (h : PolyProfile T f) {A : ℝ} (hA : 0 ≤ A)
    (hpt : ∀ t ∈ profileTimeInterval T, ∀ z : Phase,
      f t z * (1 + ‖z.2‖) ^ (2 * (1 : ℕ)) ≤ A * (mxkPhi z.1 * mxkPhi z.2))
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {CL : ℝ} (hCL0 : 0 ≤ CL)
    (hCL : ∀ (τ r : ℝ), 0 < r → 2 * r ≤ τ → ∀ y : Pos,
      ‖rieszKernel 2 y + gradient (Y χ τ r) y‖ ≤ CL * ‖y‖ ^ (-(2 : ℝ)))
    {τ r : ℝ} (hr : 0 < r) (h2r : 2 * r ≤ τ) {t : ℝ} (ht : t ∈ profileTimeInterval T) (z : Phase) :
    ∫⁻ w, ENNReal.ofReal (mxkP2 χ τ r z w ^ 2) ∂(vlasovMeasure f t) ≤
      ENNReal.ofReal (CL ^ 2) * (mxkWv z * (ENNReal.ofReal A *
        (ENNReal.ofReal (τ⁻¹ * mxkJ) * mxkI))) := by
  have hτ : 0 < τ := by linarith
  calc ∫⁻ w, ENNReal.ofReal (mxkP2 χ τ r z w ^ 2) ∂(vlasovMeasure f t)
      ≤ ∫⁻ w, ENNReal.ofReal (CL ^ 2) * (mxkWv z * (mxkWv w *
          ENNReal.ofReal (mxkKL τ (z.1 - w.1)))) ∂(vlasovMeasure f t) :=
        lintegral_mono (fun w => mxk_P2_pt hχ hCL0 hCL hr h2r z w)
    _ = ENNReal.ofReal (CL ^ 2) * (mxkWv z * ∫⁻ w, mxkWv w *
          ENNReal.ofReal (mxkKL τ (z.1 - w.1)) ∂(vlasovMeasure f t)) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_const_mul' _ _ (mxkWv_ne_top z)]
    _ ≤ _ := mul_le_mul' le_rfl (mul_le_mul' le_rfl (mxk_GL h hA hpt hτ ht z.1))

lemma mxk_GL_ne_top {A τ : ℝ} : ENNReal.ofReal A * (ENNReal.ofReal (τ⁻¹ * mxkJ) * mxkI) ≠ ⊤ :=
  ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top mxkI_lt_top.ne)

/-- The constant of the squared long velocity kernel bound, with the factor `τ^{-1}` removed. -/
noncomputable def mxkK2 (A CL : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (CL ^ 2) * (ENNReal.ofReal A * (mxkI * mxkI) *
    (ENNReal.ofReal A * (ENNReal.ofReal mxkJ * mxkI)))

lemma mxkK2_ne_top (A CL : ℝ) : mxkK2 A CL ≠ ⊤ := by
  unfold mxkK2
  have hI := mxkI_lt_top.ne
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top hI hI))
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hI)))

/-- The product integral of the squared long velocity kernel, of order `τ^{-1}`. -/
lemma mxk_P2_prod_lintegral {T : ℝ} {f : ℝ → Phase → ℝ} (h : PolyProfile T f) {A : ℝ} (hA : 0 ≤ A)
    (hpt : ∀ t ∈ profileTimeInterval T, ∀ z : Phase,
      f t z * (1 + ‖z.2‖) ^ (2 * (1 : ℕ)) ≤ A * (mxkPhi z.1 * mxkPhi z.2))
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {CL : ℝ} (hCL0 : 0 ≤ CL)
    (hCL : ∀ (τ r : ℝ), 0 < r → 2 * r ≤ τ → ∀ y : Pos,
      ‖rieszKernel 2 y + gradient (Y χ τ r) y‖ ≤ CL * ‖y‖ ^ (-(2 : ℝ)))
    {τ r : ℝ} (hr : 0 < r) (h2r : 2 * r ≤ τ) {t : ℝ} (ht : t ∈ profileTimeInterval T)
    [IsProbabilityMeasure (vlasovMeasure f t)] :
    ∫⁻ p, ENNReal.ofReal (mxkP2 χ τ r p.1 p.2 ^ 2) ∂((vlasovMeasure f t).prod (vlasovMeasure f t))
      ≤ ENNReal.ofReal τ⁻¹ * mxkK2 A CL := by
  have hτ : 0 < τ := by linarith
  have hF : Measurable (fun p : Phase × Phase => ENNReal.ofReal (mxkP2 χ τ r p.1 p.2 ^ 2)) :=
    ENNReal.measurable_ofReal.comp ((mxkP2_measurable χ τ r).pow_const 2)
  rw [lintegral_prod _ hF.aemeasurable]
  have hM := mxk_vel_mass h hA hpt ht
  calc ∫⁻ z, ∫⁻ w, ENNReal.ofReal (mxkP2 χ τ r (z, w).1 (z, w).2 ^ 2) ∂(vlasovMeasure f t)
        ∂(vlasovMeasure f t)
      ≤ ∫⁻ z, ENNReal.ofReal (CL ^ 2) * (mxkWv z * (ENNReal.ofReal A *
          (ENNReal.ofReal (τ⁻¹ * mxkJ) * mxkI))) ∂(vlasovMeasure f t) :=
        lintegral_mono (fun z => mxk_P2_row h hA hpt hχ hCL0 hCL hr h2r ht z)
    _ = ENNReal.ofReal (CL ^ 2) * ((∫⁻ z, mxkWv z ∂(vlasovMeasure f t)) *
          (ENNReal.ofReal A * (ENNReal.ofReal (τ⁻¹ * mxkJ) * mxkI))) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_mul_const' _ _ mxk_GL_ne_top]
    _ ≤ ENNReal.ofReal (CL ^ 2) * ((ENNReal.ofReal A * (mxkI * mxkI)) *
          (ENNReal.ofReal A * (ENNReal.ofReal (τ⁻¹ * mxkJ) * mxkI))) :=
        mul_le_mul' le_rfl (mul_le_mul' hM le_rfl)
    _ = ENNReal.ofReal τ⁻¹ * mxkK2 A CL := by
        unfold mxkK2
        rw [ENNReal.ofReal_mul (inv_nonneg.mpr hτ.le)]
        ring

/-- Integrability of the long velocity kernel, with the bound `c2 τ^{-1}` on its second moment. -/
lemma mxk_P2_summary {T : ℝ} {f : ℝ → Phase → ℝ} (h : PolyProfile T f) {A : ℝ} (hA : 0 ≤ A)
    (hpt : ∀ t ∈ profileTimeInterval T, ∀ z : Phase,
      f t z * (1 + ‖z.2‖) ^ (2 * (1 : ℕ)) ≤ A * (mxkPhi z.1 * mxkPhi z.2))
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {CL : ℝ} (hCL0 : 0 ≤ CL)
    (hCL : ∀ (τ r : ℝ), 0 < r → 2 * r ≤ τ → ∀ y : Pos,
      ‖rieszKernel 2 y + gradient (Y χ τ r) y‖ ≤ CL * ‖y‖ ^ (-(2 : ℝ)))
    {τ r : ℝ} (hr : 0 < r) (h2r : 2 * r ≤ τ) {t : ℝ} (ht : t ∈ profileTimeInterval T)
    [IsProbabilityMeasure (vlasovMeasure f t)] :
    Integrable (fun p : Phase × Phase => mxkP2 χ τ r p.1 p.2 ^ 2)
        ((vlasovMeasure f t).prod (vlasovMeasure f t)) ∧
      ∫ p, mxkP2 χ τ r p.1 p.2 ^ 2 ∂((vlasovMeasure f t).prod (vlasovMeasure f t))
        ≤ (mxkK2 A CL).toReal * τ⁻¹ := by
  have hτ : 0 < τ := by linarith
  have hbd := mxk_P2_prod_lintegral h hA hpt hχ hCL0 hCL hr h2r ht
  have hfin : ∫⁻ p, ENNReal.ofReal (mxkP2 χ τ r p.1 p.2 ^ 2)
      ∂((vlasovMeasure f t).prod (vlasovMeasure f t)) < ⊤ :=
    lt_of_le_of_lt hbd (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (lt_top_iff_ne_top.mpr (mxkK2_ne_top A CL)))
  have hI : Integrable (fun p : Phase × Phase => mxkP2 χ τ r p.1 p.2 ^ 2)
      ((vlasovMeasure f t).prod (vlasovMeasure f t)) := by
    refine ⟨((mxkP2_measurable χ τ r).pow_const 2).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_norm]
    refine lt_of_eq_of_lt (lintegral_congr fun p => ?_) hfin
    show ENNReal.ofReal ‖mxkP2 χ τ r p.1 p.2 ^ 2‖ = _
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  refine ⟨hI, ?_⟩
  have heq := ofReal_integral_eq_lintegral_ofReal hI (ae_of_all _ fun p => sq_nonneg _)
  have hle : ENNReal.ofReal (∫ p, mxkP2 χ τ r p.1 p.2 ^ 2 ∂((vlasovMeasure f t).prod (vlasovMeasure f t)))
      ≤ ENNReal.ofReal ((mxkK2 A CL).toReal * τ⁻¹) := by
    rw [heq, ENNReal.ofReal_mul ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal (mxkK2_ne_top A CL), mul_comm]
    exact hbd
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg ENNReal.toReal_nonneg (inv_nonneg.mpr hτ.le))).mp hle

/-- Row integrability of the squared long kernel, uniform in the first argument. -/
lemma mxk_P2_row_int {T : ℝ} {f : ℝ → Phase → ℝ} (h : PolyProfile T f) {A : ℝ} (hA : 0 ≤ A)
    (hpt : ∀ t ∈ profileTimeInterval T, ∀ z : Phase,
      f t z * (1 + ‖z.2‖) ^ (2 * (1 : ℕ)) ≤ A * (mxkPhi z.1 * mxkPhi z.2))
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {CL : ℝ} (hCL0 : 0 ≤ CL)
    (hCL : ∀ (τ r : ℝ), 0 < r → 2 * r ≤ τ → ∀ y : Pos,
      ‖rieszKernel 2 y + gradient (Y χ τ r) y‖ ≤ CL * ‖y‖ ^ (-(2 : ℝ)))
    {τ r : ℝ} (hr : 0 < r) (h2r : 2 * r ≤ τ) {t : ℝ} (ht : t ∈ profileTimeInterval T) (z : Phase) :
    Integrable (fun w => mxkP2 χ τ r z w ^ 2) (vlasovMeasure f t) := by
  refine ⟨((mxkP2_measurable χ τ r).comp (measurable_const.prodMk measurable_id)).pow_const 2
    |>.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun w => sq_nonneg _)]
  have hτ : 0 < τ := by linarith
  refine lt_of_le_of_lt (mxk_P2_row h hA hpt hχ hCL0 hCL hr h2r ht z) ?_
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (ENNReal.mul_lt_top (ENNReal.ofReal_lt_top) (lt_top_iff_ne_top.mpr mxk_GL_ne_top))

/-- Cauchy-Schwarz for a probability measure: the squared mean of `|g|` is at most the mean of `g^2`. -/
lemma mxk_cs {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
    {g : α → ℝ} (hg : Integrable g μ) (hg2 : Integrable (fun x => g x ^ 2) μ) :
    (∫ x, |g x| ∂μ) ^ 2 ≤ ∫ x, g x ^ 2 ∂μ := by
  have hG : Integrable (fun x => |g x|) μ := hg.abs
  set a := ∫ x, |g x| ∂μ with ha
  have h0 : 0 ≤ ∫ x, (|g x| - a) ^ 2 ∂μ := integral_nonneg fun x => sq_nonneg _
  have hexp : ∀ x, (|g x| - a) ^ 2 = g x ^ 2 - (2 * a) * |g x| + a ^ 2 := by
    intro x
    rw [sub_sq, sq_abs]
    ring
  have i1 : Integrable (fun x => g x ^ 2 - (2 * a) * |g x|) μ := hg2.sub (hG.const_mul _)
  have i2 : Integrable (fun x : α => (2 * a) * |g x|) μ := hG.const_mul _
  have e : ∫ x, (|g x| - a) ^ 2 ∂μ = ∫ x, g x ^ 2 ∂μ - a ^ 2 := by
    simp_rw [hexp]
    rw [integral_add i1 (integrable_const _), integral_sub hg2 i2, integral_const_mul,
      integral_const]
    simp only [probReal_univ, one_smul, mul_one, ← ha]
    ring
  linarith

end RieszChaos.ProofsB.Mxw
