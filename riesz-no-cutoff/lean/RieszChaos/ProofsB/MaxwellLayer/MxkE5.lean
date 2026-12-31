module

public import RieszChaos.ProofsB.MaxwellLayer.MxkE4
public import RieszChaos.ProofsB.MaxwellLayer.MxkE2

/-! # Weighted integral bounds for the short velocity pair kernel `P1` -/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology InnerProductSpace ENNReal

namespace RieszChaos.ProofsB.Mxw

lemma mxkKS_measurable (r : ℝ) : Measurable (mxkKS r) :=
  Measurable.indicator (measurable_norm.pow_const _) measurableSet_closedBall

lemma mxkKL_measurable (τ : ℝ) : Measurable (mxkKL τ) :=
  Measurable.indicator (measurable_norm.pow_const _) (measurableSet_le measurable_const measurable_norm)

lemma mxk_sq_one (x : ℝ) : x ^ (2 * (1 : ℕ)) = x ^ 2 := by norm_num

lemma mxkWv_one_le (w : Phase) : 1 ≤ mxkWv w := by
  unfold mxkWv
  exact ENNReal.one_le_ofReal.mpr (one_le_pow₀ (by linarith [norm_nonneg w.2]))

lemma mxkWv_ne_top (w : Phase) : mxkWv w ≠ ⊤ := by
  unfold mxkWv; exact ENNReal.ofReal_ne_top

lemma mxkWv_measurable : Measurable mxkWv :=
  ((measurable_const.add (measurable_snd.norm)).pow_const _).ennreal_ofReal

/-- Total weighted mass of the Vlasov measure, uniform in the time. -/
lemma mxk_vel_mass {T : ℝ} {f : ℝ → Phase → ℝ} (h : PolyProfile T f) {A : ℝ} (hA : 0 ≤ A)
    (hpt : ∀ t ∈ profileTimeInterval T, ∀ z : Phase,
      f t z * (1 + ‖z.2‖) ^ (2 * (1 : ℕ)) ≤ A * (mxkPhi z.1 * mxkPhi z.2))
    {t : ℝ} (ht : t ∈ profileTimeInterval T) :
    ∫⁻ z, mxkWv z ∂(vlasovMeasure f t) ≤ ENNReal.ofReal A * (mxkI * mxkI) := by
  have hm := mxk_meas_of_cont h ht
  rw [mxk_vlasov_lintegral hm _ mxkWv_measurable]
  calc ∫⁻ z, ENNReal.ofReal (f t z) * mxkWv z
      ≤ ∫⁻ z : Phase, ENNReal.ofReal A * (ENNReal.ofReal (mxkPhi z.1) * ENNReal.ofReal (mxkPhi z.2)) := by
        apply lintegral_mono
        intro z
        dsimp only [mxkWv]
        rw [← ENNReal.ofReal_mul (h.positive t ht z).le, ← ENNReal.ofReal_mul (mxkPhi_nonneg z.1),
          ← ENNReal.ofReal_mul hA]
        exact ENNReal.ofReal_le_ofReal (hpt t ht z)
    _ = ENNReal.ofReal A * (mxkI * mxkI) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, Measure.volume_eq_prod]
        congr 1
        exact lintegral_prod_mul
          (f := fun x : Pos => ENNReal.ofReal (mxkPhi x))
          (g := fun y : Pos => ENNReal.ofReal (mxkPhi y))
          ((ENNReal.measurable_ofReal.comp mxkPhi_measurable).aemeasurable)
          ((ENNReal.measurable_ofReal.comp mxkPhi_measurable).aemeasurable)

/-- Short-range weighted bound, uniform in the centre, with the `r`-linear constant. -/
lemma mxk_GS {T : ℝ} {f : ℝ → Phase → ℝ} (h : PolyProfile T f) {A : ℝ} (hA : 0 ≤ A)
    (hpt : ∀ t ∈ profileTimeInterval T, ∀ z : Phase,
      f t z * (1 + ‖z.2‖) ^ (2 * (1 : ℕ)) ≤ A * (mxkPhi z.1 * mxkPhi z.2))
    {r : ℝ} (hr : 0 < r) {t : ℝ} (ht : t ∈ profileTimeInterval T) (x : Pos) :
    ∫⁻ w : Phase, mxkWv w * ENNReal.ofReal (mxkKS r (x - w.1)) ∂(vlasovMeasure f t)
      ≤ ENNReal.ofReal A * (ENNReal.ofReal (12 * Real.pi) * mxkI) * ENNReal.ofReal r := by
  have hm : Measurable (fun y : Pos => ENNReal.ofReal (mxkKS r y)) :=
    ENNReal.measurable_ofReal.comp (mxkKS_measurable r)
  have h1 := mxk_vel_G1 h hA hpt hm ht x
  calc _ ≤ ENNReal.ofReal A * ((∫⁻ y, ENNReal.ofReal (mxkKS r y)) * mxkI) := h1
    _ ≤ ENNReal.ofReal A * (ENNReal.ofReal (12 * Real.pi * r) * mxkI) := by
        gcongr
        exact mxk_KS_lintegral hr
    _ = ENNReal.ofReal A * (ENNReal.ofReal (12 * Real.pi) * mxkI) * ENNReal.ofReal r := by
        rw [show 12 * Real.pi * r = (12 * Real.pi) * r from rfl,
          ENNReal.ofReal_mul (by positivity : (0:ℝ) ≤ 12 * Real.pi)]
        ring

/-- The unweighted kernel integral is controlled by the weighted one. -/
lemma mxk_kappa_le {T : ℝ} {f : ℝ → Phase → ℝ} (h : PolyProfile T f) {A : ℝ} (hA : 0 ≤ A)
    (hpt : ∀ t ∈ profileTimeInterval T, ∀ z : Phase,
      f t z * (1 + ‖z.2‖) ^ (2 * (1 : ℕ)) ≤ A * (mxkPhi z.1 * mxkPhi z.2))
    {r : ℝ} (hr : 0 < r) {t : ℝ} (ht : t ∈ profileTimeInterval T) (x : Pos) :
    ∫⁻ w : Phase, ENNReal.ofReal (mxkKS r (x - w.1)) ∂(vlasovMeasure f t)
      ≤ ENNReal.ofReal A * (ENNReal.ofReal (12 * Real.pi) * mxkI) * ENNReal.ofReal r := by
  refine le_trans ?_ (mxk_GS h hA hpt hr ht x)
  apply lintegral_mono
  intro w
  exact le_mul_of_one_le_left zero_le (mxkWv_one_le w)

lemma mxk_GS_ne_top {A r : ℝ} : ENNReal.ofReal A * (ENNReal.ofReal (12 * Real.pi) * mxkI) *
    ENNReal.ofReal r ≠ ⊤ :=
  ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top mxkI_lt_top.ne)) ENNReal.ofReal_ne_top

/-- Pointwise bound of the short velocity kernel by weighted envelopes. -/
lemma mxk_P1_pt {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {CL : ℝ} (hCL0 : 0 ≤ CL)
    (hCL : ∀ (τ r : ℝ), 0 < r → 2 * r ≤ τ → ∀ y : Pos,
      ‖rieszKernel 2 y + gradient (Y χ τ r) y‖ ≤ CL * ‖y‖ ^ (-(2 : ℝ)))
    {τ r : ℝ} (hr : 0 < r) (h2r : 2 * r ≤ τ) (z w : Phase) :
    ENNReal.ofReal |mxkP1 χ τ r z w| ≤ ENNReal.ofReal (CL / 2) *
      (mxkWv z * ENNReal.ofReal (mxkKS r (z.1 - w.1)) +
        mxkWv w * ENNReal.ofReal (mxkKS r (z.1 - w.1))) := by
  have hb := mxkP1_norm_le hχ hCL0 hCL hr h2r z w
  have hK := mxkKS_nonneg r (z.1 - w.1)
  have hc : (0:ℝ) ≤ CL / 2 := by positivity
  have hsa : (0:ℝ) ≤ (1 + ‖z.2‖) ^ 2 := by positivity
  have hsb : (0:ℝ) ≤ (1 + ‖w.2‖) ^ 2 := by positivity
  have hreal : |mxkP1 χ τ r z w| ≤ CL / 2 *
      ((1 + ‖z.2‖) ^ 2 * mxkKS r (z.1 - w.1) + (1 + ‖w.2‖) ^ 2 * mxkKS r (z.1 - w.1)) := by
    refine hb.trans ?_
    nlinarith [mul_nonneg (mul_nonneg hCL0 hK) (sq_nonneg ((1 + ‖z.2‖) - (1 + ‖w.2‖)))]
  calc ENNReal.ofReal |mxkP1 χ τ r z w|
      ≤ ENNReal.ofReal (CL / 2 *
        ((1 + ‖z.2‖) ^ 2 * mxkKS r (z.1 - w.1) + (1 + ‖w.2‖) ^ 2 * mxkKS r (z.1 - w.1))) :=
        ENNReal.ofReal_le_ofReal hreal
    _ = ENNReal.ofReal (CL / 2) * (ENNReal.ofReal ((1 + ‖z.2‖) ^ 2) * ENNReal.ofReal (mxkKS r (z.1 - w.1)) +
        ENNReal.ofReal ((1 + ‖w.2‖) ^ 2) * ENNReal.ofReal (mxkKS r (z.1 - w.1))) := by
        rw [ENNReal.ofReal_mul hc, ENNReal.ofReal_add (mul_nonneg hsa hK) (mul_nonneg hsb hK),
          ENNReal.ofReal_mul hsa, ENNReal.ofReal_mul hsb]
    _ = ENNReal.ofReal (CL / 2) * (mxkWv z * ENNReal.ofReal (mxkKS r (z.1 - w.1)) +
        mxkWv w * ENNReal.ofReal (mxkKS r (z.1 - w.1))) := by
        simp only [mxkWv, mxk_sq_one]

/-- Row bound of the short velocity kernel for a fixed first argument. -/
lemma mxk_P1_row {T : ℝ} {f : ℝ → Phase → ℝ} (h : PolyProfile T f) {A : ℝ} (hA : 0 ≤ A)
    (hpt : ∀ t ∈ profileTimeInterval T, ∀ z : Phase,
      f t z * (1 + ‖z.2‖) ^ (2 * (1 : ℕ)) ≤ A * (mxkPhi z.1 * mxkPhi z.2))
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {CL : ℝ} (hCL0 : 0 ≤ CL)
    (hCL : ∀ (τ r : ℝ), 0 < r → 2 * r ≤ τ → ∀ y : Pos,
      ‖rieszKernel 2 y + gradient (Y χ τ r) y‖ ≤ CL * ‖y‖ ^ (-(2 : ℝ)))
    {τ r : ℝ} (hr : 0 < r) (h2r : 2 * r ≤ τ) {t : ℝ} (ht : t ∈ profileTimeInterval T) (z : Phase) :
    ∫⁻ w, ENNReal.ofReal |mxkP1 χ τ r z w| ∂(vlasovMeasure f t) ≤
      ENNReal.ofReal (CL / 2) * (mxkWv z * (ENNReal.ofReal A * (ENNReal.ofReal (12 * Real.pi) * mxkI) *
        ENNReal.ofReal r) + (ENNReal.ofReal A * (ENNReal.ofReal (12 * Real.pi) * mxkI) *
        ENNReal.ofReal r)) := by
  set G := ENNReal.ofReal A * (ENNReal.ofReal (12 * Real.pi) * mxkI) * ENNReal.ofReal r with hG
  have hκm : Measurable (fun w : Phase => ENNReal.ofReal (mxkKS r (z.1 - w.1))) :=
    ENNReal.measurable_ofReal.comp ((mxkKS_measurable r).comp (measurable_const.sub measurable_fst))
  have hWκ : Measurable (fun w : Phase => mxkWv z * ENNReal.ofReal (mxkKS r (z.1 - w.1))) :=
    measurable_const.mul hκm
  have hWκ' : Measurable (fun w : Phase => mxkWv w * ENNReal.ofReal (mxkKS r (z.1 - w.1))) :=
    (mxkWv_measurable.comp measurable_id).mul hκm
  calc ∫⁻ w, ENNReal.ofReal |mxkP1 χ τ r z w| ∂(vlasovMeasure f t)
      ≤ ∫⁻ w, ENNReal.ofReal (CL / 2) * (mxkWv z * ENNReal.ofReal (mxkKS r (z.1 - w.1)) +
          mxkWv w * ENNReal.ofReal (mxkKS r (z.1 - w.1))) ∂(vlasovMeasure f t) :=
        lintegral_mono (fun w => mxk_P1_pt hχ hCL0 hCL hr h2r z w)
    _ = ENNReal.ofReal (CL / 2) * ((∫⁻ w, mxkWv z * ENNReal.ofReal (mxkKS r (z.1 - w.1))
          ∂(vlasovMeasure f t)) + ∫⁻ w, mxkWv w * ENNReal.ofReal (mxkKS r (z.1 - w.1))
          ∂(vlasovMeasure f t)) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left hWκ]
    _ ≤ ENNReal.ofReal (CL / 2) * (mxkWv z * G + G) := by
        refine mul_le_mul' le_rfl (add_le_add ?_ ?_)
        · rw [lintegral_const_mul' _ _ (mxkWv_ne_top z)]
          exact mul_le_mul' le_rfl (mxk_kappa_le h hA hpt hr ht z.1)
        · exact mxk_GS h hA hpt hr ht z.1

end RieszChaos.ProofsB.Mxw
