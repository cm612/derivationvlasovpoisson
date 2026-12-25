module

public import ChaosF.Setting.Basic
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Calculus.Deriv.Comp

/-! # Thermal part, B1: the core potential `V_eps` (TeX `I:thermal`, L11757).

With `g = coreProfile zeta` (so that `coreForce zeta eps x = (eps^-2 g(|x|/eps)) (x/|x|)`), the potential is
`V_eps(x) = eps^-1 int_{|x|/eps}^infty g(r) dr`.  Facts proved here: `V_eps >= 0`, `V_eps <= C/eps`,
`V_eps(x) <= 1/|x|`, `V_eps(x) = 1/|x|` for `|x| >= eps`, and `V_eps` is differentiable with
`grad V_eps = -coreForce zeta eps`, in the form `HasFDerivAt V (innerSL (-coreForce)) x`. -/

@[expose] public section

namespace ChaosF

open MeasureTheory Set
open scoped ContDiff

/-- The core potential `V_eps(x) = eps^-1 int_{|x|/eps}^infty g(r) dr`, `g = coreProfile zeta`. -/
noncomputable def thb_V (ζ : ℝ → ℝ) (ε : ℝ) (x : Pos) : ℝ :=
  ε⁻¹ * ∫ r in Ioi (‖x‖ / ε), coreProfile ζ r

lemma thb_sigma_bounds : 0 < sigmaStar ∧ sigmaStar < 1 := by
  unfold sigmaStar eta
  norm_num

lemma thb_pow_m2 {r : ℝ} (hr : 0 < r) : r ^ (-2 : ℝ) = (r ^ 2)⁻¹ := by
  rw [Real.rpow_neg hr.le, Real.rpow_two]

lemma thb_eps_pow_m2 {ε : ℝ} (hε : 0 < ε) : ε ^ (-2 : ℝ) = ε⁻¹ * ε⁻¹ := by
  rw [thb_pow_m2 hε, sq, mul_inv]

lemma thb_g_nonneg {ζ : ℝ → ℝ} (hζ : Cutoff ζ) {r : ℝ} (hr : 0 < r) : 0 ≤ coreProfile ζ r := by
  obtain ⟨h0, h1⟩ := hζ.mem_Icc r hr.le
  unfold coreProfile
  exact add_nonneg (mul_nonneg h0 (Real.rpow_nonneg hr.le _))
    (mul_nonneg (sub_nonneg.2 h1) (Real.rpow_nonneg hr.le _))

lemma thb_g_le_sq {ζ : ℝ → ℝ} (hζ : Cutoff ζ) {r : ℝ} (hr : 0 < r) : coreProfile ζ r ≤ r ^ (-2 : ℝ) := by
  obtain ⟨h0, h1⟩ := hζ.mem_Icc r hr.le
  unfold coreProfile
  rcases le_total r 1 with hr1 | hr1
  · have h : r ^ (1 - sigmaStar) ≤ r ^ (-2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge hr hr1 (by linarith [thb_sigma_bounds.1, thb_sigma_bounds.2])
    nlinarith [mul_nonneg h0 (sub_nonneg.2 h)]
  · rw [hζ.zero_of_ge r hr1]
    simp

lemma thb_g_eq_sq {ζ : ℝ → ℝ} (hζ : Cutoff ζ) {r : ℝ} (hr : 1 ≤ r) : coreProfile ζ r = r ^ (-2 : ℝ) := by
  unfold coreProfile
  rw [hζ.zero_of_ge r hr]
  simp

lemma thb_g_le_two {ζ : ℝ → ℝ} (hζ : Cutoff ζ) {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) :
    coreProfile ζ r ≤ 2 := by
  obtain ⟨h0, h1⟩ := hζ.mem_Icc r hr.le
  unfold coreProfile
  have ha : r ^ (1 - sigmaStar) ≤ 1 :=
    Real.rpow_le_one hr.le hr1 (by linarith [thb_sigma_bounds.1, thb_sigma_bounds.2])
  have ha0 : 0 ≤ r ^ (1 - sigmaStar) := Real.rpow_nonneg hr.le _
  rcases le_total r (3 / 4) with h34 | h34
  · rw [hζ.one_of_le r hr.le h34]
    linarith
  · have hb : r ^ (-2 : ℝ) ≤ 2 := by
      rw [thb_pow_m2 hr, inv_eq_one_div, div_le_iff₀ (by positivity)]
      nlinarith
    nlinarith [mul_nonneg h0 (sub_nonneg.2 ha), mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 hb),
      mul_nonneg (sub_nonneg.2 h1) (Real.rpow_nonneg hr.le (-2:ℝ))]

lemma thb_g_contOn {ζ : ℝ → ℝ} (hζ : Cutoff ζ) : ContinuousOn (coreProfile ζ) (Ioi 0) := by
  have hc : ContinuousOn ζ (Ioi 0) :=
    hζ.smooth.continuousOn.mono (fun r hr => Set.mem_Ici.2 (le_of_lt hr))
  have h1 : ContinuousOn (fun r : ℝ => r ^ (1 - sigmaStar)) (Ioi 0) :=
    continuousOn_id.rpow_const (fun r hr => Or.inl (ne_of_gt hr))
  have h2 : ContinuousOn (fun r : ℝ => r ^ (-2 : ℝ)) (Ioi 0) :=
    continuousOn_id.rpow_const (fun r hr => Or.inl (ne_of_gt hr))
  unfold coreProfile
  exact (hc.mul h1).add ((continuousOn_const.sub hc).mul h2)

lemma thb_g_integrableOn_Ioi {ζ : ℝ → ℝ} (hζ : Cutoff ζ) {s : ℝ} (hs : 0 < s) :
    IntegrableOn (coreProfile ζ) (Ioi s) := by
  refine Integrable.mono' (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hs) ?_ ?_
  · exact ((thb_g_contOn hζ).mono (fun r hr => lt_trans hs hr)).aestronglyMeasurable measurableSet_Ioi
  · refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun r hr => ?_)
    have hr0 : 0 < r := lt_trans hs hr
    rw [Real.norm_of_nonneg (thb_g_nonneg hζ hr0)]
    exact thb_g_le_sq hζ hr0

lemma thb_g_integrableOn_Ioi0 {ζ : ℝ → ℝ} (hζ : Cutoff ζ) : IntegrableOn (coreProfile ζ) (Ioi 0) := by
  rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]
  refine IntegrableOn.union ?_ (thb_g_integrableOn_Ioi hζ one_pos)
  refine Integrable.mono' (g := fun _ => (2 : ℝ)) (integrableOn_const (by simp)) ?_ ?_
  · exact ((thb_g_contOn hζ).mono Ioc_subset_Ioi_self).aestronglyMeasurable measurableSet_Ioc
  · refine (ae_restrict_iff' measurableSet_Ioc).2 (Filter.Eventually.of_forall fun r hr => ?_)
    rw [Real.norm_of_nonneg (thb_g_nonneg hζ hr.1)]
    exact thb_g_le_two hζ hr.1 hr.2

lemma thb_tail_nonneg {ζ : ℝ → ℝ} (hζ : Cutoff ζ) {s : ℝ} (hs : 0 ≤ s) :
    0 ≤ ∫ r in Ioi s, coreProfile ζ r :=
  setIntegral_nonneg measurableSet_Ioi (fun _ hr => thb_g_nonneg hζ (lt_of_le_of_lt hs hr))

lemma thb_tail_le_inv {ζ : ℝ → ℝ} (hζ : Cutoff ζ) {s : ℝ} (hs : 0 < s) :
    ∫ r in Ioi s, coreProfile ζ r ≤ s⁻¹ := by
  have hsq : ∫ r in Ioi s, r ^ (-2 : ℝ) = s⁻¹ := by
    rw [integral_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hs,
      show (-2 : ℝ) + 1 = -1 by norm_num, Real.rpow_neg_one]
    ring
  rw [← hsq]
  exact setIntegral_mono_on (thb_g_integrableOn_Ioi hζ hs)
    (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hs) measurableSet_Ioi
    (fun r hr => thb_g_le_sq hζ (lt_trans hs hr))

lemma thb_tail_eq_sq {ζ : ℝ → ℝ} (hζ : Cutoff ζ) {s : ℝ} (hs : 1 ≤ s) :
    ∫ r in Ioi s, coreProfile ζ r = s⁻¹ := by
  have hs0 : 0 < s := lt_of_lt_of_le one_pos hs
  rw [setIntegral_congr_fun measurableSet_Ioi (fun r hr => thb_g_eq_sq hζ (le_trans hs (le_of_lt hr)))]
  rw [integral_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hs0,
    show (-2 : ℝ) + 1 = -1 by norm_num, Real.rpow_neg_one]
  ring

lemma thb_tail_split {ζ : ℝ → ℝ} (hζ : Cutoff ζ) {s : ℝ} (hs : 0 ≤ s) :
    ∫ r in Ioi s, coreProfile ζ r = (∫ r in Ioi 0, coreProfile ζ r) - ∫ r in (0 : ℝ)..s, coreProfile ζ r := by
  have h0 := thb_g_integrableOn_Ioi0 hζ
  have hIoc : IntegrableOn (coreProfile ζ) (Ioc 0 s) := h0.mono_set Ioc_subset_Ioi_self
  have hIoiS : IntegrableOn (coreProfile ζ) (Ioi s) := h0.mono_set (Ioi_subset_Ioi hs)
  have hdisj : Disjoint (Ioc 0 s) (Ioi s) :=
    Set.disjoint_left.2 fun r h1 h2 => absurd h1.2 (not_le.2 h2)
  have hu := MeasureTheory.setIntegral_union hdisj measurableSet_Ioi hIoc hIoiS
  rw [Ioc_union_Ioi_eq_Ioi hs] at hu
  rw [intervalIntegral.integral_of_le hs]
  linarith

lemma thb_tail_hasDerivAt {ζ : ℝ → ℝ} (hζ : Cutoff ζ) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (fun u => ∫ r in Ioi u, coreProfile ζ r) (-coreProfile ζ s) s := by
  have hint : IntervalIntegrable (coreProfile ζ) volume 0 s :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hs.le).2
      ((thb_g_integrableOn_Ioi0 hζ).mono_set Ioc_subset_Ioi_self)
  have hmeas : StronglyMeasurableAtFilter (coreProfile ζ) (nhds s) volume :=
    (thb_g_contOn hζ).stronglyMeasurableAtFilter isOpen_Ioi s hs
  have hcont : ContinuousAt (coreProfile ζ) s := (thb_g_contOn hζ).continuousAt (Ioi_mem_nhds hs)
  have hP := intervalIntegral.integral_hasDerivAt_right hint hmeas hcont
  have h2 := (hasDerivAt_const s (∫ r in Ioi (0 : ℝ), coreProfile ζ r)).sub hP
  refine (h2.congr_deriv (by ring)).congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hs] with u hu
  exact thb_tail_split hζ (le_of_lt hu)

lemma thb_radial_hasDerivAt {ζ : ℝ → ℝ} (hζ : Cutoff ζ) {ε ρ : ℝ} (hε : 0 < ε) (hρ : 0 < ρ) :
    HasDerivAt (fun τ : ℝ => ε⁻¹ * ∫ r in Ioi (τ / ε), coreProfile ζ r)
      (ε⁻¹ * (-coreProfile ζ (ρ / ε) * (1 / ε))) ρ := by
  have h1 := (thb_tail_hasDerivAt hζ (div_pos hρ hε)).comp ρ ((hasDerivAt_id ρ).div_const ε)
  exact h1.const_mul ε⁻¹

lemma thb_V_nonneg {ζ : ℝ → ℝ} (hζ : Cutoff ζ) {ε : ℝ} (hε : 0 < ε) (x : Pos) : 0 ≤ thb_V ζ ε x :=
  mul_nonneg (inv_nonneg.2 hε.le) (thb_tail_nonneg hζ (div_nonneg (norm_nonneg x) hε.le))

lemma thb_V_le_inv {ζ : ℝ → ℝ} (hζ : Cutoff ζ) {ε : ℝ} (hε : 0 < ε) {x : Pos} (hx : x ≠ 0) :
    thb_V ζ ε x ≤ ‖x‖⁻¹ := by
  have hn : 0 < ‖x‖ := norm_pos_iff.2 hx
  have ha : 0 < ‖x‖ / ε := div_pos hn hε
  calc thb_V ζ ε x ≤ ε⁻¹ * (‖x‖ / ε)⁻¹ :=
        mul_le_mul_of_nonneg_left (thb_tail_le_inv hζ ha) (inv_nonneg.2 hε.le)
    _ = ‖x‖⁻¹ := by field_simp

lemma thb_V_le_C {ζ : ℝ → ℝ} (hζ : Cutoff ζ) {ε : ℝ} (hε : 0 < ε) (x : Pos) :
    thb_V ζ ε x ≤ (∫ r in Ioi (0 : ℝ), coreProfile ζ r) / ε := by
  have ha : 0 ≤ ‖x‖ / ε := div_nonneg (norm_nonneg x) hε.le
  have hle : ∫ r in Ioi (‖x‖ / ε), coreProfile ζ r ≤ ∫ r in Ioi (0 : ℝ), coreProfile ζ r :=
    setIntegral_mono_set (thb_g_integrableOn_Ioi0 hζ)
      ((ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun r hr => thb_g_nonneg hζ hr))
      (Filter.Eventually.of_forall fun r hr => Ioi_subset_Ioi ha hr)
  calc thb_V ζ ε x = ε⁻¹ * ∫ r in Ioi (‖x‖ / ε), coreProfile ζ r := rfl
    _ ≤ ε⁻¹ * ∫ r in Ioi (0 : ℝ), coreProfile ζ r := mul_le_mul_of_nonneg_left hle (inv_nonneg.2 hε.le)
    _ = (∫ r in Ioi (0 : ℝ), coreProfile ζ r) / ε := (div_eq_inv_mul _ _).symm

lemma thb_V_eq_inv {ζ : ℝ → ℝ} (hζ : Cutoff ζ) {ε : ℝ} (hε : 0 < ε) {x : Pos} (hx : ε ≤ ‖x‖) :
    thb_V ζ ε x = ‖x‖⁻¹ := by
  have ha : 1 ≤ ‖x‖ / ε := (le_div_iff₀ hε).2 (by linarith)
  unfold thb_V
  rw [thb_tail_eq_sq hζ ha, inv_div]
  field_simp

end ChaosF
