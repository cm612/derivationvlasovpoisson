module

public import ChaosF.Final.Proofs.ThbK

/-! # Thermal part, B4 (b): the remainder `G = V_eps - W_r`, pointwise and row bounds.

`G(v) = V_eps(v) - (|v|^2+r^2)^(-1/2)`.  For `0 < eps <= r`:
* `thb_Gv_sq`: `G(v)^2 <= sqrt r |v|^(-5/2)` for `v != 0`;
* `thb_G_row`: `int G(z,a)^2 dmu(a) <= sqrt r K` (`thb_mark_sing` with exponent `5/2`, `K` uniform);
* `thb_G_l1`: `int |G(z,a)| dmu(a) <= sqrt (sqrt r K)` (Cauchy-Schwarz, `thb_l1_le_sqrt`);
* `thb_G_bound`: `|G| <= K0/eps + 1/r`, `K0 = int_0^infty g`. -/

@[expose] public section

namespace ChaosF

open MeasureTheory Set RepulsiveChaos Filter

lemma thb_pow52 {s : ℝ} (hs : 0 < s) : s ^ (-(5 / 2 : ℝ)) = (s ^ 2 * Real.sqrt s)⁻¹ := by
  rw [show -(5 / 2 : ℝ) = -2 + -(1 / 2) by norm_num, Real.rpow_add hs, thb_pow_m2 hs,
    Real.rpow_neg hs.le, ← Real.sqrt_eq_rpow, mul_inv]

lemma thb_wv_eq (r s : ℝ) : (s ^ 2 + r ^ 2) ^ (-(1 / 2 : ℝ)) = (Real.sqrt (s ^ 2 + r ^ 2))⁻¹ := by
  rw [Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow]

lemma thb_sqrt_ge {s r : ℝ} (hs : 0 < s) (hr : 0 < r) (hsr : s ≤ r ∨ r ≤ s) :
    s ≤ Real.sqrt (s ^ 2 + r ^ 2) := by
  have := Real.abs_le_sqrt (show s ^ 2 ≤ s ^ 2 + r ^ 2 by nlinarith)
  rwa [abs_of_pos hs] at this

lemma thb_pt_small {V s r : ℝ} (hs : 0 < s) (hr : 0 < r) (hV0 : 0 ≤ V) (hVs : V ≤ s⁻¹) (hsr : s ≤ r) :
    (V - (Real.sqrt (s ^ 2 + r ^ 2))⁻¹) ^ 2 ≤ Real.sqrt r * (s ^ 2 * Real.sqrt s)⁻¹ := by
  have hAs : s ≤ Real.sqrt (s ^ 2 + r ^ 2) := thb_sqrt_ge hs hr (Or.inl hsr)
  have hA : 0 < Real.sqrt (s ^ 2 + r ^ 2) := lt_of_lt_of_le hs hAs
  have hW0 : 0 ≤ (Real.sqrt (s ^ 2 + r ^ 2))⁻¹ := inv_nonneg.2 hA.le
  have hWs : (Real.sqrt (s ^ 2 + r ^ 2))⁻¹ ≤ s⁻¹ := inv_anti₀ hs hAs
  have hlo : -s⁻¹ ≤ V - (Real.sqrt (s ^ 2 + r ^ 2))⁻¹ := by linarith
  have hhi : V - (Real.sqrt (s ^ 2 + r ^ 2))⁻¹ ≤ s⁻¹ := by linarith
  have h1 := sq_le_sq' hlo hhi
  have hsq : Real.sqrt s ≤ Real.sqrt r := Real.sqrt_le_sqrt hsr
  have hs' : 0 < Real.sqrt s := Real.sqrt_pos.2 hs
  have key : (s⁻¹) ^ 2 = Real.sqrt s * (s ^ 2 * Real.sqrt s)⁻¹ := by
    field_simp
  calc (V - (Real.sqrt (s ^ 2 + r ^ 2))⁻¹) ^ 2 ≤ (s⁻¹) ^ 2 := h1
    _ = Real.sqrt s * (s ^ 2 * Real.sqrt s)⁻¹ := key
    _ ≤ Real.sqrt r * (s ^ 2 * Real.sqrt s)⁻¹ := mul_le_mul_of_nonneg_right hsq (by positivity)

lemma thb_aux_ineq {r s : ℝ} (hr : 0 < r) (hrs : r ≤ s) :
    (r ^ 2 / (2 * s ^ 3)) ^ 2 ≤ Real.sqrt r * (s ^ 2 * Real.sqrt s)⁻¹ := by
  have hs : 0 < s := lt_of_lt_of_le hr hrs
  obtain ⟨u, hu0, hu⟩ : ∃ u : ℝ, 0 < u ∧ u ^ 2 = r := ⟨Real.sqrt r, Real.sqrt_pos.2 hr, Real.sq_sqrt hr.le⟩
  obtain ⟨w, hw0, hw⟩ : ∃ w : ℝ, 0 < w ∧ w ^ 2 = s := ⟨Real.sqrt s, Real.sqrt_pos.2 hs, Real.sq_sqrt hs.le⟩
  subst hu hw
  rw [Real.sqrt_sq hu0.le, Real.sqrt_sq hw0.le]
  have huw : u ≤ w := by nlinarith
  have hdiff : u * ((w ^ 2) ^ 2 * w)⁻¹ - ((u ^ 2) ^ 2 / (2 * (w ^ 2) ^ 3)) ^ 2
      = u * (4 * w ^ 7 - u ^ 7) / (4 * w ^ 12) := by
    field_simp
    ring
  have hpow : u ^ 7 ≤ w ^ 7 := pow_le_pow_left₀ hu0.le huw 7
  have hnum : 0 ≤ u * (4 * w ^ 7 - u ^ 7) :=
    mul_nonneg hu0.le (by nlinarith [pow_pos hw0 7])
  have hfin : 0 ≤ u * (4 * w ^ 7 - u ^ 7) / (4 * w ^ 12) := div_nonneg hnum (by positivity)
  linarith

lemma thb_pt_large {s r : ℝ} (hs : 0 < s) (hr : 0 < r) (hrs : r ≤ s) :
    (s⁻¹ - (Real.sqrt (s ^ 2 + r ^ 2))⁻¹) ^ 2 ≤ Real.sqrt r * (s ^ 2 * Real.sqrt s)⁻¹ := by
  have hAs : s ≤ Real.sqrt (s ^ 2 + r ^ 2) := thb_sqrt_ge hs hr (Or.inr hrs)
  have hA2 : (Real.sqrt (s ^ 2 + r ^ 2)) ^ 2 = s ^ 2 + r ^ 2 := Real.sq_sqrt (by positivity)
  generalize Real.sqrt (s ^ 2 + r ^ 2) = A at hAs hA2 ⊢
  have hA : 0 < A := lt_of_lt_of_le hs hAs
  have hWs : A⁻¹ ≤ s⁻¹ := inv_anti₀ hs hAs
  have hG0 : 0 ≤ s⁻¹ - A⁻¹ := sub_nonneg.2 hWs
  have e1 : r ^ 2 = A ^ 2 - s ^ 2 := by linarith
  have hGe : s⁻¹ - A⁻¹ = r ^ 2 / ((A + s) * s * A) := by
    rw [e1, eq_div_iff (by positivity)]
    field_simp
    ring
  have hGle : s⁻¹ - A⁻¹ ≤ r ^ 2 / (2 * s ^ 3) := by
    rw [hGe]
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    have h1 : 2 * s ≤ A + s := by linarith
    have h2 : 2 * s ^ 3 = (2 * s) * s * s := by ring
    rw [h2]
    have h3 := mul_le_mul (mul_le_mul_of_nonneg_right h1 hs.le) hAs hs.le (by positivity)
    linarith [h3]
  have hsq0 : (s⁻¹ - A⁻¹) ^ 2 ≤ (r ^ 2 / (2 * s ^ 3)) ^ 2 :=
    pow_le_pow_left₀ hG0 hGle 2
  exact hsq0.trans (thb_aux_ineq hr hrs)

/-- Pointwise bound of the remainder: `G(v)^2 <= sqrt r |v|^(-5/2)` for `v != 0`, `eps <= r`. -/
lemma thb_Gv_sq {ζ : ℝ → ℝ} (hζ : Cutoff ζ) {ε r : ℝ} (hε : 0 < ε) (hεr : ε ≤ r) (hr : 0 < r) {v : Pos}
    (hv : v ≠ 0) :
    (thb_V ζ ε v - (‖v‖ ^ 2 + r ^ 2) ^ (-(1 / 2 : ℝ))) ^ 2 ≤ Real.sqrt r * ‖v‖ ^ (-(5 / 2 : ℝ)) := by
  have hs : 0 < ‖v‖ := norm_pos_iff.2 hv
  rw [thb_wv_eq, thb_pow52 hs]
  rcases le_total ‖v‖ r with hsr | hsr
  · exact thb_pt_small hs hr (thb_V_nonneg hζ hε v) (thb_V_le_inv hζ hε hv) hsr
  · rw [thb_V_eq_inv hζ hε (le_trans hεr hsr)]
    exact thb_pt_large hs hr hsr

/-- The remainder `G = V_eps - W_r` as a kernel on phase space. -/
noncomputable def thb_G (ζ : ℝ → ℝ) (ε r : ℝ) (z z' : Phase) : ℝ := thb_pair ζ ε z z' - thb_W r z z'

lemma thb_G_symm (ζ : ℝ → ℝ) (ε r : ℝ) (z z' : Phase) : thb_G ζ ε r z z' = thb_G ζ ε r z' z := by
  unfold thb_G
  rw [thb_pair_comm ζ ε z z', thb_W_symm r z z']

lemma thb_G_bound {ζ : ℝ → ℝ} (hζ : Cutoff ζ) {ε r : ℝ} (hε : 0 < ε) (hr : 0 < r) (z z' : Phase) :
    |thb_G ζ ε r z z'| ≤ (∫ s in Ioi (0 : ℝ), coreProfile ζ s) / ε + 1 / r := by
  unfold thb_G thb_pair
  have h1 := thb_V_le_C hζ hε (z.1 - z'.1)
  have h2 := thb_V_nonneg hζ hε (z.1 - z'.1)
  have h3 := thb_W_le_inv hr z z'
  have h4 := thb_W_nonneg r z z'
  have h5 : 0 ≤ (∫ s in Ioi (0 : ℝ), coreProfile ζ s) / ε :=
    div_nonneg (thb_tail_nonneg hζ le_rfl) hε.le
  rw [abs_le]
  constructor <;> linarith

lemma thb_G_meas {ζ : ℝ → ℝ} (hζ : Cutoff ζ) {ε : ℝ} (hε : 0 < ε) (r : ℝ) :
    Measurable (Function.uncurry (thb_G ζ ε r)) :=
  (thb_pair_continuous hζ hε).measurable.sub (thb_W2_meas r)

lemma thb_G_meas_left {ζ : ℝ → ℝ} (hζ : Cutoff ζ) {ε : ℝ} (hε : 0 < ε) (r : ℝ) (z : Phase) :
    Measurable (fun a : Phase => thb_G ζ ε r z a) := by
  have hVc : Continuous (thb_V ζ ε) := (thb_V_contDiff hζ hε).continuous
  have hc : Continuous (fun a : Phase => thb_pair ζ ε z a) :=
    hVc.comp (continuous_const.sub continuous_fst)
  have hw : Measurable (fun a : Phase => thb_W r z a) := thb_W_meas r z
  unfold thb_G
  exact hc.measurable.sub hw

/-- Cauchy-Schwarz on a probability space: `int |g| <= sqrt (int g^2)` for bounded measurable `g`. -/
lemma thb_l1_le_sqrt {μ : Measure Phase} [IsProbabilityMeasure μ] {g : Phase → ℝ} (hg : Measurable g)
    {M : ℝ} (hM : ∀ x, |g x| ≤ M) {R : ℝ} (hR : ∫ x, g x ^ 2 ∂μ ≤ R) :
    ∫ x, |g x| ∂μ ≤ Real.sqrt R := by
  have hgi : Integrable g μ :=
    Integrable.of_bound hg.aestronglyMeasurable M (Filter.Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs]; exact hM x)
  have hsq : Integrable (fun x => g x ^ 2) μ :=
    Integrable.of_bound (hg.pow_const 2).aestronglyMeasurable (M ^ 2)
      (Filter.Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hM x) 2)
  have habs : Integrable (fun x => |g x|) μ := hgi.abs
  set m := ∫ x, |g x| ∂μ with hm
  have hm0 : 0 ≤ m := integral_nonneg fun x => abs_nonneg _
  have hexp : ∫ x, (|g x| - m) ^ 2 ∂μ = ∫ x, g x ^ 2 ∂μ - m ^ 2 := by
    have e : ∀ x, (|g x| - m) ^ 2 = (g x ^ 2 - 2 * m * |g x|) + m ^ 2 := fun x => by
      rw [sub_sq, sq_abs]; ring
    have hI2 : Integrable (fun x => 2 * m * |g x|) μ := habs.const_mul (2 * m)
    have hI1 : Integrable (fun x => g x ^ 2 - 2 * m * |g x|) μ := hsq.sub hI2
    simp_rw [e]
    rw [integral_add hI1 (integrable_const _), integral_sub hsq hI2, integral_const_mul, integral_const]
    simp [hm] <;> ring
  have hnn : 0 ≤ ∫ x, (|g x| - m) ^ 2 ∂μ := integral_nonneg fun x => sq_nonneg _
  have hm2 : m ^ 2 ≤ R := by linarith
  have := Real.abs_le_sqrt hm2
  rwa [abs_of_nonneg hm0] at this

/-- Row `L^2` bound of the remainder, uniform in `eps <= r`, `r > 0`, `t`, `f`, `z`. -/
theorem thb_G_row {T pad C c : ℝ} {ζ : ℝ → ℝ} (hζ : Cutoff ζ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ f : ℝ → Phase → ℝ, DensData T pad C c f → ∀ ε r : ℝ, 0 < ε → ε ≤ r → 0 < r →
      ∀ t ∈ paddedWindow T pad, ∀ z : Phase,
      ∫ a, thb_G ζ ε r z a ^ 2 ∂(markLaw f t) ≤ Real.sqrt r * K := by
  obtain ⟨K5, hK5⟩ := thb_mark_sing (T := T) (pad := pad) (C := C) (c := c) (α := 5 / 2)
    (by norm_num) (by norm_num)
  refine ⟨|K5|, abs_nonneg _, fun f hf ε r hε hεr hr t ht z => ?_⟩
  have hsr : 0 < Real.sqrt r := Real.sqrt_pos.2 hr
  have hmeas : Measurable (fun a : Phase => thb_G ζ ε r z a ^ 2 / Real.sqrt r) :=
    ((thb_G_meas_left hζ hε r z).pow_const 2).div_const _
  have hae : ∀ᵐ a ∂(volume : Measure Phase),
      thb_G ζ ε r z a ^ 2 / Real.sqrt r ≤ ‖a.1 - z.1‖ ^ (-(5 / 2 : ℝ)) := by
    filter_upwards [thb_ae_ne z.1] with a ha
    have hv : z.1 - a.1 ≠ 0 := sub_ne_zero.2 (Ne.symm ha)
    have hkey := thb_Gv_sq hζ hε hεr hr hv
    rw [div_le_iff₀ hsr, norm_sub_rev a.1 z.1, mul_comm]
    unfold thb_G thb_pair thb_W
    exact hkey
  have h := hK5 f hf t ht z.1 (fun a => thb_G ζ ε r z a ^ 2 / Real.sqrt r) hmeas
    (fun a => div_nonneg (sq_nonneg _) hsr.le) hae
  have e : ∫ a, thb_G ζ ε r z a ^ 2 ∂(markLaw f t) =
      Real.sqrt r * ∫ a, thb_G ζ ε r z a ^ 2 / Real.sqrt r ∂(markLaw f t) := by
    rw [← integral_const_mul]
    congr 1
    funext a
    field_simp
  rw [e]
  exact mul_le_mul_of_nonneg_left (h.trans (le_abs_self _)) hsr.le

end ChaosF
