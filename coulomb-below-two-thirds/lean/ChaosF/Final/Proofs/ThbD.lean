module

public import ChaosF.Final.Proofs.ThbC
public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
public import Mathlib.MeasureTheory.Integral.Prod

/-! # Thermal part, B2 (row bound): `sup_z int (V°(z,z'))^2 dmu(z') <= K`, uniformly in `eps`, `t`, `z`.

Route: the density is dominated by `C exp(-c|x|) exp(-c|v|)` (product form), so for `0 <= alpha < 3` the singular
integrals `int |x'-x|^(-alpha) exp(-c|x'|) dx'` are bounded uniformly in `x` (split at radius `1`; the local part is
integrable by `integrableOn_ball_of_norm_le_rpow`).  Then `V_eps(y) <= |y|^-1` and `V_eps(y)^2 <= |y|^-2` (`y != 0`),
which gives the uniform bounds on the centring terms `A, B, D` and on `int V^2 dmu`. -/

@[expose] public section

namespace ChaosF

open MeasureTheory Set RepulsiveChaos Filter
open scoped ContDiff

/-- The weight `exp(-c |x|)` on `Pos`. -/
noncomputable def thb_w (c : ℝ) (x : Pos) : ℝ := Real.exp (-(c * ‖x‖))

lemma thb_w_measurable (c : ℝ) : Measurable (thb_w c) := by
  unfold thb_w
  fun_prop

lemma thb_w_nonneg (c : ℝ) (x : Pos) : 0 ≤ thb_w c x := (Real.exp_pos _).le

lemma thb_w_le_one {c : ℝ} (hc : 0 ≤ c) (x : Pos) : thb_w c x ≤ 1 := by
  unfold thb_w
  rw [Real.exp_le_one_iff]
  exact neg_nonpos.2 (mul_nonneg hc (norm_nonneg x))

lemma thb_exp_key {c : ℝ} (hc : 0 < c) {s : ℝ} (hs : 0 ≤ s) :
    (1 + s) ^ 4 ≤ 8 * (1 + 24 / c ^ 4) * Real.exp (c * s) := by
  have h1 : (c * s) ^ 4 / 24 ≤ Real.exp (c * s) := by
    have := Real.pow_div_factorial_le_exp (c * s) (mul_nonneg hc.le hs) 4
    norm_num [Nat.factorial] at this
    exact this
  have h2 : 1 ≤ Real.exp (c * s) := Real.one_le_exp (mul_nonneg hc.le hs)
  have hc4 : 0 < c ^ 4 := by positivity
  have h3 : s ^ 4 ≤ 24 / c ^ 4 * Real.exp (c * s) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hc4]
    have : (c * s) ^ 4 = c ^ 4 * s ^ 4 := by ring
    nlinarith [h1]
  have h4 : (1 + s) ^ 4 ≤ 8 * (1 + s ^ 4) := by
    have : 0 ≤ 7 * s ^ 2 + 10 * s + 7 := by nlinarith
    nlinarith [mul_nonneg (sq_nonneg (s - 1)) this]
  nlinarith

lemma thb_w_integrable {c : ℝ} (hc : 0 < c) : Integrable (thb_w c) := by
  have h4 : Integrable (fun x : Pos => (1 + ‖x‖) ^ (-(4 : ℝ))) := by
    apply integrable_one_add_norm
    simp
    norm_num
  refine Integrable.mono' (h4.const_mul (8 * (1 + 24 / c ^ 4))) ?_ ?_
  · exact (by unfold thb_w; fun_prop : Continuous (thb_w c)).aestronglyMeasurable
  · refine Eventually.of_forall fun x => ?_
    have hs : 0 ≤ ‖x‖ := norm_nonneg x
    have hp : (0 : ℝ) < (1 + ‖x‖) ^ 4 := by positivity
    have hpow : (1 + ‖x‖) ^ (-(4 : ℝ)) = ((1 + ‖x‖) ^ 4)⁻¹ := by
      rw [Real.rpow_neg (by positivity), show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have hkey := thb_exp_key hc hs
    have hE : 0 < Real.exp (c * ‖x‖) := Real.exp_pos _
    rw [Real.norm_of_nonneg (thb_w_nonneg c x), hpow]
    unfold thb_w
    rw [Real.exp_neg]
    have hK : 0 ≤ 8 * (1 + 24 / c ^ 4) := by positivity
    calc (Real.exp (c * ‖x‖))⁻¹ = (8 * (1 + 24 / c ^ 4)) * ((8 * (1 + 24 / c ^ 4)) * Real.exp (c * ‖x‖))⁻¹ := by
          field_simp
      _ ≤ (8 * (1 + 24 / c ^ 4)) * ((1 + ‖x‖) ^ 4)⁻¹ :=
          mul_le_mul_of_nonneg_left (inv_anti₀ hp hkey) hK

/-- The Coulomb-type singular kernel `F(y) = 1_{|y|<1} |y|^(-alpha)`. -/
noncomputable def thb_F (α : ℝ) (y : Pos) : ℝ := Set.indicator (Metric.ball (0 : Pos) 1) (fun y : Pos => ‖y‖ ^ (-α)) y

lemma thb_F_integrable {α : ℝ} (hα3 : α < 3) : Integrable (thb_F α) := by
  have h1 : IntegrableOn (fun y : Pos => ‖y‖ ^ (-α)) (Metric.ball (0 : Pos) 1) := by
    refine integrableOn_ball_of_norm_le_rpow (C := 1) (α := α) ?_ ?_ ?_ ?_
    · simp
    · simpa [finrank_euclideanSpace_fin] using hα3
    · exact Eventually.of_forall fun y => by
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg y) _)]
        simp
    · exact (by fun_prop : Measurable fun y : Pos => ‖y‖ ^ (-α)).aestronglyMeasurable
  exact h1.integrable_indicator measurableSet_ball

/-- The singular integrals are bounded uniformly in the centre `x`. -/
lemma thb_sing_integrable {c : ℝ} (hc : 0 < c) {α : ℝ} (hα0 : 0 ≤ α) (hα3 : α < 3) (x : Pos) :
    Integrable (fun x' : Pos => ‖x' - x‖ ^ (-α) * thb_w c x') := by
  have hg : Integrable (fun x' : Pos => thb_F α (x' - x) + thb_w c x') :=
    (((thb_F_integrable hα3).comp_sub_right x)).add (thb_w_integrable hc)
  refine Integrable.mono' hg ?_ ?_
  · exact ((by fun_prop : Measurable fun x' : Pos => ‖x' - x‖ ^ (-α)).mul (thb_w_measurable c)).aestronglyMeasurable
  · refine Eventually.of_forall fun x' => ?_
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (thb_w_nonneg c x'))]
    have hw := thb_w_nonneg c x'
    have hw1 := thb_w_le_one hc.le x'
    have hF0 : 0 ≤ thb_F α (x' - x) := by
      unfold thb_F
      exact Set.indicator_nonneg (fun y _ => Real.rpow_nonneg (norm_nonneg _) _) _
    by_cases hb : ‖x' - x‖ < 1
    · have hmem : x' - x ∈ Metric.ball (0 : Pos) 1 := by
        rw [mem_ball_zero_iff]
        exact hb
      have hF : thb_F α (x' - x) = ‖x' - x‖ ^ (-α) := by
        unfold thb_F
        exact Set.indicator_of_mem hmem _
      rw [hF]
      have := mul_le_of_le_one_right (Real.rpow_nonneg (norm_nonneg (x' - x)) (-α)) hw1
      linarith
    · have hb1 : 1 ≤ ‖x' - x‖ := not_lt.1 hb
      have hr : ‖x' - x‖ ^ (-α) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos hb1 (by linarith)
      have := mul_le_of_le_one_left hw hr
      linarith

lemma thb_sing_integral_le {c : ℝ} (hc : 0 < c) {α : ℝ} (hα0 : 0 ≤ α) (hα3 : α < 3) (x : Pos) :
    ∫ x', ‖x' - x‖ ^ (-α) * thb_w c x' ≤ (∫ y, thb_F α y) + ∫ y, thb_w c y := by
  have hg : Integrable (fun x' : Pos => thb_F α (x' - x) + thb_w c x') :=
    (((thb_F_integrable hα3).comp_sub_right x)).add (thb_w_integrable hc)
  have hmono : ∫ x', ‖x' - x‖ ^ (-α) * thb_w c x' ≤ ∫ x', (thb_F α (x' - x) + thb_w c x') := by
    refine integral_mono (thb_sing_integrable hc hα0 hα3 x) hg fun x' => ?_
    have hw := thb_w_nonneg c x'
    have hw1 := thb_w_le_one hc.le x'
    have hF0 : 0 ≤ thb_F α (x' - x) := by
      unfold thb_F
      exact Set.indicator_nonneg (fun y _ => Real.rpow_nonneg (norm_nonneg _) _) _
    by_cases hb : ‖x' - x‖ < 1
    · have hmem : x' - x ∈ Metric.ball (0 : Pos) 1 := by
        rw [mem_ball_zero_iff]
        exact hb
      have hF : thb_F α (x' - x) = ‖x' - x‖ ^ (-α) := by
        unfold thb_F
        exact Set.indicator_of_mem hmem _
      rw [hF]
      have := mul_le_of_le_one_right (Real.rpow_nonneg (norm_nonneg (x' - x)) (-α)) hw1
      linarith
    · have hb1 : 1 ≤ ‖x' - x‖ := not_lt.1 hb
      have hr : ‖x' - x‖ ^ (-α) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos hb1 (by linarith)
      have := mul_le_of_le_one_left hw hr
      linarith
  rw [integral_add ((thb_F_integrable hα3).comp_sub_right x) (thb_w_integrable hc),
    integral_sub_right_eq_self (μ := volume) (thb_F α) x] at hmono
  exact hmono

lemma thb_f_continuous {T pad C c : ℝ} {f : ℝ → Phase → ℝ} (hf : DensData T pad C c f) {t : ℝ}
    (ht : t ∈ paddedWindow T pad) : Continuous (fun z : Phase => f t z) := by
  have h : ContinuousOn (fun z : Phase => f t z) univ := by
    have h2 : ContinuousOn (fun z : Phase => ((t, z) : ℝ × Phase)) univ :=
      (continuous_const.prodMk continuous_id).continuousOn
    exact hf.smooth4.continuousOn.comp h2 (fun z _ => ⟨ht, mem_univ _⟩)
  exact continuousOn_univ.1 h

lemma thb_markLaw_integral {T pad C c : ℝ} {f : ℝ → Phase → ℝ} (hf : DensData T pad C c f) {t : ℝ}
    (ht : t ∈ paddedWindow T pad) (φ : Phase → ℝ) :
    ∫ z, φ z ∂(markLaw f t) = ∫ z, f t z * φ z := by
  have hmeas : Measurable (fun z : Phase => (f t z).toNNReal) :=
    (thb_f_continuous hf ht).measurable.real_toNNReal
  have hd : markLaw f t = volume.withDensity (fun z : Phase => (((f t z).toNNReal : NNReal) : ENNReal)) := rfl
  rw [hd, integral_withDensity_eq_integral_smul hmeas]
  congr 1
  funext z
  rw [NNReal.smul_def, smul_eq_mul, Real.coe_toNNReal _ (hf.positive t ht z).le, mul_comm]

lemma thb_dens_le {T pad C c : ℝ} {f : ℝ → Phase → ℝ} (hf : DensData T pad C c f) {t : ℝ}
    (ht : t ∈ paddedWindow T pad) (z : Phase) :
    f t z ≤ C * (thb_w c z.1 * thb_w c z.2) := by
  have h := hf.density_derivatives t ht z 0 (by norm_num)
  rw [norm_iteratedFDeriv_zero, Real.norm_of_nonneg (hf.positive t ht z).le] at h
  have e : -c * (‖z.1‖ + ‖z.2‖) = -(c * ‖z.1‖) + -(c * ‖z.2‖) := by ring
  rw [e, Real.exp_add] at h
  unfold thb_w
  exact h

lemma thb_mark_sing {T pad C c : ℝ} {α : ℝ}
    (hα0 : 0 ≤ α) (hα3 : α < 3) :
    ∃ K : ℝ, ∀ f : ℝ → Phase → ℝ, DensData T pad C c f → ∀ t ∈ paddedWindow T pad, ∀ x : Pos,
      ∀ φ : Phase → ℝ, Measurable φ → (∀ z, 0 ≤ φ z) →
      (∀ᵐ z ∂(volume : Measure Phase), φ z ≤ ‖z.1 - x‖ ^ (-α)) → ∫ z, φ z ∂(markLaw f t) ≤ K := by
  refine ⟨C * ((∫ y, thb_F α y) + ∫ y, thb_w c y) * (∫ y, thb_w c y), fun f hf t ht x φ hφ hφ0 hae => ?_⟩
  have hc := hf.c_pos
  rw [thb_markLaw_integral hf ht]
  have hqi : Integrable (fun x' : Pos => ‖x' - x‖ ^ (-α) * thb_w c x') := thb_sing_integrable hc hα0 hα3 x
  have hM : Integrable (fun z : Phase => (C * (‖z.1 - x‖ ^ (-α) * thb_w c z.1)) * thb_w c z.2) volume := by
    rw [Measure.volume_eq_prod Pos Pos]
    exact Integrable.mul_prod (hqi.const_mul C) (thb_w_integrable hc)
  have hψ : Measurable (fun z : Phase => ‖z.1 - x‖ ^ (-α)) := by fun_prop
  have hfm : Measurable (fun z : Phase => f t z) := (thb_f_continuous hf ht).measurable
  have hdom : ∀ z : Phase, f t z * ‖z.1 - x‖ ^ (-α) ≤ (C * (‖z.1 - x‖ ^ (-α) * thb_w c z.1)) * thb_w c z.2 := by
    intro z
    have h1 := thb_dens_le hf ht z
    have h2 : 0 ≤ ‖z.1 - x‖ ^ (-α) := Real.rpow_nonneg (norm_nonneg _) _
    calc f t z * ‖z.1 - x‖ ^ (-α) ≤ (C * (thb_w c z.1 * thb_w c z.2)) * ‖z.1 - x‖ ^ (-α) :=
          mul_le_mul_of_nonneg_right h1 h2
      _ = (C * (‖z.1 - x‖ ^ (-α) * thb_w c z.1)) * thb_w c z.2 := by ring
  have hG : Integrable (fun z : Phase => f t z * ‖z.1 - x‖ ^ (-α)) volume := by
    refine Integrable.mono' hM ((hfm.mul hψ).aestronglyMeasurable) ?_
    refine Eventually.of_forall fun z => ?_
    rw [Real.norm_of_nonneg (mul_nonneg (hf.positive t ht z).le (Real.rpow_nonneg (norm_nonneg _) _))]
    exact hdom z
  have hfφ : Integrable (fun z : Phase => f t z * φ z) volume := by
    refine Integrable.mono' hG ((hfm.mul hφ).aestronglyMeasurable) ?_
    filter_upwards [hae] with z hz
    rw [Real.norm_of_nonneg (mul_nonneg (hf.positive t ht z).le (hφ0 z))]
    exact mul_le_mul_of_nonneg_left hz (hf.positive t ht z).le
  have h1 : ∫ z, f t z * φ z ≤ ∫ z, f t z * ‖z.1 - x‖ ^ (-α) := by
    refine integral_mono_ae hfφ hG ?_
    filter_upwards [hae] with z hz
    exact mul_le_mul_of_nonneg_left hz (hf.positive t ht z).le
  have h2 : ∫ z, f t z * ‖z.1 - x‖ ^ (-α) ≤
      ∫ z : Phase, (C * (‖z.1 - x‖ ^ (-α) * thb_w c z.1)) * thb_w c z.2 :=
    integral_mono hG hM hdom
  have h3 : ∫ z : Phase, (C * (‖z.1 - x‖ ^ (-α) * thb_w c z.1)) * thb_w c z.2 =
      C * (∫ y : Pos, ‖y - x‖ ^ (-α) * thb_w c y) * ∫ y, thb_w c y := by
    rw [Measure.volume_eq_prod Pos Pos, integral_prod_mul (fun y : Pos => C * (‖y - x‖ ^ (-α) * thb_w c y)),
      integral_const_mul]
  have hqle := thb_sing_integral_le hc hα0 hα3 x
  have hw0 : 0 ≤ ∫ y, thb_w c y := integral_nonneg fun y => thb_w_nonneg c y
  have hC0 : 0 ≤ C := hf.C_pos.le
  have hq0 : 0 ≤ C * (∫ y : Pos, ‖y - x‖ ^ (-α) * thb_w c y) :=
    mul_nonneg hC0 (integral_nonneg fun y => mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (thb_w_nonneg c y))
  calc ∫ z, f t z * φ z ≤ ∫ z, f t z * ‖z.1 - x‖ ^ (-α) := h1
    _ ≤ C * (∫ y : Pos, ‖y - x‖ ^ (-α) * thb_w c y) * ∫ y, thb_w c y := h3 ▸ h2
    _ ≤ C * ((∫ y, thb_F α y) + ∫ y, thb_w c y) * ∫ y, thb_w c y :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hqle hC0) hw0

lemma thb_ae_ne (x : Pos) : ∀ᵐ z ∂(volume : Measure Phase), z.1 ≠ x := by
  rw [ae_iff]
  have hs : {z : Phase | ¬ z.1 ≠ x} = ({x} : Set Pos) ×ˢ (univ : Set Pos) := by
    ext z
    simp
  rw [hs, Measure.volume_eq_prod Pos Pos, Measure.prod_prod, measure_singleton, zero_mul]

lemma thb_V_neg (ζ : ℝ → ℝ) (ε : ℝ) (y : Pos) : thb_V ζ ε (-y) = thb_V ζ ε y := by
  unfold thb_V
  rw [norm_neg]

lemma thb_pair_comm (ζ : ℝ → ℝ) (ε : ℝ) (a b : Phase) : thb_pair ζ ε a b = thb_pair ζ ε b a := by
  unfold thb_pair
  have := thb_V_neg ζ ε (b.1 - a.1)
  rw [neg_sub] at this
  exact this

lemma thb_V_ae1 {ζ : ℝ → ℝ} (hζ : Cutoff ζ) {ε : ℝ} (hε : 0 < ε) (x : Pos) :
    ∀ᵐ w ∂(volume : Measure Phase), thb_V ζ ε (x - w.1) ≤ ‖w.1 - x‖ ^ (-(1 : ℝ)) := by
  filter_upwards [thb_ae_ne x] with w hw
  have hy : x - w.1 ≠ 0 := sub_ne_zero.2 (Ne.symm hw)
  rw [norm_sub_rev, Real.rpow_neg_one]
  exact thb_V_le_inv hζ hε hy

lemma thb_V_ae2 {ζ : ℝ → ℝ} (hζ : Cutoff ζ) {ε : ℝ} (hε : 0 < ε) (x : Pos) :
    ∀ᵐ w ∂(volume : Measure Phase), thb_V ζ ε (w.1 - x) ≤ ‖w.1 - x‖ ^ (-(1 : ℝ)) := by
  filter_upwards [thb_V_ae1 hζ hε x] with w hw
  have hV : thb_V ζ ε (w.1 - x) = thb_V ζ ε (x - w.1) := by
    rw [← neg_sub, thb_V_neg]
  rw [hV]
  exact hw

lemma thb_V_sq_ae {ζ : ℝ → ℝ} (hζ : Cutoff ζ) {ε : ℝ} (hε : 0 < ε) (x : Pos) :
    ∀ᵐ w ∂(volume : Measure Phase), thb_V ζ ε (x - w.1) ^ 2 ≤ ‖w.1 - x‖ ^ (-(2 : ℝ)) := by
  filter_upwards [thb_ae_ne x] with w hw
  have hy : x - w.1 ≠ 0 := sub_ne_zero.2 (Ne.symm hw)
  have hV0 : 0 ≤ thb_V ζ ε (x - w.1) := thb_V_nonneg hζ hε _
  have hle := thb_V_le_inv hζ hε hy
  rw [Real.rpow_neg (norm_nonneg _), Real.rpow_two, ← inv_pow]
  have hle' : thb_V ζ ε (x - w.1) ≤ ‖w.1 - x‖⁻¹ := by
    rw [norm_sub_rev]
    exact hle
  exact pow_le_pow_left₀ hV0 hle' 2

/-- B2 (row bound): the row `L^2` norm of the centred kernel is bounded uniformly in `eps`, `t`, `z`. -/
theorem thb_row_L2 {T pad C c : ℝ} {ζ : ℝ → ℝ} (hζ : Cutoff ζ) :
    ∃ K : ℝ, ∀ f : ℝ → Phase → ℝ, DensData T pad C c f → ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ t ∈ paddedWindow T pad,
      ∀ z : Phase, ∫ z', (thb_cen ζ ε f t z z') ^ 2 ∂(markLaw f t) ≤ K := by
  obtain ⟨K1, hK1⟩ := thb_mark_sing (T := T) (pad := pad) (C := C) (c := c) (α := 1) (by norm_num) (by norm_num)
  obtain ⟨K2, hK2⟩ := thb_mark_sing (T := T) (pad := pad) (C := C) (c := c) (α := 2) (by norm_num) (by norm_num)
  refine ⟨2 * K2 + 18 * K1 ^ 2, fun f hf ε hε _ t ht z => ?_⟩
  have hVc : Continuous (thb_V ζ ε) := (thb_V_contDiff hζ hε).continuous
  have hUc : ∀ w : Phase, Continuous (fun w' : Phase => thb_pair ζ ε w w') := fun w =>
    hVc.comp (continuous_const.sub continuous_fst)
  have : IsProbabilityMeasure (markLaw f t) := thb_markLaw_prob hf ht
  have hmeasV : ∀ x : Pos, Measurable (fun w : Phase => thb_V ζ ε (x - w.1)) := fun x =>
    (hVc.comp (continuous_const.sub continuous_fst)).measurable
  -- centring bounds: 0 <= int V(x - a.1) dmu(a) <= K1
  have hA : ∀ x : Pos, 0 ≤ ∫ a, thb_V ζ ε (x - a.1) ∂(markLaw f t) ∧
      ∫ a, thb_V ζ ε (x - a.1) ∂(markLaw f t) ≤ K1 := fun x =>
    ⟨integral_nonneg fun a => thb_V_nonneg hζ hε _,
      hK1 f hf t ht x (fun a => thb_V ζ ε (x - a.1)) (hmeasV x) (fun a => thb_V_nonneg hζ hε _)
        (thb_V_ae1 hζ hε x)⟩
  have hBgen : ∀ w : Phase, 0 ≤ ∫ a, thb_pair ζ ε a w ∂(markLaw f t) ∧
      ∫ a, thb_pair ζ ε a w ∂(markLaw f t) ≤ K1 := by
    intro w
    have e : ∀ a : Phase, thb_pair ζ ε a w = thb_V ζ ε (w.1 - a.1) := fun a => thb_pair_comm ζ ε a w
    simp only [e]
    exact hA w.1
  -- outer term D
  have hin : ∀ a : Phase, 0 ≤ ∫ b, thb_pair ζ ε a b ∂(markLaw f t) ∧
      ∫ b, thb_pair ζ ε a b ∂(markLaw f t) ≤ K1 := fun a => hA a.1
  have hD0 : 0 ≤ ∫ a, ∫ b, thb_pair ζ ε a b ∂(markLaw f t) ∂(markLaw f t) :=
    integral_nonneg fun a => (hin a).1
  have hD1 : ∫ a, ∫ b, thb_pair ζ ε a b ∂(markLaw f t) ∂(markLaw f t) ≤ K1 := by
    have hn := norm_integral_le_of_norm_le_const (μ := markLaw f t) (C := K1)
      (Eventually.of_forall fun a => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hin a).1]
        exact (hin a).2)
    have hn' : ‖∫ a, ∫ b, thb_pair ζ ε a b ∂(markLaw f t) ∂(markLaw f t)‖ ≤ K1 := by
      simpa using hn
    exact (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hn')
  -- integrability of the square of the pair kernel
  obtain ⟨Mb, hMb⟩ : ∃ M : ℝ, ∀ a b : Phase, |thb_pair ζ ε a b| ≤ M :=
    ⟨(∫ r in Ioi (0 : ℝ), coreProfile ζ r) / ε, fun a b => thb_pair_abs_le hζ hε a b⟩
  have hU2i : Integrable (fun w : Phase => thb_pair ζ ε z w ^ 2) (markLaw f t) := by
    refine Integrable.mono' (integrable_const (Mb ^ 2)) ((hUc z).pow 2).aestronglyMeasurable ?_
    refine Eventually.of_forall fun w => ?_
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have h := hMb z w
    have h0 : 0 ≤ thb_pair ζ ε z w := by
      unfold thb_pair
      exact thb_V_nonneg hζ hε _
    have hle : thb_pair ζ ε z w ≤ Mb := (le_abs_self _).trans h
    nlinarith
  have hU2 : ∫ w, thb_pair ζ ε z w ^ 2 ∂(markLaw f t) ≤ K2 := by
    refine hK2 f hf t ht z.1 (fun w => thb_pair ζ ε z w ^ 2) ((hUc z).pow 2).measurable
      (fun w => sq_nonneg _) ?_
    filter_upwards [thb_V_sq_ae hζ hε z.1] with w hw
    exact hw
  -- pointwise bound of the centred kernel
  have hcen : ∀ w : Phase, (thb_cen ζ ε f t z w) ^ 2 ≤ 2 * thb_pair ζ ε z w ^ 2 + 18 * K1 ^ 2 := by
    intro w
    have hcenEq : thb_cen ζ ε f t z w = thb_pair ζ ε z w
        - (∫ a, thb_pair ζ ε z a ∂(markLaw f t)) - (∫ a, thb_pair ζ ε a w ∂(markLaw f t))
        + (∫ a, ∫ b, thb_pair ζ ε a b ∂(markLaw f t) ∂(markLaw f t)) := rfl
    rw [hcenEq]
    have hU0 : 0 ≤ thb_pair ζ ε z w := by
      unfold thb_pair
      exact thb_V_nonneg hζ hε _
    have hAz : 0 ≤ ∫ a, thb_pair ζ ε z a ∂(markLaw f t) ∧ ∫ a, thb_pair ζ ε z a ∂(markLaw f t) ≤ K1 :=
      hA z.1
    obtain ⟨hA0, hA1⟩ := hAz
    obtain ⟨hB0, hB1⟩ := hBgen w
    have hlo : -(thb_pair ζ ε z w + 3 * K1) ≤ thb_pair ζ ε z w
        - (∫ a, thb_pair ζ ε z a ∂(markLaw f t)) - (∫ a, thb_pair ζ ε a w ∂(markLaw f t))
        + (∫ a, ∫ b, thb_pair ζ ε a b ∂(markLaw f t) ∂(markLaw f t)) := by
      have hA' : ∫ a, thb_pair ζ ε z a ∂(markLaw f t) = ∫ a, thb_V ζ ε (z.1 - a.1) ∂(markLaw f t) := rfl
      linarith
    have hhi : thb_pair ζ ε z w
        - (∫ a, thb_pair ζ ε z a ∂(markLaw f t)) - (∫ a, thb_pair ζ ε a w ∂(markLaw f t))
        + (∫ a, ∫ b, thb_pair ζ ε a b ∂(markLaw f t) ∂(markLaw f t)) ≤ thb_pair ζ ε z w + 3 * K1 := by
      linarith
    have hsq := sq_le_sq' hlo hhi
    nlinarith [sq_nonneg (thb_pair ζ ε z w - 3 * K1)]
  have hgi : Integrable (fun w : Phase => 2 * thb_pair ζ ε z w ^ 2 + 18 * K1 ^ 2) (markLaw f t) :=
    (hU2i.const_mul 2).add (integrable_const _)
  have hint : ∫ w, (2 * thb_pair ζ ε z w ^ 2 + 18 * K1 ^ 2) ∂(markLaw f t) =
      2 * ∫ w, thb_pair ζ ε z w ^ 2 ∂(markLaw f t) + 18 * K1 ^ 2 := by
    rw [integral_add (hU2i.const_mul 2) (integrable_const _), integral_const_mul]
    simp
  calc ∫ w, (thb_cen ζ ε f t z w) ^ 2 ∂(markLaw f t)
      ≤ ∫ w, (2 * thb_pair ζ ε z w ^ 2 + 18 * K1 ^ 2) ∂(markLaw f t) :=
        integral_mono_of_nonneg (Eventually.of_forall fun w => sq_nonneg _) hgi
          (Eventually.of_forall hcen)
    _ = 2 * ∫ w, thb_pair ζ ε z w ^ 2 ∂(markLaw f t) + 18 * K1 ^ 2 := hint
    _ ≤ 2 * K2 + 18 * K1 ^ 2 := by linarith

end ChaosF
