module

public import ChaosF.Gen.Defs

/-! # Part G, step H1: the spatial field of a thermal or base datum is Lipschitz (`thd_fl_hEL`)

Copies of `RepulsiveChaos.reference_slice_smooth`, `reference_slice_envelope`, `reference_spatial_bounds`,
`reference_field_lip`, `reference_clamped_field` (`Infra/Flow/Reference.lean`) with the class `FlowData` in place of
`RepulsiveData`.  `FlowData` is the density class `DensData` (smoothness, positivity, mass, decay), the transport
equation and the bound `||D E|| <= C` of the field (order one only).  Thermal data (same constant `C`) and base data
both give `FlowData`, see `ChaosF.Thd.FlowData.of_base` and `FlowData.of_thermal` in `ThdH2`.

The Lipschitz bound of `E` in `x` is `thd_fl_field_lip`: the field is `C^1` by the existing kernel lemma
`kernelConv_C1_holder` (the same argument as `reference_field_lip`; no new estimate), and the mean value inequality
with the order-one bound. -/

@[expose] public section

namespace ChaosF.Thd

open MeasureTheory Set Filter Topology CoulombCutoff
open scoped NNReal ENNReal ContDiff

/-- The data of the reference flow: the density clauses, the transport equation, and the bound of the first
derivative of the self-field (the only bound on the field used for the flow). -/
structure FlowData (T pad C c : ℝ) (f : ℝ → Phase → ℝ) : Prop extends DensData T pad C c f where
  equation : ∀ t ∈ paddedWindow T pad, ∀ z : Phase,
    fderiv ℝ (fun p : ℝ × Phase => f p.1 p.2) (t, z) (1, (z.2, E f t z.1)) = 0
  field_lip : ∀ t ∈ paddedWindow T pad, ∀ x : Pos, ‖iteratedFDeriv ℝ 1 (E f t) x‖ ≤ C
  field_bound : ∀ t ∈ paddedWindow T pad, ∀ x : Pos, ‖E f t x‖ ≤ C

variable {T pad C c : ℝ} {f : ℝ → Phase → ℝ}

/-- Restrict the jointly smooth density to one padded time (`reference_slice_smooth`). -/
theorem thd_fl_slice_smooth (hf : FlowData T pad C c f) {t : ℝ} (ht : t ∈ paddedWindow T pad) :
    ContDiff ℝ 4 (f t) := by
  apply contDiffOn_univ.mp
  exact hf.smooth4.comp ((contDiff_const.prodMk contDiff_id).contDiffOn) (fun z _ => ⟨ht, mem_univ _⟩)

/-- Envelope of the density and of its first derivative (`reference_slice_envelope`). -/
theorem thd_fl_envelope (hf : FlowData T pad C c f) {t : ℝ} (ht : t ∈ paddedWindow T pad) (z : Phase) :
    0 ≤ f t z ∧ f t z ≤ C * Real.exp (-(c * ‖z.2‖)) ∧
      ‖fderiv ℝ (f t) z‖ ≤ C * Real.exp (-(c * ‖z.2‖)) := by
  have h0 := hf.density_derivatives t ht z 0 (by norm_num)
  have h1 := hf.density_derivatives t ht z 1 (by norm_num)
  rw [norm_iteratedFDeriv_zero, Real.norm_of_nonneg (hf.positive t ht z).le] at h0
  rw [norm_iteratedFDeriv_one] at h1
  have htail : C * Real.exp (-c * (‖z.1‖ + ‖z.2‖)) ≤ C * Real.exp (-(c * ‖z.2‖)) := by
    apply mul_le_mul_of_nonneg_left _ hf.C_pos.le
    rw [Real.exp_le_exp]; nlinarith [mul_nonneg hf.c_pos.le (norm_nonneg z.1)]
  exact ⟨(hf.positive t ht z).le, h0.trans htail, h1.trans htail⟩

/-- Uniform bound, positivity, mass and Hoelder control of the marginal (`reference_spatial_bounds`). -/
theorem thd_fl_spatial_bounds (hf : FlowData T pad C c f) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ paddedWindow T pad,
      (∀ x, 0 ≤ spatialDensity f t x ∧ spatialDensity f t x ≤ M) ∧
      Integrable (spatialDensity f t) ∧ (∫ x, spatialDensity f t x) = 1 ∧
      (∀ x y, |spatialDensity f t x - spatialDensity f t y| ≤ M * ‖x - y‖) := by
  let w : Pos → ℝ := fun v => C * Real.exp (-(c * ‖v‖))
  have hw : Integrable w := (integrable_exp_neg_const_mul_norm hf.c_pos).const_mul C
  have hw0 : ∀ v, 0 ≤ w v := fun v => mul_nonneg hf.C_pos.le (Real.exp_pos _).le
  let M := ∫ v, w v
  refine ⟨M, integral_nonneg hw0, fun t ht => ?_⟩
  have hsm := thd_fl_slice_smooth hf ht
  have hslice : ∀ x : Pos, Integrable (fun v : Pos => f t (x, v)) := fun x =>
    hw.mono' (hsm.continuous.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
      (ae_of_all _ fun v => by
        rw [Real.norm_of_nonneg (thd_fl_envelope hf ht (x, v)).1]; exact (thd_fl_envelope hf ht (x, v)).2.1)
  have hmass := (hf.probability t ht).1
  have hρint : Integrable (spatialDensity f t) := by
    unfold spatialDensity
    exact hmass.integral_prod_left
  have hρmass : (∫ x, spatialDensity f t x) = 1 := by
    unfold spatialDensity
    rw [← integral_prod _ hmass]
    exact (hf.probability t ht).2
  refine ⟨fun x => ⟨integral_nonneg fun v => (hf.positive t ht _).le, integral_mono (hslice x) hw fun v =>
      (thd_fl_envelope hf ht (x, v)).2.1⟩, hρint, hρmass, ?_⟩
  intro x y
  have hpt (v : Pos) : |f t (x, v) - f t (y, v)| ≤ w v * ‖x - y‖ := by
    have hs : Convex ℝ ((univ : Set Pos) ×ˢ ({v} : Set Pos)) := convex_univ.prod (convex_singleton v)
    have hh := hs.norm_image_sub_le_of_norm_fderiv_le
      (f := f t) (C := w v)
      (fun z _ => (hsm.differentiable (by norm_num)).differentiableAt)
      (fun z hz => by
        have hv : z.2 = v := (mem_singleton_iff.mp hz.2)
        simpa [w, hv] using (thd_fl_envelope hf ht z).2.2)
      (show (y, v) ∈ (univ : Set Pos) ×ˢ ({v} : Set Pos) by simp)
      (show (x, v) ∈ (univ : Set Pos) ×ˢ ({v} : Set Pos) by simp)
    simpa [Real.norm_eq_abs, Prod.norm_def] using hh
  unfold spatialDensity
  rw [← integral_sub (hslice x) (hslice y)]
  refine abs_integral_le_integral_abs.trans ?_
  rw [← integral_mul_const]
  exact integral_mono ((hslice x).sub (hslice y)).abs (hw.mul_const _) hpt

/-- **(1) The spatial field is `C`-Lipschitz on the padded window**: `E f t` is `C^1` (kernel lemma
`kernelConv_C1_holder`, as in `reference_field_lip`) and `||D E|| <= C` is the clause `field_lip` (order one). -/
theorem thd_fl_field_lip (hf : FlowData T pad C c f) :
    ∀ t ∈ paddedWindow T pad, LipschitzWith (⟨C, hf.C_pos.le⟩ : NNReal) (E f t) := by
  obtain ⟨M, hM, hB⟩ := thd_fl_spatial_bounds hf
  obtain ⟨K, hK, hconv⟩ := kernelConv_C1_holder (α := (1/2 : ℝ)) (by norm_num) (by norm_num)
  intro t ht
  have h := hB t ht
  have habs : ∀ x, |spatialDensity f t x| ≤ M := fun x => by
    rw [abs_of_nonneg (h.1 x).1]; exact (h.1 x).2
  have hH : ∀ x y, |spatialDensity f t x - spatialDensity f t y| ≤ M * ‖x - y‖ ^ (1/2 : ℝ) := by
    intro x y
    by_cases hr : ‖x - y‖ ≤ 1
    · exact (h.2.2.2 x y).trans (mul_le_mul_of_nonneg_left
        (Real.self_le_rpow_of_le_one (norm_nonneg _) hr (by norm_num)) hM)
    · have hab : |spatialDensity f t x - spatialDensity f t y| ≤ M := by
        rw [abs_sub_le_iff]
        constructor <;> linarith [(h.1 x).1, (h.1 x).2, (h.1 y).1, (h.1 y).2]
      exact hab.trans (le_mul_of_one_le_right hM
        (Real.one_le_rpow (le_of_lt (lt_of_not_ge hr)) (by norm_num)))
  have hdiff : ContDiff ℝ 1 (E f t) := by
    unfold E
    rw [selfField_eq_kernelConv]
    exact (hconv 1 _ M M h.2.1 habs hH).1
  apply lipschitzWith_of_nnNorm_fderiv_le (hdiff.differentiable one_ne_zero)
  intro x
  change ‖fderiv ℝ (E f t) x‖ ≤ C
  have hb := hf.field_lip t ht x
  rw [norm_iteratedFDeriv_one] at hb
  exact hb

/-- The real-valued form of (1): `||E_t a - E_t b|| <= C ||a - b||` on the padded window. -/
theorem thd_fl_hEL (hf : FlowData T pad C c f) :
    ∀ r ∈ paddedWindow T pad, ∀ a b : Pos, ‖E f r a - E f r b‖ ≤ C * ‖a - b‖ := by
  intro r hr a b
  have h := (thd_fl_field_lip hf r hr).dist_le_mul a b
  rw [dist_eq_norm, dist_eq_norm] at h
  exact h

/-- Extending a padded density by a continuous time clamp gives a jointly continuous field
(`reference_clamped_field`). -/
theorem thd_fl_clamped_field (hf : FlowData T pad C c f)
    (k : ℝ → ℝ) (hk : Continuous k) (hki : ∀ t, k t ∈ paddedWindow T pad) :
    Continuous (fun p : ℝ × Pos => E f (k p.1) p.2) := by
  obtain ⟨M, hM, hB⟩ := thd_fl_spatial_bounds hf
  let ρ : ℝ → Pos → ℝ := fun t => spatialDensity f (k t)
  let hD := fun t => hB (k t) (hki t)
  have hρabs : ∀ t x, |ρ t x| ≤ M := fun t x => by
    rw [abs_of_nonneg ((hD t).1 x).1]; exact ((hD t).1 x).2
  have hρint : ∀ t, Integrable (ρ t) := fun t => (hD t).2.1
  have hc : Continuous (fun p : ℝ × Phase => f (k p.1) p.2) := by
    exact hf.smooth4.continuousOn.comp_continuous
      ((hk.comp continuous_fst).prodMk continuous_snd) (fun p => ⟨hki _, mem_univ _⟩)
  have hptw : ∀ t₀ x, Tendsto (fun t => ρ t x) (𝓝 t₀) (𝓝 (ρ t₀ x)) := by
    intro t₀ x
    refine tendsto_integral_filter_of_dominated_convergence
      (fun v => C * Real.exp (-(c * ‖v‖))) ?_ ?_ ?_ ?_
    · exact Eventually.of_forall fun t => (hc.comp (continuous_const.prodMk
        (continuous_const.prodMk continuous_id))).aestronglyMeasurable
    · exact Eventually.of_forall fun t => ae_of_all _ fun v => by
        rw [Real.norm_of_nonneg (hf.positive _ (hki t) _).le]
        exact (thd_fl_envelope hf (hki t) (x, v)).2.1
    · exact (integrable_exp_neg_const_mul_norm hf.c_pos).const_mul _
    · exact ae_of_all _ fun v => (hc.tendsto (t₀, (x, v))).comp
        (tendsto_id.prodMk_nhds tendsto_const_nhds)
  have hL1 : ∀ t₀, Tendsto (fun t => ∫ x, |ρ t x - ρ t₀ x|) (𝓝 t₀) (𝓝 0) := fun t₀ =>
    tendsto_integral_abs_sub_of_tendsto hρint (hρint t₀) (fun t x => ((hD t).1 x).1)
      (fun t => by rw [(hD t).2.2.1, (hD t₀).2.2.1]) (hptw t₀)
  have hdiff : ∀ t s x, E f (k t) x - E f (k s) x =
      kernelConv 1 (fun y => ρ t y - ρ s y) x := by
    intro t s x
    unfold E
    rw [selfField_eq_kernelConv, selfField_eq_kernelConv]
    unfold kernelConv
    rw [← integral_sub (integrable_kernelConv_integrand 1 (hρint t) (hρabs t) x)
      (integrable_kernelConv_integrand 1 (hρint s) (hρabs s) x)]
    congr 1; funext y; rw [sub_smul]
  have hsub : ∀ t s x, |ρ t x - ρ s x| ≤ M := fun t s x => by
    rw [abs_sub_le_iff]
    constructor <;> linarith [((hD t).1 x).1, ((hD t).1 x).2, ((hD s).1 x).1, ((hD s).1 x).2]
  have hunif : ∀ t₀, ∀ ε > 0, ∀ᶠ t in 𝓝 t₀, ∀ x,
      ‖E f (k t) x - E f (k t₀) x‖ < ε := by
    intro t₀ ε hε
    set K := 4 * Real.pi * M with hK
    have hK0 : 0 ≤ K := by positivity
    set r := ε / (4 * (K + 1)) with hr_def
    have hr : 0 < r := by positivity
    set η := ε * r ^ 2 / 4 with hη_def
    have hη : 0 < η := by positivity
    filter_upwards [(hL1 t₀).eventually (gt_mem_nhds hη)] with t ht x
    rw [hdiff]
    have hb := norm_kernelConv_le 1 (ρ := fun y => ρ t y - ρ t₀ y)
      ((hρint t).sub (hρint t₀)) (hsub t t₀) hr x
    set I := ∫ y, |ρ t y - ρ t₀ y| with hI
    have h1 : K * r ≤ ε / 4 := by
      rw [hr_def, mul_div_assoc']
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    have h2 : (r ^ 2)⁻¹ * I ≤ ε / 4 := by
      calc _ ≤ (r ^ 2)⁻¹ * η := mul_le_mul_of_nonneg_left ht.le (by positivity)
           _ = ε / 4 := by rw [hη_def]; field_simp
    calc _ ≤ |(1 : ℝ)| * (4 * Real.pi * r * M + (r ^ 2)⁻¹ * I) := hb
      _ = K * r + (r ^ 2)⁻¹ * I := by rw [hK]; simp; ring
      _ < ε := by linarith
  rw [continuous_iff_continuousAt]
  rintro ⟨t₀, x₀⟩
  have hU : TendstoUniformly (fun p : ℝ × Pos => E f (k p.1)) (E f (k t₀))
      (𝓝 (t₀, x₀)) := by
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    filter_upwards [(continuous_fst.tendsto (t₀, x₀)).eventually (hunif t₀ ε hε)] with p hp x
    rw [dist_eq_norm, norm_sub_rev]; exact hp x
  exact hU.tendsto_comp ((thd_fl_field_lip hf (k t₀) (hki t₀)).continuous.continuousAt)
    (continuous_snd.tendsto _)

end ChaosF.Thd
