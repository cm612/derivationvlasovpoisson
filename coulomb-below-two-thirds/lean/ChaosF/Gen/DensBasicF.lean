module

public import ChaosF.Gen.DensBasicE
public import RepulsiveChaos.Restart.Shell.Taylor.Primitive

/-! # Density copies of the spatial-marginal and shell-flow lemmas (`dns_`, part F).

Bodies as in RepulsiveChaos `Likelihood/Identity.lean` (`dens_val_bound'`, `dens_fderiv_bound'`,
`slice_integrable'`, `rho_bound'`, `rho_lip'`, `rho_measurable`), `Step/Exterior/Mean.lean`
(`spatial_measurable`) and `Restart/Shell/Taylor/FlowLip.lean` (`shell_flow_lip`), with the datum
`RepulsiveData` replaced by `DensData` (for the first group) or `BaseData` (for the flow). -/

@[expose] public section

namespace ChaosF

section
open RepulsiveChaos
open MeasureTheory Set CoulombCutoff Filter Topology
open scoped ENNReal NNReal

lemma dns_spatial_measurable {T pad C c : ℝ} {f : ℝ → Phase → ℝ} (hf : DensData T pad C c f) {t : ℝ}
    (ht : t ∈ paddedWindow T pad) :
    Measurable (CoulombCutoff.spatialDensity f t) := by
  have hc : Continuous (fun p : Pos × Pos => f t p) := dns_density_continuous hf ht
  exact (hc.stronglyMeasurable.integral_prod_right' (ν := (volume : Measure Pos))).measurable

lemma dns_val_bound' {T pad C c : ℝ} {f : ℝ → Phase → ℝ} (hf : DensData T pad C c f) {t : ℝ}
    (ht : t ∈ paddedWindow T pad) (y v : Pos) :
    ‖f t (y, v)‖ ≤ |C| * Real.exp (-(c * ‖v‖)) := by
  have h1 : Real.exp (-c * (‖y‖ + ‖v‖)) ≤ Real.exp (-(c * ‖v‖)) := by
    apply Real.exp_le_exp.2
    have := mul_nonneg hf.c_pos.le (norm_nonneg y)
    nlinarith
  rw [Real.norm_of_nonneg (hf.positive t ht (y, v)).le]
  calc f t (y, v) ≤ C * Real.exp (-c * (‖y‖ + ‖v‖)) := (dns_density_bound hf ht (y, v)).2
    _ ≤ |C| * Real.exp (-c * (‖y‖ + ‖v‖)) :=
        mul_le_mul_of_nonneg_right (le_abs_self C) (Real.exp_pos _).le
    _ ≤ |C| * Real.exp (-(c * ‖v‖)) := mul_le_mul_of_nonneg_left h1 (abs_nonneg C)

lemma dns_fderiv_bound' {T pad C c : ℝ} {f : ℝ → Phase → ℝ} (hf : DensData T pad C c f) {t : ℝ}
    (ht : t ∈ paddedWindow T pad) (y v : Pos) :
    ‖fderiv ℝ (f t) (y, v)‖ ≤ |C| * Real.exp (-(c * ‖v‖)) := by
  have h1 : Real.exp (-c * (‖y‖ + ‖v‖)) ≤ Real.exp (-(c * ‖v‖)) := by
    apply Real.exp_le_exp.2
    have := mul_nonneg hf.c_pos.le (norm_nonneg y)
    nlinarith
  have hd := hf.density_derivatives t ht (y, v) 1 (by norm_num)
  rw [norm_iteratedFDeriv_one] at hd
  calc ‖fderiv ℝ (f t) (y, v)‖ ≤ C * Real.exp (-c * (‖y‖ + ‖v‖)) := hd
    _ ≤ |C| * Real.exp (-c * (‖y‖ + ‖v‖)) :=
        mul_le_mul_of_nonneg_right (le_abs_self C) (Real.exp_pos _).le
    _ ≤ |C| * Real.exp (-(c * ‖v‖)) := mul_le_mul_of_nonneg_left h1 (abs_nonneg C)

lemma dns_slice_integrable' {T pad C c : ℝ} {f : ℝ → Phase → ℝ} (hf : DensData T pad C c f) {t : ℝ}
    (ht : t ∈ paddedWindow T pad) (y : Pos) :
    Integrable (fun v : Pos => f t (y, v)) := by
  refine Integrable.mono' ((CoulombCutoff.integrable_exp_neg_const_mul_norm hf.c_pos).const_mul |C|)
    ((dns_density_continuous hf ht).comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun v => dns_val_bound' hf ht y v)

lemma dns_rho_bound' {T pad C c : ℝ} {f : ℝ → Phase → ℝ} (hf : DensData T pad C c f) {t : ℝ}
    (ht : t ∈ paddedWindow T pad) (y : Pos) :
    ‖CoulombCutoff.spatialDensity f t y‖ ≤ |C| * ∫ v : Pos, Real.exp (-(c * ‖v‖)) := by
  unfold CoulombCutoff.spatialDensity
  rw [← integral_const_mul]
  exact norm_integral_le_of_norm_le
    ((CoulombCutoff.integrable_exp_neg_const_mul_norm hf.c_pos).const_mul |C|)
    (Filter.Eventually.of_forall fun v => dns_val_bound' hf ht y v)

lemma dns_rho_lip' {T pad C c : ℝ} {f : ℝ → Phase → ℝ} (hf : DensData T pad C c f) {t : ℝ}
    (ht : t ∈ paddedWindow T pad) (y y' : Pos) :
    ‖CoulombCutoff.spatialDensity f t y - CoulombCutoff.spatialDensity f t y'‖ ≤
      |C| * (∫ v : Pos, Real.exp (-(c * ‖v‖))) * ‖y - y'‖ := by
  have hdiff : CoulombCutoff.spatialDensity f t y - CoulombCutoff.spatialDensity f t y' =
      ∫ v : Pos, (f t (y, v) - f t (y', v)) :=
    (integral_sub (dns_slice_integrable' hf ht y) (dns_slice_integrable' hf ht y')).symm
  rw [hdiff]
  have hmv : ∀ v : Pos, ‖f t (y, v) - f t (y', v)‖ ≤ |C| * Real.exp (-(c * ‖v‖)) * ‖y - y'‖ := by
    intro v
    have hg : ∀ x : Pos, HasFDerivAt (fun w : Pos => f t (w, v))
        ((fderiv ℝ (f t) (x, v)).comp (ContinuousLinearMap.inl ℝ Pos Pos)) x := fun x =>
      ((dns_dens_contDiffAt hf ht (x, v)).differentiableAt (by norm_num)).hasFDerivAt.comp x
        (hasFDerivAt_prodMk_left x v)
    have hinl : ‖ContinuousLinearMap.inl ℝ Pos Pos‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun u => by simp)
    have hbd : ∀ x ∈ (Set.univ : Set Pos),
        ‖fderiv ℝ (fun w : Pos => f t (w, v)) x‖ ≤ |C| * Real.exp (-(c * ‖v‖)) := by
      intro x _
      calc ‖fderiv ℝ (fun w : Pos => f t (w, v)) x‖
          = ‖(fderiv ℝ (f t) (x, v)).comp (ContinuousLinearMap.inl ℝ Pos Pos)‖ := by
            rw [(hg x).fderiv]
        _ ≤ ‖fderiv ℝ (f t) (x, v)‖ * ‖ContinuousLinearMap.inl ℝ Pos Pos‖ :=
            ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ ‖fderiv ℝ (f t) (x, v)‖ * 1 := mul_le_mul_of_nonneg_left hinl (norm_nonneg _)
        _ ≤ |C| * Real.exp (-(c * ‖v‖)) := by
            rw [mul_one]; exact dns_fderiv_bound' hf ht x v
    have := Convex.norm_image_sub_le_of_norm_fderiv_le (f := fun w : Pos => f t (w, v))
      (C := |C| * Real.exp (-(c * ‖v‖))) (s := Set.univ)
      (fun x _ => (hg x).differentiableAt) hbd convex_univ (Set.mem_univ y') (Set.mem_univ y)
    exact this
  calc ‖∫ v : Pos, (f t (y, v) - f t (y', v))‖
      ≤ ∫ v : Pos, |C| * Real.exp (-(c * ‖v‖)) * ‖y - y'‖ :=
        norm_integral_le_of_norm_le
          (((CoulombCutoff.integrable_exp_neg_const_mul_norm hf.c_pos).const_mul |C|).mul_const _)
          (Filter.Eventually.of_forall hmv)
    _ = |C| * (∫ v : Pos, Real.exp (-(c * ‖v‖))) * ‖y - y'‖ := by
        rw [integral_mul_const, integral_const_mul]

lemma dns_rho_measurable {T pad C c : ℝ} {f : ℝ → Phase → ℝ} (hf : DensData T pad C c f) {t : ℝ}
    (ht : t ∈ paddedWindow T pad) :
    Measurable (CoulombCutoff.spatialDensity f t) :=
  dns_spatial_measurable hf ht

/-- The time slice of a base datum is continuous (`lk_sp_slice_cont` for `BaseData`). -/
theorem dns_slice_cont {T pad C c : ℝ} {f : ℝ → Phase → ℝ} (hf : BaseData T pad C c f) {t : ℝ}
    (ht : t ∈ paddedWindow T pad) : Continuous (f t) := by
  have h : ContinuousOn (fun p : ℝ × Phase => f p.1 p.2) (paddedWindow T pad ×ˢ (univ : Set Phase)) :=
    hf.smooth.continuousOn
  have hc : Continuous (fun z : Phase => ((t, z) : ℝ × Phase)) := continuous_const.prodMk continuous_id
  exact h.comp_continuous hc (fun z => ⟨ht, mem_univ z⟩)

/-- The Coulomb kernel times the density is integrable (`integrable_rho_coul` for `DensData`). -/
lemma dns_integrable_rho_coul {T pad Cd cd : ℝ} {f : ℝ → Phase → ℝ} (hf : DensData T pad Cd cd f) {t : ℝ}
    (ht : t ∈ paddedWindow T pad) (y : Pos) :
    Integrable (fun x : Pos => CoulombCutoff.spatialDensity f t x •
      CoulombCutoff.coulombKernel 1 (y - x)) := by
  have hmeas : Measurable (fun x : Pos => CoulombCutoff.spatialDensity f t x •
      CoulombCutoff.coulombKernel 1 (y - x)) :=
    (dns_spatial_measurable hf ht).smul (by unfold CoulombCutoff.coulombKernel; fun_prop)
  have hbd : Integrable (fun x : Pos => rhoBound Cd cd * (if ‖y - x‖ ≤ 1 then (‖y - x‖ ^ 2)⁻¹ else 0)
      + CoulombCutoff.spatialDensity f t x) := by
    refine Integrable.add ?_ (dns_spatial_integrable hf ht)
    refine Integrable.const_mul ?_ _
    have := (integrable_inv_sq_ball 1).comp_sub_left y
    exact this
  refine Integrable.mono' hbd hmeas.aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_)
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (dns_spatial_nonneg hf ht x), norm_coulomb]
  have hρ := dns_spatial_le hf ht x
  have hρ0 := dns_spatial_nonneg hf ht x
  have hK : 0 ≤ (‖y - x‖ ^ 2)⁻¹ := by positivity
  by_cases h1 : ‖y - x‖ ≤ 1
  · simp only [h1, ite_true]
    nlinarith [mul_le_mul_of_nonneg_right hρ hK]
  · simp only [h1, ite_false, mul_zero, zero_add]
    have hn : 1 ≤ ‖y - x‖ := le_of_lt (not_le.mp h1)
    have : (‖y - x‖ ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith)
    nlinarith [mul_le_mul_of_nonneg_left this hρ0]

end

section
open RepulsiveChaos
open MeasureTheory Set Filter Topology

/-- Forward lag Lipschitz bound of the reference flow in the initial phase (`shell_flow_lip` for
`BaseData`): the field constant `C` of the base datum enters through `dns_reference_field_lip`. -/
theorem dns_shell_flow_lip {T pad C c : ℝ} {f : ℝ → Phase → ℝ} (hf : BaseData T pad C c f)
    {φ : ℝ → ℝ → Phase → Phase} (hφ : ReferenceFlow T pad f φ) {t b : ℝ}
    (ht : t ∈ paddedWindow T pad) (hcov : Icc t (t + b) ⊆ paddedWindow T pad) (hb : 0 ≤ b)
    (z1 z2 : Phase) :
    ∀ u ∈ Icc 0 b, ‖φ (t + u) t z1 - φ (t + u) t z2‖ ≤ Real.exp ((1 + C) * u) * ‖z1 - z2‖ := by
  have hW : ∀ x ∈ Icc 0 b, t + x ∈ paddedWindow T pad := fun x hx =>
    hcov ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hC0 : 0 ≤ C := hf.C_pos.le
  let g : ℝ → Phase := fun x => φ (t + x) t z1 - φ (t + x) t z2
  have hcont : ContinuousOn g (Icc 0 b) :=
    (flow_lag_continuousOn hφ ht hW z1).sub (flow_lag_continuousOn hφ ht hW z2)
  have hderiv : ∀ x ∈ Ico 0 b, HasDerivWithinAt g
      ((φ (t + x) t z1).2 - (φ (t + x) t z2).2,
        RepulsiveChaos.E f (t + x) (φ (t + x) t z1).1 - RepulsiveChaos.E f (t + x) (φ (t + x) t z2).1)
      (Ici x) x := by
    intro x hx
    have hs : t + x ∈ paddedWindow T pad := hW x (Ico_subset_Icc_self hx)
    have e1 := (hφ.deriv t ht (t + x) hs z1).comp_const_add t x
    have e2 := (hφ.deriv t ht (t + x) hs z2).comp_const_add t x
    exact ((e1.sub e2)).hasDerivWithinAt
  have hbound : ∀ x ∈ Ico 0 b,
      ‖((φ (t + x) t z1).2 - (φ (t + x) t z2).2,
        RepulsiveChaos.E f (t + x) (φ (t + x) t z1).1 - RepulsiveChaos.E f (t + x) (φ (t + x) t z2).1)‖ ≤
        (1 + C) * ‖g x‖ + 0 := by
    intro x hx
    have hs : t + x ∈ paddedWindow T pad := hW x (Ico_subset_Icc_self hx)
    have hL := dns_reference_field_lip hf (t + x) hs
    have hlip := hL.dist_le_mul (φ (t + x) t z1).1 (φ (t + x) t z2).1
    rw [dist_eq_norm, dist_eq_norm] at hlip
    have hgx : ‖g x‖ = ‖φ (t + x) t z1 - φ (t + x) t z2‖ := rfl
    have hfst : ‖(φ (t + x) t z1).1 - (φ (t + x) t z2).1‖ ≤ ‖g x‖ := by
      rw [hgx, ← Prod.fst_sub]; exact norm_fst_le _
    have hsnd : ‖(φ (t + x) t z1).2 - (φ (t + x) t z2).2‖ ≤ ‖g x‖ := by
      rw [hgx, ← Prod.snd_sub]; exact norm_snd_le _
    have hg0 : 0 ≤ ‖g x‖ := norm_nonneg _
    rw [Prod.norm_def]
    refine max_le ?_ ?_
    · have := hsnd
      nlinarith
    · have h1 : ‖RepulsiveChaos.E f (t + x) (φ (t + x) t z1).1 - RepulsiveChaos.E f (t + x) (φ (t + x) t z2).1‖ ≤
          C * ‖(φ (t + x) t z1).1 - (φ (t + x) t z2).1‖ := by
        exact hlip
      have h2 := mul_le_mul_of_nonneg_left hfst hC0
      have h3 : C * ‖g x‖ ≤ (1 + C) * ‖g x‖ := by nlinarith
      rw [add_zero]
      linarith
  have hg0 : ‖g 0‖ ≤ ‖z1 - z2‖ := by
    simp [g, hφ.self t ht z1, hφ.self t ht z2]
  have hK : (1 + C) ≠ 0 := by linarith
  intro u hu
  have key := norm_le_gronwallBound_of_norm_deriv_right_le (f := g)
    (f' := fun x => ((φ (t + x) t z1).2 - (φ (t + x) t z2).2,
      RepulsiveChaos.E f (t + x) (φ (t + x) t z1).1 - RepulsiveChaos.E f (t + x) (φ (t + x) t z2).1))
    (δ := ‖z1 - z2‖) (K := 1 + C) (ε := 0) hcont hderiv hg0
    (fun x hx => by simpa using hbound x hx) u hu
  rw [gronwallBound_of_K_ne_0 hK] at key
  have : g u = φ (t + u) t z1 - φ (t + u) t z2 := rfl
  rw [← this]
  simpa [mul_comm] using key

end

end ChaosF
