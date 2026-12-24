module

public import ThermalChaos.Infra.Smooth.PairIdentity
public import ThermalChaos.Infra.Smooth.Expansion
public import ThermalChaos.Infra.Torus.SplitBound
public import ThermalChaos.Infra.Torus.SplitShort

/-!
# GF3a part 2: the expansion `gf_form_expansion`

With `μ = mu g ρ`, `u_p = periodised g (eta a) (· - p)`, `V = gfV`, `R(x) = ∫ u_z(x) dμ(z)` (`gfRf`),
`W(x) = ∫ V(x - z) dμ(z)` (`gfWf`), the form `formIntegral g (green g) (Mfun g a ρ X)` expands by the
pair identities (`PairIdentity.lean`) and Fubini between `D = gfD g` and `μ` into the centred sum.
-/

@[expose] public section

namespace ThermalChaos.GreenProofs

open ThermalChaos MeasureTheory Set
open scoped ENNReal ContDiff

/-- `R(y) = ∫ u_z(y) dμ(z)`. -/
noncomputable def gfRf (g : Geometry) (a : ℝ) (μ : Measure (Position g)) (y : Pos) : ℝ :=
  ∫ z, periodised g (eta a) (y - z.val) ∂μ

/-- `W(x) = ∫ V(x - z) dμ(z)`. -/
noncomputable def gfWf (g : Geometry) (a : ℝ) (μ : Measure (Position g)) (x : Pos) : ℝ :=
  ∫ z, gfV g a (x - z.val) ∂μ

theorem gfq_u_cont (g : Geometry) (a : ℝ) (ha : 0 < a) (ha' : a < 1/16) (p : Pos) :
    Continuous (fun x => periodised g (eta a) (x - p)) := by
  cases g with
  | torus => exact (gfp_per_contDiff ha ha').continuous.comp (continuous_id.sub continuous_const)
  | trap om => exact (gd_eta_facts a ha).1.continuous.comp (continuous_id.sub continuous_const)

theorem gfq_psi_cont (g : Geometry) (a : ℝ) (ha : 0 < a) (ha' : a < 1/16) :
    Continuous (fun p : Pos × Position g => periodised g (eta a) (p.1 - p.2.val)) := by
  cases g with
  | torus =>
    exact (gfp_per_contDiff ha ha').continuous.comp
      (continuous_fst.sub (continuous_subtypeVal.comp continuous_snd))
  | trap om =>
    exact (gd_eta_facts a ha).1.continuous.comp
      (continuous_fst.sub (continuous_subtypeVal.comp continuous_snd))

instance gfq_D_sfinite (g : Geometry) : SFinite (gfD g) := by
  cases g with
  | torus => exact (inferInstance : SFinite (volume.restrict cell))
  | trap om => exact (inferInstance : SFinite (volume : Measure Pos))

/-- The joint kernel `(x, z) ↦ u_z(x)` is integrable against `D ⊗ μ`. -/
theorem gfq_psi_int (g : Geometry) (a : ℝ) (ha : 0 < a) (ha' : a < 1/16)
    (μ : Measure (Position g)) [IsProbabilityMeasure μ] :
    Integrable (fun p : Pos × Position g => periodised g (eta a) (p.1 - p.2.val)) ((gfD g).prod μ) := by
  cases g with
  | torus =>
    change Integrable _ ((volume.restrict cell).prod μ)
    haveI : IsFiniteMeasure (volume.restrict cell) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact lt_top_iff_ne_top.2 gfp_cell_finite⟩
    obtain ⟨C, hC⟩ := gfp_per_bdd ha ha'
    exact Integrable.of_bound (gfq_psi_cont .torus a ha ha').aestronglyMeasurable C
      (ae_of_all _ fun p => hC _)
  | trap om =>
    have hη := gd_eta_facts a ha
    have hfi : Integrable (eta a) := hη.1.continuous.integrable_of_hasCompactSupport hη.2.2.2.2.1
    exact gfp_prod_integrable μ (eta a) hfi hη.1.continuous (fun y : Position (.trap om) => y.val)
      measurable_subtypeVal

theorem gfq_Rf_int (g : Geometry) (a : ℝ) (ha : 0 < a) (ha' : a < 1/16)
    (μ : Measure (Position g)) [IsProbabilityMeasure μ] : Integrable (gfRf g a μ) (gfD g) :=
  (gfq_psi_int g a ha ha' μ).integral_prod_left

/-- Product of an integrable function and a bounded continuous one (order as in the statements). -/
theorem gfq_mul_bdd {D : Measure Pos} {g f : Pos → ℝ} (hg : Integrable g D) (hf : Continuous f) (B : ℝ)
    (hB : ∀ x, ‖f x‖ ≤ B) : Integrable (fun x => g x * f x) D :=
  (Integrable.bdd_mul hg hf.aestronglyMeasurable (ae_of_all _ hB)).congr (ae_of_all _ fun x => mul_comm _ _)

theorem gfq_W_cont (g : Geometry) (a : ℝ) (ha : 0 < a) (ha' : a < 1/16)
    (μ : Measure (Position g)) [IsProbabilityMeasure μ] : Continuous (gfWf g a μ) := by
  obtain ⟨B, hB⟩ := gfq_V_bdd g a ha ha'
  unfold gfWf
  refine continuous_of_dominated (bound := fun _ => B) (fun x => ?_) (fun x => ae_of_all _ fun z => hB _)
    (integrable_const B) (ae_of_all _ fun z => ?_)
  · exact ((gfq_V_cont g a ha).comp (continuous_const.sub continuous_subtypeVal)).aestronglyMeasurable
  · exact (gfq_V_cont g a ha).comp (continuous_id.sub continuous_const)

theorem gfq_W_bdd (g : Geometry) (a : ℝ) (ha : 0 < a) (ha' : a < 1/16)
    (μ : Measure (Position g)) [IsProbabilityMeasure μ] : ∃ B, ∀ x, ‖gfWf g a μ x‖ ≤ B := by
  obtain ⟨B, hB⟩ := gfq_V_bdd g a ha ha'
  refine ⟨B, fun x => ?_⟩
  have := norm_integral_le_of_norm_le_const (μ := μ) (f := fun z : Position g => gfV g a (x - z.val))
    (C := B) (ae_of_all _ fun z => hB _)
  simpa [gfWf, probReal_univ] using this

/-- Fubini between `D` and `μ` for `R · w`, `w` bounded continuous. -/
theorem gfq_R_fubini (g : Geometry) (a : ℝ) (ha : 0 < a) (ha' : a < 1/16)
    (μ : Measure (Position g)) [IsProbabilityMeasure μ] (w : Pos → ℝ) (hw : Continuous w) (B : ℝ)
    (hB : ∀ x, ‖w x‖ ≤ B) :
    Integrable (fun x => gfRf g a μ x * w x) (gfD g) ∧
      ∫ x, gfRf g a μ x * w x ∂(gfD g) = ∫ z, ∫ x, periodised g (eta a) (x - z.val) * w x ∂(gfD g) ∂μ := by
  have hΨ := gfq_psi_int g a ha ha' μ
  have hF : Integrable (fun p : Pos × Position g => w p.1 * periodised g (eta a) (p.1 - p.2.val))
      ((gfD g).prod μ) := by
    refine Integrable.mono' (hΨ.norm.const_mul B)
      ((hw.comp continuous_fst).mul (gfq_psi_cont g a ha ha')).aestronglyMeasurable
      (ae_of_all _ fun p => ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hB p.1) (norm_nonneg _)
  have e : ∀ x, gfRf g a μ x * w x = ∫ z, w x * periodised g (eta a) (x - z.val) ∂μ := by
    intro x
    unfold gfRf
    rw [← integral_mul_const]
    congr 1
    funext z
    ring
  refine ⟨?_, ?_⟩
  · refine hF.integral_prod_left.congr (ae_of_all _ fun x => ?_)
    exact (e x).symm
  · calc ∫ x, gfRf g a μ x * w x ∂(gfD g)
        = ∫ x, ∫ z, w x * periodised g (eta a) (x - z.val) ∂μ ∂(gfD g) := by
          congr 1
          funext x
          exact e x
      _ = ∫ z, ∫ x, periodised g (eta a) (x - z.val) * w x ∂(gfD g) ∂μ := by
          refine (integral_integral_swap hF).trans ?_
          congr 1
          funext z
          congr 1
          funext x
          ring

/-- `∫ u_p W = ∫ z, smoothGreen(p - z) dμ(z)`. -/
theorem gfq_W_pair (g : Geometry) (a : ℝ) (ha : 0 < a) (ha' : a < 1/16)
    (μ : Measure (Position g)) [IsProbabilityMeasure μ] (p : Pos) :
    ∫ x, periodised g (eta a) (x - p) * gfWf g a μ x ∂(gfD g) = ∫ z, smoothGreen g a (p - z.val) ∂μ := by
  obtain ⟨B, hB⟩ := gfq_V_bdd g a ha ha'
  have hu := gfq_u_int g a ha ha' p
  have hF : Integrable (fun q : Pos × Position g => periodised g (eta a) (q.1 - p) * gfV g a (q.1 - q.2.val))
      ((gfD g).prod μ) := by
    refine Integrable.mono' ((hu.norm.mul_prod (integrable_const (1 : ℝ))).const_mul B)
      ((((gfq_u_cont g a ha ha' p).comp continuous_fst).mul
        ((gfq_V_cont g a ha).comp (continuous_fst.sub (continuous_subtypeVal.comp continuous_snd))))).aestronglyMeasurable
      (ae_of_all _ fun q => ?_)
    rw [norm_mul]
    calc ‖periodised g (eta a) (q.1 - p)‖ * ‖gfV g a (q.1 - q.2.val)‖
        ≤ ‖periodised g (eta a) (q.1 - p)‖ * B :=
          mul_le_mul_of_nonneg_left (hB _) (norm_nonneg _)
      _ = B * (‖periodised g (eta a) (q.1 - p)‖ * 1) := by ring
  calc ∫ x, periodised g (eta a) (x - p) * gfWf g a μ x ∂(gfD g)
      = ∫ x, ∫ z, periodised g (eta a) (x - p) * gfV g a (x - z.val) ∂μ ∂(gfD g) := by
        congr 1
        funext x
        simp only [gfWf, integral_const_mul]
    _ = ∫ z, ∫ x, periodised g (eta a) (x - p) * gfV g a (x - z.val) ∂(gfD g) ∂μ :=
        integral_integral_swap hF
    _ = ∫ z, smoothGreen g a (p - z.val) ∂μ := by
        congr 1
        funext z
        exact gfq_pairB g a ha ha' p z.val

theorem gfq_green_cell (x : Pos) : IntegrableOn (fun y => green .torus (x - y)) cell := by
  have hG0 : IntegrableOn torusGreen cell := gb_torusGreen_spec.integrable_cell
  have hK : IntegrableOn (fun z => torusGreen (-z)) cell :=
    gb_cell_reflect_integrable gb_torusGreen_spec.periodic hG0
  have hKi : IntegrableOn (fun y => torusGreen (-(-x + y))) cell :=
    gc_cell_add_integrable (gb_neg_periodic gb_torusGreen_spec.periodic) hK (-x)
  exact hKi.congr (ae_of_all _ fun y => by
    show torusGreen (-(-x + y)) = torusGreen (x - y)
    congr 1
    abel)

/-- `∫_D green(x - y) R(y) dy = ∫ V(x - z) dμ(z)`, and the integrand is integrable. -/
theorem gfq_G_R (g : Geometry) (a : ℝ) (ha : 0 < a) (ha' : a < 1/16)
    (μ : Measure (Position g)) [IsProbabilityMeasure μ] (x : Pos) :
    Integrable (fun y => green g (x - y) * gfRf g a μ y) (gfD g) ∧
      ∫ y, green g (x - y) * gfRf g a μ y ∂(gfD g) = gfWf g a μ x := by
  cases g with
  | torus =>
    have hΦ : Integrable (fun y => ‖green .torus (x - y)‖) (volume.restrict cell) :=
      (gfq_green_cell x).norm
    obtain ⟨C, hC⟩ := gfp_per_bdd ha ha'
    have hF : Integrable (fun p : Pos × Position .torus =>
        green .torus (x - p.1) * periodised .torus (eta a) (p.1 - p.2.val)) ((gfD .torus).prod μ) := by
      refine Integrable.mono' ((hΦ.mul_prod (integrable_const (1 : ℝ))).const_mul C)
        ((((gfq_green_meas .torus).comp (measurable_const.sub measurable_fst)).aestronglyMeasurable).mul
          (gfq_psi_cont .torus a ha ha').aestronglyMeasurable) (ae_of_all _ fun p => ?_)
      show ‖green .torus (x - p.1) * per (eta a) (p.1 - p.2.val)‖ ≤ C * (‖green .torus (x - p.1)‖ * 1)
      rw [norm_mul]
      calc ‖green .torus (x - p.1)‖ * ‖per (eta a) (p.1 - p.2.val)‖
          ≤ ‖green .torus (x - p.1)‖ * C := mul_le_mul_of_nonneg_left (hC _) (norm_nonneg _)
        _ = C * (‖green .torus (x - p.1)‖ * 1) := by ring
    have hint := hF.integral_prod_left
    have hInt : Integrable (fun y => green .torus (x - y) * gfRf .torus a μ y) (gfD .torus) := by
      refine hint.congr (ae_of_all _ fun y => ?_)
      simp only [gfRf, integral_const_mul]
    refine ⟨hInt, ?_⟩
    calc ∫ y, green .torus (x - y) * gfRf .torus a μ y ∂(gfD .torus)
        = ∫ y, ∫ z, green .torus (x - y) * periodised .torus (eta a) (y - z.val) ∂μ ∂(gfD .torus) := by
          congr 1
          funext y
          simp only [gfRf, integral_const_mul]
      _ = ∫ z, ∫ y, green .torus (x - y) * periodised .torus (eta a) (y - z.val) ∂(gfD .torus) ∂μ :=
          integral_integral_swap hF
      _ = gfWf .torus a μ x := by
          unfold gfWf
          congr 1
          funext z
          exact gfq_pairA .torus a ha ha' x z.val
  | trap om =>
    show Integrable (fun y => green (.trap om) (x - y) * gfRf (.trap om) a μ y) volume ∧
      ∫ y, green (.trap om) (x - y) * gfRf (.trap om) a μ y = gfWf (.trap om) a μ x
    have hη := gd_eta_facts a ha
    have hηc : Continuous (eta a) := hη.1.continuous
    have hGnn : ∀ y : Pos, 0 ≤ green (.trap om) (x - y) := fun y => by
      show (0 : ℝ) ≤ ‖x - y‖⁻¹
      positivity
    have hmeas : AEStronglyMeasurable
        (fun p : Pos × Position (.trap om) => green (.trap om) (x - p.1) * eta a (p.1 - p.2.val))
        (volume.prod μ) :=
      (((gfq_green_meas (.trap om)).comp (measurable_const.sub measurable_fst)).mul
        (hηc.comp (continuous_fst.sub (continuous_subtypeVal.comp continuous_snd))).measurable).aestronglyMeasurable
    have hnorm : ∀ z : Position (.trap om),
        ∫ y, ‖green (.trap om) (x - y) * eta a (y - z.val)‖ = gfV (.trap om) a (x - z.val) := by
      intro z
      rw [← gfq_pairA (.trap om) a ha ha' x z.val]
      congr 1
      funext y
      rw [Real.norm_of_nonneg (mul_nonneg (hGnn y) (hη.2.1 _))]
      rfl
    have hVint : Integrable (fun z : Position (.trap om) => gfV (.trap om) a (x - z.val)) μ := by
      obtain ⟨B, hB⟩ := gfq_V_bdd (.trap om) a ha ha'
      exact Integrable.of_bound
        ((gfq_V_cont (.trap om) a ha).comp (continuous_const.sub continuous_subtypeVal)).aestronglyMeasurable
        B (ae_of_all _ fun z => hB _)
    have hjoint : Integrable
        (fun p : Pos × Position (.trap om) => green (.trap om) (x - p.1) * eta a (p.1 - p.2.val))
        (volume.prod μ) := by
      rw [integrable_prod_iff' hmeas]
      refine ⟨ae_of_all _ fun z => ?_, ?_⟩
      · exact gfq_K2 (.trap om) a ha ha' x z.val
      · refine hVint.congr (ae_of_all _ fun z => ?_)
        exact (hnorm z).symm
    have hInt : Integrable (fun y => green (.trap om) (x - y) * gfRf (.trap om) a μ y) volume := by
      refine hjoint.integral_prod_left.congr (ae_of_all _ fun y => ?_)
      simp only [gfRf, integral_const_mul]
      rfl
    refine ⟨hInt, ?_⟩
    calc ∫ y, green (.trap om) (x - y) * gfRf (.trap om) a μ y
        = ∫ y, ∫ z, green (.trap om) (x - y) * eta a (y - z.val) ∂μ := by
          congr 1
          funext y
          simp only [gfRf, integral_const_mul]
          rfl
      _ = ∫ z, ∫ y, green (.trap om) (x - y) * eta a (y - z.val) ∂volume ∂μ :=
          integral_integral_swap hjoint
      _ = gfWf (.trap om) a μ x := by
          unfold gfWf
          congr 1
          funext z
          exact gfq_pairA (.trap om) a ha ha' x z.val

/-- The inner integral `∫_D green(x - y) M(y) dy` of the form, `M = Mfun`. -/
theorem gfq_inner (g : Geometry) (a : ℝ) (ha : 0 < a) (ha' : a < 1/16)
    (μ : Measure (Position g)) [IsProbabilityMeasure μ] {N : ℕ} (X : Fin N → Position g) (x : Pos) :
    ∫ y, green g (x - y) * (∑ i, periodised g (eta a) (y - (X i).val) - (N : ℝ) * gfRf g a μ y) ∂(gfD g)
      = ∑ i, gfV g a (x - (X i).val) - (N : ℝ) * gfWf g a μ x := by
  have hpt : ∀ y, green g (x - y) * (∑ i, periodised g (eta a) (y - (X i).val) - (N : ℝ) * gfRf g a μ y)
      = (∑ i, green g (x - y) * periodised g (eta a) (y - (X i).val))
        - (N : ℝ) * (green g (x - y) * gfRf g a μ y) := by
    intro y
    rw [mul_sub, Finset.mul_sum]
    ring
  have hi1 : Integrable (fun y => ∑ i, green g (x - y) * periodised g (eta a) (y - (X i).val)) (gfD g) :=
    integrable_finsetSum _ fun i _ => gfq_K2 g a ha ha' x (X i).val
  have hi2 : Integrable (fun y => (N : ℝ) * (green g (x - y) * gfRf g a μ y)) (gfD g) :=
    (gfq_G_R g a ha ha' μ x).1.const_mul _
  calc ∫ y, green g (x - y) * (∑ i, periodised g (eta a) (y - (X i).val) - (N : ℝ) * gfRf g a μ y) ∂(gfD g)
      = ∫ y, (∑ i, green g (x - y) * periodised g (eta a) (y - (X i).val))
          - (N : ℝ) * (green g (x - y) * gfRf g a μ y) ∂(gfD g) := by
        congr 1
        funext y
        exact hpt y
    _ = ∫ y, ∑ i, green g (x - y) * periodised g (eta a) (y - (X i).val) ∂(gfD g)
          - ∫ y, (N : ℝ) * (green g (x - y) * gfRf g a μ y) ∂(gfD g) := integral_sub hi1 hi2
    _ = ∑ i, gfV g a (x - (X i).val) - (N : ℝ) * gfWf g a μ x := by
        rw [integral_finsetSum _ fun i _ => gfq_K2 g a ha ha' x (X i).val, integral_const_mul,
          (gfq_G_R g a ha ha' μ x).2]
        congr 1
        exact Finset.sum_congr rfl fun i _ => gfq_pairA g a ha ha' x (X i).val

/-- Factorisation of the form: `formIntegral K M = ∫_D M(x) (∫_D K(x-y) M(y) dy) dx`. -/
theorem gfq_formIntegral (g : Geometry) (K M : Pos → ℝ) :
    formIntegral g K M = ∫ x, M x * ∫ y, K (x - y) * M y ∂(gfD g) ∂(gfD g) := by
  cases g with
  | torus =>
    show ∫ x in cell, ∫ y in cell, K (x - y) * (M x * M y)
      = ∫ x in cell, M x * ∫ y in cell, K (x - y) * M y
    congr 1
    funext x
    rw [← integral_const_mul]
    congr 1
    funext y
    ring
  | trap om =>
    show ∫ x, ∫ y, K (x - y) * (M x * M y) = ∫ x, M x * ∫ y, K (x - y) * M y
    congr 1
    funext x
    rw [← integral_const_mul]
    congr 1
    funext y
    ring

/-- Algebra and integrability: the product of two finite sums, integrated term by term. -/
theorem gfq_expand {D : Measure Pos} {N : ℕ} (c : ℝ) (u V : Fin N → Pos → ℝ) (R W : Pos → ℝ)
    (h1 : ∀ i j, Integrable (fun x => u i x * V j x) D) (h2 : ∀ i, Integrable (fun x => u i x * W x) D)
    (h3 : ∀ j, Integrable (fun x => R x * V j x) D) (h4 : Integrable (fun x => R x * W x) D) :
    ∫ x, (∑ i, u i x - c * R x) * (∑ j, V j x - c * W x) ∂D =
      ∑ i, ∑ j, ∫ x, u i x * V j x ∂D - c * ∑ i, ∫ x, u i x * W x ∂D
        - c * ∑ j, ∫ x, R x * V j x ∂D + c * c * ∫ x, R x * W x ∂D := by
  have key : ∀ x, (∑ i, u i x - c * R x) * (∑ j, V j x - c * W x)
      = (∑ i, ∑ j, u i x * V j x) - c * (∑ i, u i x * W x) - c * (∑ j, R x * V j x)
        + c * c * (R x * W x) := by
    intro x
    rw [show (∑ i, u i x - c * R x) * (∑ j, V j x - c * W x)
        = (∑ i, u i x) * (∑ j, V j x) - c * ((∑ i, u i x) * W x) - c * (R x * ∑ j, V j x)
          + c * c * (R x * W x) by ring]
    simp only [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
  have hI1 : Integrable (fun x => ∑ i, ∑ j, u i x * V j x) D :=
    integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => h1 i j
  have hI2 : Integrable (fun x => ∑ i, u i x * W x) D := integrable_finsetSum _ fun i _ => h2 i
  have hI3 : Integrable (fun x => ∑ j, R x * V j x) D := integrable_finsetSum _ fun j _ => h3 j
  have J1 : ∫ x, (∑ i, ∑ j, u i x * V j x) ∂D = ∑ i, ∑ j, ∫ x, u i x * V j x ∂D := by
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => h1 i j]
    exact Finset.sum_congr rfl fun i _ => integral_finsetSum _ fun j _ => h1 i j
  have J2 : ∫ x, c * (∑ i, u i x * W x) ∂D = c * ∑ i, ∫ x, u i x * W x ∂D := by
    rw [integral_const_mul, integral_finsetSum _ fun i _ => h2 i]
  have J3 : ∫ x, c * (∑ j, R x * V j x) ∂D = c * ∑ j, ∫ x, R x * V j x ∂D := by
    rw [integral_const_mul, integral_finsetSum _ fun j _ => h3 j]
  have J4 : ∫ x, c * c * (R x * W x) ∂D = c * c * ∫ x, R x * W x ∂D := by
    rw [integral_const_mul]
  have hfun : (fun x => (∑ i, u i x - c * R x) * (∑ j, V j x - c * W x))
      = fun x => ((∑ i, ∑ j, u i x * V j x) - c * (∑ i, u i x * W x)) - c * (∑ j, R x * V j x)
        + c * c * (R x * W x) := funext key
  have hA : Integrable (fun x => (∑ i, ∑ j, u i x * V j x) - c * ∑ i, u i x * W x) D :=
    hI1.sub (hI2.const_mul c)
  have hB : Integrable (fun x => (∑ i, ∑ j, u i x * V j x) - c * (∑ i, u i x * W x)
      - c * ∑ j, R x * V j x) D := hA.sub (hI3.const_mul c)
  have hD : Integrable (fun x => c * c * (R x * W x)) D := h4.const_mul (c * c)
  have E1 : ∫ x, ((∑ i, ∑ j, u i x * V j x) - c * (∑ i, u i x * W x) - c * (∑ j, R x * V j x)
      + c * c * (R x * W x)) ∂D
      = ∫ x, ((∑ i, ∑ j, u i x * V j x) - c * (∑ i, u i x * W x) - c * (∑ j, R x * V j x)) ∂D
        + ∫ x, c * c * (R x * W x) ∂D := integral_add hB hD
  have E2 : ∫ x, ((∑ i, ∑ j, u i x * V j x) - c * (∑ i, u i x * W x) - c * (∑ j, R x * V j x)) ∂D
      = ∫ x, ((∑ i, ∑ j, u i x * V j x) - c * (∑ i, u i x * W x)) ∂D
        - ∫ x, c * (∑ j, R x * V j x) ∂D := integral_sub hA (hI3.const_mul c)
  have E3 : ∫ x, ((∑ i, ∑ j, u i x * V j x) - c * (∑ i, u i x * W x)) ∂D
      = ∫ x, (∑ i, ∑ j, u i x * V j x) ∂D - ∫ x, c * (∑ i, u i x * W x) ∂D :=
    integral_sub hI1 (hI2.const_mul c)
  rw [hfun, E1, E2, E3, J1, J2, J3, J4]

/-- The centred sum, expanded: `Σ_ij centered = Σ_ij h - N Σ_i rowMean_i - N Σ_j rowMean_j + N² ∫ rowMean`. -/
theorem gfq_centered_sum {α : Type*} [MeasurableSpace α] (ν : Measure α) (h : α → α → ℝ) {N : ℕ}
    (X : Fin N → α) :
    ∑ i, ∑ j, centered ν h (X i) (X j) = ∑ i, ∑ j, h (X i) (X j)
      - (N : ℝ) * ∑ i, rowMean ν h (X i) - (N : ℝ) * ∑ j, rowMean ν h (X j)
      + (N : ℝ) * (N : ℝ) * ∫ z, rowMean ν h z ∂ν := by
  unfold centered
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, Finset.mul_sum]
  ring

/-- GF3a. The expansion identity behind the K3 proof. -/
theorem gf_form_expansion (g : Geometry) (hg : ValidGeometry g) (Cρ : ℝ) (hC : 0 < Cρ)
    (ρ : Position g → ℝ) (hρ : probabilityDensity g Cρ ρ) (a : ℝ) (ha : 0 < a) (ha' : a < 1/16)
    (N : ℕ) (X : Fin N → Position g) :
    ∑ i, ∑ j, centered (mu g ρ) (fun x y => smoothGreen g a (x.val - y.val)) (X i) (X j) =
      formIntegral g (green g) (Mfun g a ρ X) := by
  haveI : IsProbabilityMeasure (mu g ρ) := EquilibriumProofs.mu_probability_proof g Cρ ρ hρ
  obtain ⟨B, hB⟩ := gfq_V_bdd g a ha ha'
  obtain ⟨BW, hBW⟩ := gfq_W_bdd g a ha ha' (mu g ρ)
  -- symmetry of the smoothed kernel
  have hsym : ∀ x y : Pos, smoothGreen g a (x - y) = smoothGreen g a (y - x) := by
    intro x y
    have h := ge_smooth_even g hg a ha (y - x)
    rw [neg_sub] at h
    exact h
  -- the form as an integral of `Mfun` against the potential
  rw [gfq_formIntegral]
  have hM : ∀ x : Pos, ∫ y, green g (x - y) * Mfun g a ρ X y ∂(gfD g)
      = ∑ i, gfV g a (x - (X i).val) - (N : ℝ) * gfWf g a (mu g ρ) x :=
    fun x => gfq_inner g a ha ha' (mu g ρ) X x
  simp only [hM]
  -- integrability of the four basic products
  have h1 : ∀ i j, Integrable (fun x => periodised g (eta a) (x - (X i).val) * gfV g a (x - (X j).val))
      (gfD g) := fun i j =>
    gfq_mul_bdd (gfq_u_int g a ha ha' (X i).val)
      ((gfq_V_cont g a ha).comp (continuous_id.sub continuous_const)) B (fun x => hB _)
  have h2 : ∀ i, Integrable (fun x => periodised g (eta a) (x - (X i).val) * gfWf g a (mu g ρ) x) (gfD g) :=
    fun i => gfq_mul_bdd (gfq_u_int g a ha ha' (X i).val) (gfq_W_cont g a ha ha' (mu g ρ)) BW (fun x => hBW x)
  have h3 : ∀ j, Integrable (fun x => gfRf g a (mu g ρ) x * gfV g a (x - (X j).val)) (gfD g) :=
    fun j => gfq_mul_bdd (gfq_Rf_int g a ha ha' (mu g ρ))
      ((gfq_V_cont g a ha).comp (continuous_id.sub continuous_const)) B (fun x => hB _)
  have h4 : Integrable (fun x => gfRf g a (mu g ρ) x * gfWf g a (mu g ρ) x) (gfD g) :=
    gfq_mul_bdd (gfq_Rf_int g a ha ha' (mu g ρ)) (gfq_W_cont g a ha ha' (mu g ρ)) BW (fun x => hBW x)
  -- expansion
  have hexp := gfq_expand (N : ℝ) (fun i x => periodised g (eta a) (x - (X i).val))
    (fun j x => gfV g a (x - (X j).val)) (gfRf g a (mu g ρ)) (gfWf g a (mu g ρ)) h1 h2 h3 h4
  -- evaluation of the four families of integrals
  have e1 : ∀ i j, ∫ x, periodised g (eta a) (x - (X i).val) * gfV g a (x - (X j).val) ∂(gfD g)
      = smoothGreen g a ((X i).val - (X j).val) :=
    fun i j => gfq_pairB g a ha ha' (X i).val (X j).val
  have e2 : ∀ i, ∫ x, periodised g (eta a) (x - (X i).val) * gfWf g a (mu g ρ) x ∂(gfD g)
      = ∫ z, smoothGreen g a ((X i).val - z.val) ∂(mu g ρ) :=
    fun i => gfq_W_pair g a ha ha' (mu g ρ) (X i).val
  have e3 : ∀ j, ∫ x, gfRf g a (mu g ρ) x * gfV g a (x - (X j).val) ∂(gfD g)
      = ∫ z, smoothGreen g a (z.val - (X j).val) ∂(mu g ρ) := by
    intro j
    refine (gfq_R_fubini g a ha ha' (mu g ρ) (fun x => gfV g a (x - (X j).val))
      ((gfq_V_cont g a ha).comp (continuous_id.sub continuous_const)) B (fun x => hB _)).2.trans ?_
    congr 1
    funext z
    exact gfq_pairB g a ha ha' z.val (X j).val
  have e4 : ∫ x, gfRf g a (mu g ρ) x * gfWf g a (mu g ρ) x ∂(gfD g)
      = ∫ z, ∫ z', smoothGreen g a (z.val - z'.val) ∂(mu g ρ) ∂(mu g ρ) :=
    (gfq_R_fubini g a ha ha' (mu g ρ) (gfWf g a (mu g ρ)) (gfq_W_cont g a ha ha' (mu g ρ)) BW
      (fun x => hBW x)).2.trans (by
        congr 1
        funext z
        exact gfq_W_pair g a ha ha' (mu g ρ) z.val)
  -- the rows of the centred sum
  have hrowj : ∀ j, ∫ y, smoothGreen g a ((X j).val - y.val) ∂(mu g ρ)
      = ∫ z, smoothGreen g a (z.val - (X j).val) ∂(mu g ρ) := by
    intro j
    congr 1
    funext z
    exact hsym _ _
  have hexp' : ∫ x, Mfun g a ρ X x * (∑ j, gfV g a (x - (X j).val) - (N : ℝ) * gfWf g a (mu g ρ) x)
      ∂(gfD g) = ∑ i, ∑ j, ∫ x, periodised g (eta a) (x - (X i).val) * gfV g a (x - (X j).val) ∂(gfD g)
        - (N : ℝ) * ∑ i, ∫ x, periodised g (eta a) (x - (X i).val) * gfWf g a (mu g ρ) x ∂(gfD g)
        - (N : ℝ) * ∑ j, ∫ x, gfRf g a (mu g ρ) x * gfV g a (x - (X j).val) ∂(gfD g)
        + (N : ℝ) * (N : ℝ) * ∫ x, gfRf g a (mu g ρ) x * gfWf g a (mu g ρ) x ∂(gfD g) := hexp
  have hC' := gfq_centered_sum (mu g ρ) (fun x y => smoothGreen g a (x.val - y.val)) X
  rw [hC', hexp']
  simp only [rowMean, hrowj, e1, e2, e3, e4]

/-- K3 positivity with the expansion proved here: the frozen `smooth_positive_form` statement. -/
theorem smooth_positive_form_full (g : Geometry) (hg : ValidGeometry g)
    (Cρ : ℝ) (hC : 0 < Cρ) (ρ : Position g → ℝ) (hρ : probabilityDensity g Cρ ρ)
    (a : ℝ) (ha : 0 < a) (ha' : a < 1/16) (N : ℕ) (X : Fin N → Position g) :
    0 ≤ ∑ i, ∑ j, centered (mu g ρ) (fun x y => smoothGreen g a (x.val-y.val))
      (X i) (X j) :=
  smooth_positive_form_proof g hg Cρ hC ρ hρ a ha ha' N X
    (gf_form_expansion g hg Cρ hC ρ hρ a ha ha' N X)


end ThermalChaos.GreenProofs
