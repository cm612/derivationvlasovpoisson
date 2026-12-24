module

public import RieszChaos.ProofsB.InterfaceAudit
public import RieszChaos.ProofsB.BackwardVelDensity
public import RieszChaos.ProofsB.BackwardRieszConv
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Group.MeasurableEquiv
public import CoulombCutoff.Infra.Potential.LocalIntegrability

/-!
# The physical-variable identity for the transposed pulled-back kernel action

For `g : Phase → ℝ` and `z : Phase`, the action
`∫ z', transposedKernel (pulledBackKernel 2 f Φ t) z z' * g z' ∂(vlasovMeasure f 0)`
is rewritten, using `f_t ψ_t = ∇_v f_t`, as
`- bp_rieszConv (bp_Hv f Φ t g) (position (Φ t 0 z)) - bp_Epart f Φ t g`,
where `bp_Hv f Φ t g x = ∫ v, g(Φ 0 t (x,v)) • ∇_v f_t(x,v) dv` and
`bp_Epart f Φ t g = ∫ y, g(Φ 0 t y) * ⟪∇_v f_t(y), E_t(x_y)⟫ dy`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology InnerProductSpace

namespace RieszChaos.ProofsB

open RieszChaos RieszChaos.Proofs

noncomputable section

/-! ## The score identity and the force kernel -/

lemma bp_score_identity {T : ℝ} {f : ℝ → Phase → ℝ} (h : PathLossProfile T f)
    {t : ℝ} (ht : t ∈ profileTimeInterval T) (z : Phase) (w : Pos) :
    f t z * ⟪velocityScore f t z, w⟫_ℝ = ⟪bp_Vf f t z, w⟫_ℝ := by
  rw [bp_Vf_inner]
  exact pl_score_inner h ht z w

lemma bp_linearisedKernel_eq {T : ℝ} {f : ℝ → Phase → ℝ} (h : PathLossProfile T f)
    {t : ℝ} (ht : t ∈ profileTimeInterval T) (y w : Phase) :
    f t y * linearisedKernel 2 f t y w =
      ⟪bp_Vf f t y, linearisedForceKernel 2 f t y w⟫_ℝ := by
  rw [linearisedKernel]
  exact bp_score_identity h ht y (linearisedForceKernel 2 f t y w)

/-- Rewrite the transposed pulled-back kernel action in physical Vlasov
coordinates and on Lebesgue volume. -/
lemma bp_kernelAct_eq_phys {T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hbase : PathLossProfile T f) (hframe : IsVlasovFrame 2 T f Φ) {t : ℝ}
    (ht : t ∈ profileTimeInterval T) (g : Phase → ℝ) (z : Phase) :
    ∫ z' : Phase, transposedKernel (pulledBackKernel 2 f Φ t) z z' * g z'
        ∂(vlasovMeasure f 0)
      = ∫ y : Phase, f t y * (linearisedKernel 2 f t y (Φ t 0 z) * g (Φ 0 t y))
          ∂(volume : Measure Phase) := by
  rw [integral_transposedKernel_pulledBack_eq hframe ht z g]
  have h := pl_vlasov_integral hbase ht
    (fun y : Phase => linearisedKernel 2 f t y (Φ t 0 z) * g (Φ 0 t y))
  rw [h]
  simp only [smul_eq_mul]

/-! ## The E-part -/

/-- The `E_t`-part of the action, as an integral in physical variables. -/
def bp_Epart (f : ℝ → Phase → ℝ) (Φ : ℝ → ℝ → Phase → Phase) (t : ℝ)
    (g : Phase → ℝ) : ℝ :=
  ∫ y : Phase, g (Φ 0 t y) * ⟪bp_Vf f t y, rieszField 2 f t (position y)⟫_ℝ
    ∂(volume : Measure Phase)

/-- The `K`-part of the action, as an integral in physical variables. -/
def bp_Kpart (f : ℝ → Phase → ℝ) (Φ : ℝ → ℝ → Phase → Phase) (t : ℝ)
    (g : Phase → ℝ) (z : Phase) : ℝ :=
  ∫ y : Phase, g (Φ 0 t y) *
    ⟪bp_Vf f t y, rieszKernel 2 (position y - position (Φ t 0 z))⟫_ℝ
    ∂(volume : Measure Phase)

lemma bp_integrable_Epart_integrand {T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hbase : PathLossProfile T f) (hframe : IsVlasovFrame 2 T f Φ) {t : ℝ}
    (ht : t ∈ profileTimeInterval T) {g : Phase → ℝ} {A : ℝ}
    (hg0 : ContDiff ℝ 1 g) (hgval : ∀ z : Phase, |g z| ≤ A) :
    Integrable (fun y : Phase =>
      g (Φ 0 t y) * ⟪bp_Vf f t y, rieszField 2 f t (position y)⟫_ℝ)
      (volume : Measure Phase) := by
  obtain ⟨C1, hC10, hC1⟩ := bp_decay_fderiv_24 hbase
  have hC1t : ∀ z : Phase, ‖fderiv ℝ (f t) z‖ ≤ C1 * japaneseBracket z ^ (-(24 : ℝ)) :=
    fun z => hC1 t ht z
  obtain ⟨CE, hCE0, hCE⟩ := pl_field_bounded hbase
  have hA0 : 0 ≤ A := by
    have h := hgval 0
    have := abs_nonneg (g 0)
    linarith
  -- integrability of the decay majorant on phase space
  have hmaj : Integrable (fun y : Phase =>
      A * C1 * CE * japaneseBracket y ^ (-(24 : ℝ))) (volume : Measure Phase) := by
    have h := (pr_jb_rpow_integrable (r := 24) (by norm_num)).const_mul (A * C1 * CE)
    simpa [mul_assoc] using h
  refine hmaj.mono' ?_ (Filter.Eventually.of_forall fun y => ?_)
  · have hcont : Continuous (fun y : Phase =>
        g (Φ 0 t y) * ⟪bp_Vf f t y, rieszField 2 f t (position y)⟫_ℝ) := by
      have hg : Continuous fun y : Phase => g (Φ 0 t y) := by
        have hΦ : Continuous fun y : Phase => Φ 0 t y := by
          have hcd := bp_flow_back_contDiff hframe ht
          exact hcd.continuous
        exact hg0.continuous.comp hΦ
      have hVf : Continuous fun y : Phase => bp_Vf f t y :=
        (bp_Vf_contDiff (hbase.contDiff_two t ht)).continuous
      have hE : Continuous fun y : Phase => rieszField 2 f t (position y) :=
        pl_field_continuous hbase ht
      exact hg.mul (hVf.inner hE)
    exact hcont.aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_mul]
    have hgabs : |g (Φ 0 t y)| ≤ A := hgval _
    have hVf : ‖bp_Vf f t y‖ ≤ C1 * japaneseBracket y ^ (-(24 : ℝ)) := by
      refine (bp_norm_bp_Vf_le f t y).trans ((hC1t y).trans ?_)
      exact le_rfl
    have hE : ‖rieszField 2 f t (position y)‖ ≤ CE := hCE t ht (position y)
    have hinner : |⟪bp_Vf f t y, rieszField 2 f t (position y)⟫_ℝ| ≤
        ‖bp_Vf f t y‖ * ‖rieszField 2 f t (position y)‖ := abs_real_inner_le_norm _ _
    have hjb0 : 0 ≤ japaneseBracket y ^ (-(24 : ℝ)) :=
      Real.rpow_nonneg (japaneseBracket_pos y).le _
    calc |g (Φ 0 t y)| * |⟪bp_Vf f t y, rieszField 2 f t (position y)⟫_ℝ|
        ≤ A * (‖bp_Vf f t y‖ * ‖rieszField 2 f t (position y)‖) :=
          mul_le_mul hgabs hinner (abs_nonneg _) hA0
      _ ≤ A * ((C1 * japaneseBracket y ^ (-(24 : ℝ))) * CE) := by
          gcongr
      _ = A * C1 * CE * japaneseBracket y ^ (-(24 : ℝ)) := by ring

/-- The inner product with a fixed vector, as a continuous linear map. -/
def bp_innerCLM (v : Pos) : Pos →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun w : Pos => inner ℝ v w
      map_add' := fun a b => inner_add_right (𝕜 := ℝ) v a b
      map_smul' := fun c a => by
        rw [real_inner_smul_right]
        rfl }
    ‖v‖ (fun w => by
      rw [Real.norm_eq_abs]
      exact norm_inner_le_norm (𝕜 := ℝ) v w)

@[simp] lemma bp_innerCLM_apply (v w : Pos) : bp_innerCLM v w = inner ℝ v w := rfl

/-- Integrability of the velocity slice `v ↦ g(Φ 0 t (x,v)) • bp_Vf f t (x,v)`. -/
lemma bp_integrable_slice {T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hbase : PathLossProfile T f) (hframe : IsVlasovFrame 2 T f Φ) {t : ℝ}
    (ht : t ∈ profileTimeInterval T) {g : Phase → ℝ} {A : ℝ}
    (hg0 : ContDiff ℝ 1 g) (hgval : ∀ z : Phase, |g z| ≤ A) (x : Pos) :
    Integrable (fun v : Pos => g (Φ 0 t (x, v)) • bp_Vf f t (x, v))
      (volume : Measure Pos) := by
  obtain ⟨C1, hC10, hC1⟩ := bp_decay_fderiv_24 hbase
  have hC1t : ∀ z : Phase, ‖fderiv ℝ (f t) z‖ ≤ C1 * japaneseBracket z ^ (-(24 : ℝ)) :=
    fun z => hC1 t ht z
  have h2 : ContDiff ℝ 2 (f t) := hbase.contDiff_two t ht
  have hΦcd : ContDiff ℝ 1 (fun w : Phase => Φ 0 t w) := bp_flow_back_contDiff hframe ht
  have hVfcd : ContDiff ℝ 1 (bp_Vf f t) := bp_Vf_contDiff h2
  have hA0 : 0 ≤ A := by
    have h := hgval 0
    have := abs_nonneg (g 0)
    linarith
  have hcont : Continuous (fun v : Pos => g (Φ 0 t (x, v)) • bp_Vf f t (x, v)) := by
    have hc1 : Continuous (fun v : Pos => g (Φ 0 t (x, v))) :=
      hg0.continuous.comp (hΦcd.continuous.comp (continuous_const.prodMk continuous_id))
    have hc2 : Continuous (fun v : Pos => bp_Vf f t (x, v)) :=
      hVfcd.continuous.comp (continuous_const.prodMk continuous_id)
    exact hc1.smul hc2
  refine ((integrable_one_add_norm_sq_rpow_neg (p := 6) (by norm_num)).const_mul
    (A * C1)).mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun v => ?_)
  rw [norm_smul]
  have hgabs : ‖g (Φ 0 t (x, v))‖ ≤ A := by
    simpa [Real.norm_eq_abs] using hgval (Φ 0 t (x, v))
  have hVf : ‖bp_Vf f t (x, v)‖ ≤ C1 * (1 + ‖v‖ ^ 2) ^ (-6 : ℝ) := by
    refine (bp_norm_bp_Vf_le f t (x, v)).trans ((hC1t (x, v)).trans ?_)
    exact mul_le_mul_of_nonneg_left (bp_jb_neg24_le_velocity x v) hC10
  calc ‖g (Φ 0 t (x, v))‖ * ‖bp_Vf f t (x, v)‖
      ≤ A * (C1 * (1 + ‖v‖ ^ 2) ^ (-6 : ℝ)) :=
        mul_le_mul hgabs hVf (norm_nonneg _) hA0
    _ = A * C1 * (1 + ‖v‖ ^ 2) ^ (-6 : ℝ) := by ring

lemma bp_Epart_eq {T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hbase : PathLossProfile T f) (hframe : IsVlasovFrame 2 T f Φ) {t : ℝ}
    (ht : t ∈ profileTimeInterval T) {g : Phase → ℝ} {A : ℝ}
    (hg0 : ContDiff ℝ 1 g) (hgval : ∀ z : Phase, |g z| ≤ A) :
    bp_Epart f Φ t g =
      ∫ x : Pos, ⟪bp_Hv f Φ t g x, rieszField 2 f t x⟫_ℝ ∂(volume : Measure Pos) := by
  have hW : ∀ x v : Pos,
      g (Φ 0 t (x, v)) * ⟪bp_Vf f t (x, v), rieszField 2 f t x⟫_ℝ
        = ⟪g (Φ 0 t (x, v)) • bp_Vf f t (x, v), rieszField 2 f t x⟫_ℝ := by
    intro x v
    rw [inner_smul_left]
    simp
  have hInt : Integrable (fun p : Pos × Pos =>
      ⟪g (Φ 0 t (p.1, p.2)) • bp_Vf f t (p.1, p.2), rieszField 2 f t p.1⟫_ℝ)
      (volume.prod volume) := by
    have h := bp_integrable_Epart_integrand hbase hframe ht hg0 hgval
    rw [Measure.volume_eq_prod Pos Pos] at h
    refine h.congr (Filter.Eventually.of_forall fun p => ?_)
    exact hW p.1 p.2
  have hstep1 : ∀ x : Pos, ∫ v : Pos,
      ⟪g (Φ 0 t (x, v)) • bp_Vf f t (x, v), rieszField 2 f t x⟫_ℝ
        = ⟪bp_Hv f Φ t g x, rieszField 2 f t x⟫_ℝ := by
    intro x
    have hint_v := bp_integrable_slice hbase hframe ht hg0 hgval x
    have hcomm := (bp_innerCLM (rieszField 2 f t x)).integral_comp_comm hint_v
    have h1 : (fun v : Pos => ⟪g (Φ 0 t (x, v)) • bp_Vf f t (x, v), rieszField 2 f t x⟫_ℝ)
        = fun v : Pos => bp_innerCLM (rieszField 2 f t x)
            (g (Φ 0 t (x, v)) • bp_Vf f t (x, v)) := by
      funext v
      rw [bp_innerCLM_apply, real_inner_comm]
    rw [h1, hcomm, bp_innerCLM_apply, real_inner_comm]
    rfl
  calc bp_Epart f Φ t g
      = ∫ y : Phase, g (Φ 0 t y) * ⟪bp_Vf f t y, rieszField 2 f t (position y)⟫_ℝ
          ∂(volume : Measure Phase) := rfl
    _ = ∫ y : Phase, ⟪g (Φ 0 t y) • bp_Vf f t y, rieszField 2 f t y.1⟫_ℝ
          ∂(volume : Measure Phase) := by
        congr 1
        funext y
        exact hW y.1 y.2
    _ = ∫ p : Pos × Pos,
          ⟪g (Φ 0 t (p.1, p.2)) • bp_Vf f t (p.1, p.2), rieszField 2 f t p.1⟫_ℝ
          ∂(volume.prod volume) := by
        rw [Measure.volume_eq_prod Pos Pos]
    _ = ∫ x : Pos, ∫ v : Pos,
          ⟪g (Φ 0 t (x, v)) • bp_Vf f t (x, v), rieszField 2 f t x⟫_ℝ
          ∂(volume : Measure Pos) ∂(volume : Measure Pos) := by
        rw [integral_prod _ hInt]
    _ = ∫ x : Pos, ⟪bp_Hv f Φ t g x, rieszField 2 f t x⟫_ℝ ∂(volume : Measure Pos) := by
        congr 1
        funext x
        exact hstep1 x

/-! ## The K-part -/

lemma bp_norm_rieszKernel_le (u : Pos) : ‖rieszKernel 2 u‖ ≤ ‖u‖ ^ (-2 : ℝ) := by
  by_cases hu : u = 0
  · subst hu
    simp [rieszKernel_zero]
  · rw [norm_rieszKernel 2 hu]

lemma bp_integrable_rpow_sub_sq_ball (x_z : Pos) :
    IntegrableOn (fun x : Pos => ‖x - x_z‖ ^ (-2 : ℝ)) (Metric.ball x_z 1) volume := by
  have hbase := CoulombCutoff.integrableOn_rpow_norm_ball (s := 2) (r := 1)
    (by norm_num) (by norm_num)
  have hmp := (volume : Measure Pos).measurePreserving_sub_left x_z
  have himg := hmp.integrableOn_image (measurableEmbedding_subLeft x_z)
    (f := fun x : Pos => ‖x - x_z‖ ^ (-2 : ℝ)) (s := Metric.ball (0 : Pos) 1)
  have himage : (fun t : Pos => x_z - t) '' Metric.ball (0 : Pos) 1 =
      Metric.ball x_z 1 := by
    ext x
    constructor
    · rintro ⟨t, ht, rfl⟩
      rw [Metric.mem_ball, dist_zero_right] at ht
      rw [Metric.mem_ball, dist_eq_norm]
      rw [show x_z - t - x_z = -t by abel, norm_neg]
      exact ht
    · intro hx
      refine ⟨x_z - x, ?_, by abel⟩
      rw [Metric.mem_ball, dist_eq_norm] at hx
      rw [Metric.mem_ball, dist_zero_right]
      rw [show x_z - x = -(x - x_z) by abel, norm_neg]
      exact hx
  rw [himage] at himg
  rw [himg]
  change IntegrableOn (fun t : Pos => ‖x_z - t - x_z‖ ^ (-2 : ℝ)) (Metric.ball (0 : Pos) 1) volume
  have heq : (fun t : Pos => ‖x_z - t - x_z‖ ^ (-2 : ℝ)) = fun t => ‖t‖ ^ (-2 : ℝ) := by
    funext t
    rw [show x_z - t - x_z = -t by abel, norm_neg]
  rw [heq]
  exact hbase

lemma bp_integrable_Qx (x_z : Pos) :
    Integrable (fun x : Pos => (1 + ‖x‖ ^ 2) ^ (-6 : ℝ) * ‖x - x_z‖ ^ (-2 : ℝ))
      (volume : Measure Pos) := by
  let B : Set Pos := Metric.ball x_z 1
  have hBall := bp_integrable_rpow_sub_sq_ball x_z
  have hmeas : Measurable (fun x : Pos =>
      (1 + ‖x‖ ^ 2) ^ (-6 : ℝ) * ‖x - x_z‖ ^ (-2 : ℝ)) := by
    have h1 : Measurable (fun x : Pos => (1 + ‖x‖ ^ 2) ^ (-6 : ℝ)) :=
      (measurable_const.add ((measurable_norm).pow_const 2)).pow_const _
    have h2 : Measurable (fun x : Pos => ‖x - x_z‖ ^ (-2 : ℝ)) :=
      ((measurable_id.sub_const x_z).norm).pow_const _
    exact h1.mul h2
  have h1 : IntegrableOn (fun x : Pos => (1 + ‖x‖ ^ 2) ^ (-6 : ℝ) * ‖x - x_z‖ ^ (-2 : ℝ))
      B volume := by
    refine Integrable.mono' (μ := volume.restrict B) hBall hmeas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
    rw [Real.norm_eq_abs, abs_mul]
    have hA : |(1 + ‖x‖ ^ 2) ^ (-6 : ℝ)| ≤ 1 := by
      rw [abs_of_nonneg (Real.rpow_nonneg (by positivity) _)]
      exact Real.rpow_le_one_of_one_le_of_nonpos (by nlinarith [sq_nonneg ‖x‖]) (by norm_num)
    have hB : |‖x - x_z‖ ^ (-2 : ℝ)| = ‖x - x_z‖ ^ (-2 : ℝ) :=
      abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
    rw [hB]
    exact mul_le_of_le_one_left (Real.rpow_nonneg (norm_nonneg _) _) hA
  have hcomp : Integrable (fun x : Pos => (1 + ‖x‖ ^ 2) ^ (-6 : ℝ)) (volume : Measure Pos) :=
    integrable_one_add_norm_sq_rpow_neg (p := 6) (by norm_num)
  have h2 : IntegrableOn (fun x : Pos => (1 + ‖x‖ ^ 2) ^ (-6 : ℝ) * ‖x - x_z‖ ^ (-2 : ℝ))
      Bᶜ volume := by
    refine Integrable.mono' (μ := volume.restrict Bᶜ) hcomp.integrableOn hmeas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_ball.compl] with x hx
    rw [Real.norm_eq_abs, abs_mul]
    have hx' : ¬ dist x x_z < 1 := by simpa [B, Metric.mem_ball] using hx
    have hge : (1 : ℝ) ≤ ‖x - x_z‖ := by
      have h1' : ¬ ‖x - x_z‖ < 1 := by simpa [dist_eq_norm] using hx'
      linarith
    have hA : |(1 + ‖x‖ ^ 2) ^ (-6 : ℝ)| = (1 + ‖x‖ ^ 2) ^ (-6 : ℝ) :=
      abs_of_nonneg (Real.rpow_nonneg (by positivity) _)
    rw [hA]
    calc (1 + ‖x‖ ^ 2) ^ (-6 : ℝ) * |‖x - x_z‖ ^ (-2 : ℝ)|
        = (1 + ‖x‖ ^ 2) ^ (-6 : ℝ) * ‖x - x_z‖ ^ (-2 : ℝ) := by
          rw [abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
      _ ≤ (1 + ‖x‖ ^ 2) ^ (-6 : ℝ) * 1 := by
          gcongr
          exact Real.rpow_le_one_of_one_le_of_nonpos hge (by norm_num)
      _ = (1 + ‖x‖ ^ 2) ^ (-6 : ℝ) := mul_one _
  have hunion := h1.union h2
  have hEq : B ∪ Bᶜ = (univ : Set Pos) := by ext x; simp
  rwa [hEq, integrableOn_univ] at hunion

lemma bp_integrable_Kpart_integrand {T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hbase : PathLossProfile T f) (hframe : IsVlasovFrame 2 T f Φ) {t : ℝ}
    (ht : t ∈ profileTimeInterval T) {g : Phase → ℝ} {A : ℝ}
    (hg0 : ContDiff ℝ 1 g) (hgval : ∀ z : Phase, |g z| ≤ A) (z : Phase) :
    Integrable (fun y : Phase => g (Φ 0 t y) *
      ⟪bp_Vf f t y, rieszKernel 2 (position y - position (Φ t 0 z))⟫_ℝ)
      (volume : Measure Phase) := by
  obtain ⟨C1, hC10, hC1⟩ := bp_decay_fderiv_24 hbase
  have hC1t : ∀ w : Phase, ‖fderiv ℝ (f t) w‖ ≤ C1 * japaneseBracket w ^ (-(24 : ℝ)) :=
    fun w => hC1 t ht w
  have hA0 : 0 ≤ A := by
    have h := hgval 0
    have := abs_nonneg (g 0)
    linarith
  set x_z : Pos := position (Φ t 0 z) with hx_z
  have hQx := bp_integrable_Qx x_z
  have hQv : Integrable (fun v : Pos => (1 + ‖v‖ ^ 2) ^ (-6 : ℝ)) (volume : Measure Pos) :=
    integrable_one_add_norm_sq_rpow_neg (p := 6) (by norm_num)
  have hQ : Integrable (fun p : Pos × Pos =>
      (1 + ‖p.1‖ ^ 2) ^ (-6 : ℝ) * ‖p.1 - x_z‖ ^ (-2 : ℝ) * (1 + ‖p.2‖ ^ 2) ^ (-6 : ℝ))
      (volume.prod volume) := by
    have h := hQx.mul_prod hQv
    refine h.congr (Filter.Eventually.of_forall fun p => ?_)
    simp only [mul_assoc]
  have hQ' : Integrable (fun y : Phase =>
      (1 + ‖y.1‖ ^ 2) ^ (-6 : ℝ) * ‖y.1 - x_z‖ ^ (-2 : ℝ) * (1 + ‖y.2‖ ^ 2) ^ (-6 : ℝ))
      (volume : Measure Phase) := by
    rw [Measure.volume_eq_prod Pos Pos]
    exact hQ
  have haux : Continuous (fun y : Phase => g (Φ 0 t y)) := by
    have hΦ : Continuous fun y : Phase => Φ 0 t y := (bp_flow_back_contDiff hframe ht).continuous
    exact hg0.continuous.comp hΦ
  have hKmeas : AEStronglyMeasurable (fun y : Phase =>
      rieszKernel 2 (position y - position (Φ t 0 z))) (volume : Measure Phase) :=
    ((measurable_rieszKernel 2).comp
      ((measurable_fst.sub measurable_const))).aestronglyMeasurable
  have hVfcont : Continuous fun y : Phase => bp_Vf f t y :=
    (bp_Vf_contDiff (hbase.contDiff_two t ht)).continuous
  have hinner_meas : AEStronglyMeasurable (fun y : Phase =>
      ⟪bp_Vf f t y, rieszKernel 2 (position y - position (Φ t 0 z))⟫_ℝ)
      (volume : Measure Phase) := by
    exact hVfcont.aestronglyMeasurable.inner hKmeas
  have hmeas : AEStronglyMeasurable (fun y : Phase => g (Φ 0 t y) *
      ⟪bp_Vf f t y, rieszKernel 2 (position y - position (Φ t 0 z))⟫_ℝ)
      (volume : Measure Phase) :=
    haux.aestronglyMeasurable.mul hinner_meas
  refine (hQ'.const_mul (A * C1)).mono' hmeas (Filter.Eventually.of_forall fun y => ?_)
  rw [Real.norm_eq_abs, abs_mul]
  have hgabs : |g (Φ 0 t y)| ≤ A := hgval _
  have hVf : ‖bp_Vf f t y‖ ≤ C1 * japaneseBracket y ^ (-(24 : ℝ)) :=
    (bp_norm_bp_Vf_le f t y).trans (hC1t y)
  have hK : ‖rieszKernel 2 (position y - position (Φ t 0 z))‖ ≤
      ‖position y - x_z‖ ^ (-2 : ℝ) := by
    rw [hx_z]
    exact bp_norm_rieszKernel_le _
  have hinner : |⟪bp_Vf f t y, rieszKernel 2 (position y - position (Φ t 0 z))⟫_ℝ| ≤
      ‖bp_Vf f t y‖ * ‖rieszKernel 2 (position y - position (Φ t 0 z))‖ :=
    abs_real_inner_le_norm _ _
  have hjb : japaneseBracket y ^ (-(24 : ℝ)) ≤
      (1 + ‖y.1‖ ^ 2) ^ (-6 : ℝ) * (1 + ‖y.2‖ ^ 2) ^ (-6 : ℝ) :=
    bp_jb_neg24_le_prod y.1 y.2
  have hnonneg_qx : 0 ≤ (1 + ‖y.1‖ ^ 2) ^ (-6 : ℝ) := Real.rpow_nonneg (by positivity) _
  have hnonneg_qv : 0 ≤ (1 + ‖y.2‖ ^ 2) ^ (-6 : ℝ) := Real.rpow_nonneg (by positivity) _
  have hnonneg_k : 0 ≤ ‖position y - x_z‖ ^ (-2 : ℝ) := Real.rpow_nonneg (norm_nonneg _) _
  calc |g (Φ 0 t y)| * |⟪bp_Vf f t y,
        rieszKernel 2 (position y - position (Φ t 0 z))⟫_ℝ|
      ≤ A * (‖bp_Vf f t y‖ * ‖rieszKernel 2 (position y - position (Φ t 0 z))‖) :=
        mul_le_mul hgabs hinner (abs_nonneg _) hA0
    _ ≤ A * ((C1 * japaneseBracket y ^ (-(24 : ℝ))) * ‖position y - x_z‖ ^ (-2 : ℝ)) := by
        refine mul_le_mul_of_nonneg_left ?_ hA0
        exact mul_le_mul hVf hK (norm_nonneg _)
          (mul_nonneg hC10 (Real.rpow_nonneg (japaneseBracket_pos y).le _))
    _ ≤ A * ((C1 * ((1 + ‖y.1‖ ^ 2) ^ (-6 : ℝ) * (1 + ‖y.2‖ ^ 2) ^ (-6 : ℝ))) *
          ‖position y - x_z‖ ^ (-2 : ℝ)) := by
        refine mul_le_mul_of_nonneg_left ?_ hA0
        refine mul_le_mul_of_nonneg_right ?_ hnonneg_k
        exact mul_le_mul_of_nonneg_left hjb hC10
    _ = A * C1 * ((1 + ‖y.1‖ ^ 2) ^ (-6 : ℝ) * ‖y.1 - x_z‖ ^ (-2 : ℝ) *
          (1 + ‖y.2‖ ^ 2) ^ (-6 : ℝ)) := by
        rw [show position y = y.1 from rfl]
        ring

lemma bp_Kpart_eq_neg_conv {T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hbase : PathLossProfile T f) (hframe : IsVlasovFrame 2 T f Φ) {t : ℝ}
    (ht : t ∈ profileTimeInterval T) {g : Phase → ℝ} {A : ℝ}
    (hg0 : ContDiff ℝ 1 g) (hgval : ∀ z : Phase, |g z| ≤ A) (z : Phase) :
    bp_Kpart f Φ t g z = - bp_rieszConv (bp_Hv f Φ t g) (position (Φ t 0 z)) := by
  set x_z : Pos := position (Φ t 0 z) with hx_z
  have hInt : Integrable (fun p : Pos × Pos =>
      ⟪g (Φ 0 t (p.1, p.2)) • bp_Vf f t (p.1, p.2), rieszKernel 2 (p.1 - x_z)⟫_ℝ)
      (volume.prod volume) := by
    have h := bp_integrable_Kpart_integrand hbase hframe ht hg0 hgval z
    rw [Measure.volume_eq_prod Pos Pos] at h
    refine h.congr (Filter.Eventually.of_forall fun p => ?_)
    simp only [hx_z]
    rw [show position p = p.1 from rfl, inner_smul_left]
    simp
  have hstep : ∀ x : Pos, ∫ v : Pos,
      ⟪g (Φ 0 t (x, v)) • bp_Vf f t (x, v), rieszKernel 2 (x - x_z)⟫_ℝ
        = ⟪bp_Hv f Φ t g x, rieszKernel 2 (x - x_z)⟫_ℝ := by
    intro x
    have hint_v := bp_integrable_slice hbase hframe ht hg0 hgval x
    have hcomm := (bp_innerCLM (rieszKernel 2 (x - x_z))).integral_comp_comm hint_v
    have h1 : (fun v : Pos =>
        ⟪g (Φ 0 t (x, v)) • bp_Vf f t (x, v), rieszKernel 2 (x - x_z)⟫_ℝ)
        = fun v : Pos => bp_innerCLM (rieszKernel 2 (x - x_z))
            (g (Φ 0 t (x, v)) • bp_Vf f t (x, v)) := by
      funext v
      rw [bp_innerCLM_apply, real_inner_comm]
    rw [h1, hcomm, bp_innerCLM_apply, real_inner_comm]
    rfl
  calc bp_Kpart f Φ t g z
      = ∫ y : Phase, g (Φ 0 t y) *
          ⟪bp_Vf f t y, rieszKernel 2 (position y - position (Φ t 0 z))⟫_ℝ
          ∂(volume : Measure Phase) := rfl
    _ = ∫ y : Phase, ⟪g (Φ 0 t y) • bp_Vf f t y, rieszKernel 2 (y.1 - x_z)⟫_ℝ
          ∂(volume : Measure Phase) := by
        congr 1
        funext y
        rw [hx_z, show position (Φ t 0 z) = x_z from rfl]
        rw [show position y = y.1 from rfl, inner_smul_left]
        simp
    _ = ∫ p : Pos × Pos,
          ⟪g (Φ 0 t (p.1, p.2)) • bp_Vf f t (p.1, p.2), rieszKernel 2 (p.1 - x_z)⟫_ℝ
          ∂(volume.prod volume) := by
        rw [Measure.volume_eq_prod Pos Pos]
    _ = ∫ x : Pos, ∫ v : Pos,
          ⟪g (Φ 0 t (x, v)) • bp_Vf f t (x, v), rieszKernel 2 (x - x_z)⟫_ℝ
          ∂(volume : Measure Pos) ∂(volume : Measure Pos) := by
        rw [integral_prod _ hInt]
    _ = ∫ x : Pos, ⟪bp_Hv f Φ t g x, rieszKernel 2 (x - x_z)⟫_ℝ
          ∂(volume : Measure Pos) := by
        congr 1
        funext x
        exact hstep x
    _ = - ∫ x : Pos, ⟪bp_Hv f Φ t g x, rieszKernel 2 (x_z - x)⟫_ℝ
          ∂(volume : Measure Pos) := by
        rw [← integral_neg]
        congr 1
        funext x
        rw [show x - x_z = -(x_z - x) by abel, rieszKernel_neg, inner_neg_right]
    _ = - bp_rieszConv (bp_Hv f Φ t g) x_z := rfl

/-- The transposed pulled-back kernel action in the explicit physical form. -/
theorem bp_kernelAct_eq_conv {T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hbase : PathLossProfile T f) (hframe : IsVlasovFrame 2 T f Φ) {t : ℝ}
    (ht : t ∈ profileTimeInterval T) {g : Phase → ℝ} {A : ℝ}
    (hg0 : ContDiff ℝ 1 g) (hgval : ∀ z : Phase, |g z| ≤ A) (z : Phase) :
    ∫ z' : Phase, transposedKernel (pulledBackKernel 2 f Φ t) z z' * g z'
        ∂(vlasovMeasure f 0)
      = - bp_rieszConv (bp_Hv f Φ t g) (position (Φ t 0 z)) - bp_Epart f Φ t g := by
  have hKint := bp_integrable_Kpart_integrand hbase hframe ht hg0 hgval z
  have hEint := bp_integrable_Epart_integrand hbase hframe ht hg0 hgval
  rw [bp_kernelAct_eq_phys hbase hframe ht g z]
  have hpoint : ∀ y : Phase,
      f t y * (linearisedKernel 2 f t y (Φ t 0 z) * g (Φ 0 t y))
        = g (Φ 0 t y) *
            ⟪bp_Vf f t y, rieszKernel 2 (position y - position (Φ t 0 z))⟫_ℝ
          - g (Φ 0 t y) * ⟪bp_Vf f t y, rieszField 2 f t (position y)⟫_ℝ := by
    intro y
    rw [← mul_assoc, bp_linearisedKernel_eq hbase ht y (Φ t 0 z)]
    unfold linearisedForceKernel
    rw [inner_sub_right]
    ring
  have hEq : (∫ y : Phase, f t y * (linearisedKernel 2 f t y (Φ t 0 z) * g (Φ 0 t y))
        ∂(volume : Measure Phase))
      = ∫ y : Phase, (g (Φ 0 t y) *
            ⟪bp_Vf f t y, rieszKernel 2 (position y - position (Φ t 0 z))⟫_ℝ
          - g (Φ 0 t y) * ⟪bp_Vf f t y, rieszField 2 f t (position y)⟫_ℝ)
          ∂(volume : Measure Phase) := by
        congr 1
        funext y
        exact hpoint y
  rw [hEq]
  rw [integral_sub hKint hEint]
  rw [show (∫ y : Phase, g (Φ 0 t y) *
        ⟪bp_Vf f t y, rieszKernel 2 (position y - position (Φ t 0 z))⟫_ℝ
        ∂(volume : Measure Phase)) = bp_Kpart f Φ t g z from rfl]
  rw [bp_Kpart_eq_neg_conv hbase hframe ht hg0 hgval z]
  rfl

end

end RieszChaos.ProofsB
