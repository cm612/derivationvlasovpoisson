module

public import ThermalChaos.Setting.Equilibrium.RegularKernel
public import ThermalChaos.Setting.Equilibrium.PotentialBounds
public import ThermalChaos.Setting.Equilibrium.Gaussian
public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension

/-! Part E, block EC5 (`ec_potential_c2`), file 2 of 3.
Step d: the formula `fderiv U x e = ∫ fderiv Gs (x - y) e dμ(y) + ∫ M_e(z) ρ̃(x - z) dz` for the
potential `U = potential g ρ` (`rk_fderiv_U`), with the unfolding of the periodisation
(`rk_torus_unfold`, `rk_trap_unfold`).  Analytic part (differentiation under the integral) below. -/

@[expose] public section
namespace ThermalChaos.EquilibriumProofs

open MeasureTheory Set Filter Topology ThermalChaos.GreenProofs

/-- The geometry-dependent periodised kernel derivative: `per M_e` (torus), `M_e` (trap). -/
noncomputable def rk_P (g : Geometry) (χ : ℝ → ℝ) (e : Pos) (z : Pos) : ℝ :=
  match g with
  | .torus => per (rk_M χ e) z
  | .trap _ => rk_M χ e z

/-- The geometry-dependent periodised kernel `per N` (torus), `N` (trap). -/
noncomputable def rk_Ng (g : Geometry) (χ : ℝ → ℝ) (z : Pos) : ℝ :=
  match g with
  | .torus => per (rk_N χ) z
  | .trap _ => rk_N χ z

/-- Expectation against `mu` is a Lebesgue integral against the density. -/
theorem rk_mu_integral (g : Geometry) (C : ℝ) (ρ : Position g → ℝ)
    (hρ : probabilityDensity g C ρ) (F : Position g → ℝ) :
    ∫ y, F y ∂mu g ρ = ∫ y, ρ y * F y ∂positionMeasure g := by
  unfold mu
  rw [integral_withDensity_eq_integral_toReal_smul (f := fun x => ENNReal.ofReal (ρ x))
    hρ.1.ennreal_ofReal (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) F]
  refine integral_congr_ae ?_
  filter_upwards [hρ.2.1] with y hy
  simp [ENNReal.toReal_ofReal hy.1, smul_eq_mul]

theorem rk_position_integral (g : Geometry) (H : Pos → ℝ) :
    ∫ y : Position g, H y.val ∂positionMeasure g = ∫ x in positionDomain g, H x := by
  unfold positionMeasure
  exact integral_subtype_comap (eb_posdom_meas g) H

theorem rk_wrap_cell (y : Position .torus) : wrap .torus y.val = y := by
  apply Subtype.ext
  have hy : ∀ i, 0 ≤ y.val i ∧ y.val i < 1 := y.2
  ext i
  have h0 : ⌊y.val i⌋ = 0 := Int.floor_eq_zero_iff.2 (hy i)
  simp [wrap, wrapVec, h0, hy i]

theorem rk_extend_cell (ρ : Position .torus → ℝ) (y : Position .torus) :
    extend .torus ρ y.val = ρ y := by
  unfold extend
  rw [rk_wrap_cell]

theorem rk_wrapVec_add_lattice (p k : Pos) (hk : k ∈ lattice) : wrapVec (p + k) = wrapVec p := by
  have hk' := (ls_mem_lattice_iff).1 hk
  ext i
  obtain ⟨n, hn⟩ := hk' i
  simp only [wrapVec, PiLp.add_apply, PiLp.toLp_apply]
  rw [hn, Int.floor_add_intCast]
  push_cast
  ring

theorem rk_wrapVec_sub_lattice (p k : Pos) (hk : k ∈ lattice) : wrapVec (p - k) = wrapVec p := by
  have hk' := (ls_mem_lattice_iff).1 hk
  ext i
  obtain ⟨n, hn⟩ := hk' i
  simp only [wrapVec, PiLp.sub_apply, PiLp.toLp_apply]
  rw [hn, Int.floor_sub_intCast]
  push_cast
  ring

theorem rk_extend_add_lattice (ρ : Position .torus → ℝ) (p k : Pos) (hk : k ∈ lattice) :
    extend .torus ρ (p + k) = extend .torus ρ p := by
  simp only [extend, wrap]
  congr 1
  exact Subtype.ext (rk_wrapVec_add_lattice p k hk)

theorem rk_extend_sub_lattice (ρ : Position .torus → ℝ) (p k : Pos) (hk : k ∈ lattice) :
    extend .torus ρ (p - k) = extend .torus ρ p := by
  simp only [extend, wrap]
  congr 1
  exact Subtype.ext (rk_wrapVec_sub_lattice p k hk)

theorem rk_per_periodic (f : Pos → ℝ) : Periodic (per f) := by
  intro x k hk
  rw [gbu_per_eq_periodize, gbu_per_eq_periodize]
  exact Torus.periodize_periodic f x k hk

theorem rk_innerSL (e v : Pos) : innerSL ℝ e v = inner ℝ e v := rfl

/-- `⟪e, ∇f(z)⟫ = fderiv f z e`. -/
theorem rk_inner_gradient (f : Pos → ℝ) (z e : Pos) :
    inner ℝ e (gradient f z) = fderiv ℝ f z e := by
  rw [gradient, real_inner_comm, InnerProductSpace.toDual_symm_apply]

/-- Differentiation of the potential: `∂_e U(x) = ∫ ∂_e green(x - y) dμ(y)`. -/
theorem rk_fderiv_potential (g : Geometry) (hg : ValidGeometry g) (C : ℝ) (hC : 0 < C)
    (ρ : Position g → ℝ) (hρ : probabilityDensity g C ρ) (x e : Pos) :
    fderiv ℝ (potential g ρ) x e = ∫ y, fderiv ℝ (green g) (x - y.val) e ∂mu g ρ := by
  rw [(eb_hasFDerivAt g hg C hC ρ hρ x).fderiv, InnerProductSpace.toDual_apply_apply]
  have h := ContinuousLinearMap.integral_comp_comm (innerSL ℝ e) (eb_int_grad g hg C hC ρ hρ x)
  have h2 : inner ℝ (∫ y, gradient (green g) (x - y.val) ∂mu g ρ) e
      = innerSL ℝ e (∫ y, gradient (green g) (x - y.val) ∂mu g ρ) := by
    rw [rk_innerSL, real_inner_comm]
  rw [h2, ← h]
  congr 1
  funext y
  rw [rk_innerSL, rk_inner_gradient]

/-- Integrability of `y ↦ ∂_e green(x - y)` for `mu`. -/
theorem rk_green_integrable (g : Geometry) (hg : ValidGeometry g) (C : ℝ) (hC : 0 < C)
    (ρ : Position g → ℝ) (hρ : probabilityDensity g C ρ) (x e : Pos) :
    Integrable (fun y : Position g => fderiv ℝ (green g) (x - y.val) e) (mu g ρ) := by
  have h := (innerSL ℝ e).integrable_comp (eb_int_grad g hg C hC ρ hρ x)
  refine h.congr (Eventually.of_forall fun y => ?_)
  simp only [Function.comp_apply, rk_innerSL]
  rw [rk_inner_gradient]

/-- Trap: `∫ ρ(y) F(x - y) dy = ∫ F(z) ρ(x - z) dz`. -/
theorem rk_trap_unfold (ω : ℝ) (F : Pos → ℝ) (ρ : Position (Geometry.trap ω) → ℝ) (x : Pos) :
    ∫ y, ρ y * F (x - y.val) ∂positionMeasure (Geometry.trap ω) =
      ∫ z, F z * extend (Geometry.trap ω) ρ (x - z) := by
  set H : Pos → ℝ := fun p => extend (Geometry.trap ω) ρ p * F (x - p) with hH
  have h1 : ∫ y, ρ y * F (x - y.val) ∂positionMeasure (Geometry.trap ω)
      = ∫ y, H y.val ∂positionMeasure (Geometry.trap ω) := rfl
  rw [h1, rk_position_integral]
  have h2 : positionDomain (Geometry.trap ω) = univ := rfl
  rw [h2, Measure.restrict_univ]
  rw [← integral_sub_left_eq_self H volume x]
  congr 1
  funext z
  simp only [hH, sub_sub_cancel, extend, wrap]
  ring

/-- Torus: unfolding of the periodisation against `ρ̃`. -/
theorem rk_torus_unfold {χ : ℝ → ℝ} (hχR : RkCut χ) (ρ : Position .torus → ℝ) (R : ℝ)
    (hR : ∀ x, |extend .torus ρ x| ≤ R) (hC1 : ContDiff ℝ 1 (extend .torus ρ)) (e x : Pos) :
    ∫ y, ρ y * per (rk_M χ e) (x - y.val) ∂positionMeasure .torus =
      ∫ z, rk_M χ e z * extend .torus ρ (x - z) := by
  have hfi : Integrable (rk_M χ e) := by
    obtain ⟨K₁, -, hK⟩ := rk_M_integrable hχR
    exact Integrable.mono' (hK e).1 (rk_M_measurable χ e).aestronglyMeasurable
      (Eventually.of_forall fun z => le_rfl)
  have hQint : IntegrableOn (per (rk_M χ e)) cell := by
    have hQ : per (rk_M χ e) = Torus.periodize (rk_M χ e) := funext (gbu_per_eq_periodize _)
    rw [hQ]
    exact Torus.periodize_integrableOn _ (fun y hy => rk_M_zero hχR (by linarith)) hfi
  have hcont : Continuous fun p : Pos => extend .torus ρ (x - p) :=
    hC1.continuous.comp (continuous_const.sub continuous_id)
  have hHint : IntegrableOn (fun p : Pos => extend .torus ρ (x - p) * per (rk_M χ e) p) cell :=
    Integrable.bdd_mul (c := R) hQint hcont.aestronglyMeasurable
      (Eventually.of_forall fun p => hR _)
  have hHper : Periodic (fun p : Pos => extend .torus ρ (x - p) * per (rk_M χ e) p) := by
    intro p k hk
    simp only
    rw [sub_add_eq_sub_sub, rk_extend_sub_lattice ρ _ k hk, rk_per_periodic _ p k hk]
  have hφper : Periodic (fun p : Pos => extend .torus ρ (x - p)) := by
    intro p k hk
    simp only
    rw [sub_add_eq_sub_sub, rk_extend_sub_lattice ρ _ k hk]
  have hφc : Continuous (fun p : Pos => extend .torus ρ (x - p)) := hcont
  calc ∫ y, ρ y * per (rk_M χ e) (x - y.val) ∂positionMeasure .torus
      = ∫ y, (fun p : Pos => extend .torus ρ (x - p) * per (rk_M χ e) p) (x - y.val)
          ∂positionMeasure .torus := by
        congr 1
        funext y
        simp only [sub_sub_cancel, rk_extend_cell]
    _ = ∫ p in cell, extend .torus ρ (x - p) * per (rk_M χ e) p :=
        gc_cell_translate hHper hHint x
    _ = ∫ p in cell, per (rk_M χ e) p * extend .torus ρ (x - p) := by
        congr 1
        funext p
        ring
    _ = ∫ z, rk_M χ e z * extend .torus ρ (x - z) :=
        gb_per_unfold (fun y hy => rk_M_zero hχR (by linarith)) hfi hφper hφc

/-- Pointwise splitting of `fderiv green` off the singular set. -/
theorem rk_green_fderiv {χ : ℝ → ℝ} (hχR : RkCut χ) (g : Geometry) {Gs : Pos → ℝ}
    (hGs : ContDiff ℝ 1 Gs) (hsplit : ∀ z, z ∉ singularSet g → green g z = Gs z + rk_Ng g χ z)
    {z : Pos} (hz : z ∉ singularSet g) (e : Pos) :
    fderiv ℝ (green g) z e = fderiv ℝ Gs z e + rk_P g χ e z := by
  cases g with
  | torus => exact rk_torus_fderiv hχR hGs (fun w hw => hsplit w hw) hz e
  | trap ω =>
    have hz0 : z ≠ 0 := by simpa [singularSet] using hz
    exact rk_trap_fderiv hχR hGs (fun w hw => hsplit w (by simpa [singularSet] using hw)) hz0 e

/-- The periodised kernel integrated against `mu` equals `∫ M_e(z) ρ̃(x - z) dz`. -/
theorem rk_P_integral {χ : ℝ → ℝ} (hχR : RkCut χ) (g : Geometry) (C : ℝ)
    (ρ : Position g → ℝ) (hρ : probabilityDensity g C ρ) (R : ℝ)
    (hR : ∀ x, |extend g ρ x| ≤ R) (hC1 : ContDiff ℝ 1 (extend g ρ)) (e x : Pos) :
    ∫ y, rk_P g χ e (x - y.val) ∂mu g ρ = ∫ z, rk_M χ e z * extend g ρ (x - z) := by
  rw [rk_mu_integral g C ρ hρ]
  cases g with
  | torus => exact rk_torus_unfold hχR ρ R hR hC1 e x
  | trap ω => exact rk_trap_unfold ω (rk_M χ e) ρ x

/-! ### Analytic part: differentiation under the integral sign -/

/-- Evaluation of a bounded linear functional at `e`. -/
noncomputable def rk_Le (e : Pos) : (Pos →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ e

theorem rk_Le_comp_norm (e : Pos) (T : Pos →L[ℝ] (Pos →L[ℝ] ℝ)) :
    ‖(rk_Le e).comp T‖ ≤ ‖e‖ * ‖T‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg e) (norm_nonneg T)) fun f => ?_
  have h1 := (T f).le_opNorm e
  have h2 := T.le_opNorm f
  calc ‖((rk_Le e).comp T) f‖ = ‖(T f) e‖ := rfl
    _ ≤ ‖T f‖ * ‖e‖ := h1
    _ ≤ (‖T‖ * ‖f‖) * ‖e‖ := mul_le_mul_of_nonneg_right h2 (norm_nonneg _)
    _ = ‖e‖ * ‖T‖ * ‖f‖ := by ring

/-- Differentiation of `x ↦ ∫ ∂_e Gs(x - p a) dμ(a)` for a finite measure. -/
theorem rk_A_hasFDerivAt {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ]
    (p : α → Pos) (hp : Measurable p) {Gs : Pos → ℝ} (hGs2 : ContDiff ℝ 2 Gs)
    {K1 K2 : ℝ} (hK1 : ∀ w, ‖fderiv ℝ Gs w‖ ≤ K1) (hK2 : ∀ w, ‖fderiv ℝ (fderiv ℝ Gs) w‖ ≤ K2)
    (e x : Pos) :
    HasFDerivAt (fun x : Pos => ∫ a, fderiv ℝ Gs (x - p a) e ∂μ)
      (∫ a, (rk_Le e).comp (fderiv ℝ (fderiv ℝ Gs) (x - p a)) ∂μ) x := by
  have hD1 : ContDiff ℝ 1 (fderiv ℝ Gs) := hGs2.fderiv_right (m := 1) (by norm_num)
  have hD2 : Continuous (fderiv ℝ (fderiv ℝ Gs)) :=
    (hD1.fderiv_right (m := 0) (by norm_num)).continuous
  have hCD : Continuous (fderiv ℝ Gs) := hD1.continuous
  have hmA : ∀ x : Pos, Measurable (fun a => fderiv ℝ Gs (x - p a) e) := fun x =>
    ((ContinuousLinearMap.apply ℝ ℝ e).continuous.comp
      (hCD.comp (continuous_const.sub continuous_id))).measurable.comp hp
  have hmDD : ∀ x : Pos, Measurable (fun a => (rk_Le e).comp (fderiv ℝ (fderiv ℝ Gs) (x - p a))) :=
    fun x => (continuous_const.clm_comp (hD2.comp (continuous_const.sub continuous_id))).measurable.comp hp
  have hbdD : ∀ w, ‖(rk_Le e).comp (fderiv ℝ (fderiv ℝ Gs) w)‖ ≤ ‖e‖ * K2 := fun w =>
    le_trans (rk_Le_comp_norm e _) (mul_le_mul_of_nonneg_left (hK2 w) (norm_nonneg e))
  have hbdA : ∀ w, ‖fderiv ℝ Gs w e‖ ≤ K1 * ‖e‖ := fun w =>
    le_trans ((fderiv ℝ Gs w).le_opNorm e) (mul_le_mul_of_nonneg_right (hK1 w) (norm_nonneg e))
  have hIntA : ∀ x : Pos, Integrable (fun a => fderiv ℝ Gs (x - p a) e) μ := fun x =>
    (integrable_const (K1 * ‖e‖)).mono' (hmA x).aestronglyMeasurable
      (Eventually.of_forall fun a => hbdA _)
  have hdiff : ∀ (a : α) (x : Pos), HasFDerivAt (fun x' : Pos => fderiv ℝ Gs (x' - p a) e)
      ((rk_Le e).comp (fderiv ℝ (fderiv ℝ Gs) (x - p a))) x := by
    intro a x
    have h1 : HasFDerivAt (fun w : Pos => fderiv ℝ Gs w) (fderiv ℝ (fderiv ℝ Gs) (x - p a))
        (x - p a) := (hD1.differentiable (by norm_num) (x - p a)).hasFDerivAt
    have h2 := h1.comp x ((hasFDerivAt_id x).sub_const (p a))
    have h3 := (rk_Le e).hasFDerivAt.comp x h2
    exact h3.congr_fderiv (by rw [ContinuousLinearMap.comp_id])
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (F := fun x a => fderiv ℝ Gs (x - p a) e)
    (F' := fun x a => (rk_Le e).comp (fderiv ℝ (fderiv ℝ Gs) (x - p a)))
    (bound := fun _ => ‖e‖ * K2) univ_mem
    (Eventually.of_forall fun x' => (hmA x').aestronglyMeasurable) (hIntA x)
    (hmDD x).aestronglyMeasurable (Eventually.of_forall fun a x' _ => hbdD _)
    (integrable_const _) (Eventually.of_forall fun a x' _ => hdiff a x')

/-- Continuity of the derivative in the `A`-part. -/
theorem rk_A_deriv_continuous {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ]
    (p : α → Pos) (hp : Measurable p) {Gs : Pos → ℝ} (hGs2 : ContDiff ℝ 2 Gs)
    {K2 : ℝ} (hK2 : ∀ w, ‖fderiv ℝ (fderiv ℝ Gs) w‖ ≤ K2) (e : Pos) :
    Continuous (fun x : Pos => ∫ a, (rk_Le e).comp (fderiv ℝ (fderiv ℝ Gs) (x - p a)) ∂μ) := by
  have hD2 : Continuous (fderiv ℝ (fderiv ℝ Gs)) :=
    ((hGs2.fderiv_right (m := 1) (by norm_num)).fderiv_right (m := 0) (by norm_num)).continuous
  have hbdD : ∀ w, ‖(rk_Le e).comp (fderiv ℝ (fderiv ℝ Gs) w)‖ ≤ ‖e‖ * K2 := fun w =>
    le_trans (rk_Le_comp_norm e _) (mul_le_mul_of_nonneg_left (hK2 w) (norm_nonneg e))
  refine continuous_of_dominated (bound := fun _ => ‖e‖ * K2) (fun x => ?_)
    (fun x => Eventually.of_forall fun a => hbdD _) (integrable_const _)
    (Eventually.of_forall fun a => ?_)
  · have hc : Continuous (fun w : Pos => (rk_Le e).comp (fderiv ℝ (fderiv ℝ Gs) (x - w))) :=
      continuous_const.clm_comp (hD2.comp (continuous_const.sub continuous_id))
    exact (hc.measurable.comp hp).aestronglyMeasurable
  · exact continuous_const.clm_comp (hD2.comp (continuous_id.sub continuous_const))

/-- Differentiation of `x ↦ ∫ m(z) f(x - z) dz` (Lebesgue measure). -/
theorem rk_B_hasFDerivAt {f : Pos → ℝ} (hf1 : ContDiff ℝ 1 f) {R L : ℝ} (hR : ∀ w, |f w| ≤ R)
    (hL : ∀ w, ‖fderiv ℝ f w‖ ≤ L) {m : Pos → ℝ} (hm : Measurable m)
    (hmi : Integrable (fun z => ‖m z‖)) (x : Pos) :
    HasFDerivAt (fun x : Pos => ∫ z, m z * f (x - z)) (∫ z, m z • fderiv ℝ f (x - z)) x := by
  have hcontFD : Continuous (fderiv ℝ f) := hf1.continuous_fderiv (by norm_num)
  have hdf : Differentiable ℝ f := hf1.differentiable (by norm_num)
  have hmeasF : ∀ x : Pos, AEStronglyMeasurable (fun z => m z * f (x - z)) (volume : Measure Pos) :=
    fun x => (hm.mul ((hf1.continuous.comp (continuous_const.sub continuous_id)).measurable)).aestronglyMeasurable
  have hmeasG : ∀ x : Pos, AEStronglyMeasurable (fun z => m z • fderiv ℝ f (x - z)) (volume : Measure Pos) :=
    fun x => (hm.smul ((hcontFD.comp (continuous_const.sub continuous_id)).measurable)).aestronglyMeasurable
  have hbdF : ∀ x z : Pos, ‖m z * f (x - z)‖ ≤ ‖m z‖ * R := fun x z => by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (by simpa [Real.norm_eq_abs] using hR (x - z)) (norm_nonneg _)
  have hbdG : ∀ x z : Pos, ‖m z • fderiv ℝ f (x - z)‖ ≤ ‖m z‖ * L := fun x z => by
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (hL _) (norm_nonneg _)
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (F := fun x z => m z * f (x - z))
    (F' := fun x z => m z • fderiv ℝ f (x - z)) (bound := fun z => ‖m z‖ * L) univ_mem
    (Eventually.of_forall fun x' => hmeasF x')
    ((hmi.mul_const R).mono' (hmeasF x) (Eventually.of_forall fun z => hbdF x z))
    (hmeasG x) (Eventually.of_forall fun z x' _ => hbdG x' z) (hmi.mul_const L)
    (Eventually.of_forall fun z x' _ => ?_)
  have h := ((hdf (x' - z)).hasFDerivAt.comp x' ((hasFDerivAt_id x').sub_const z))
  exact (h.const_mul (m z)).congr_fderiv (by rw [ContinuousLinearMap.comp_id])

/-- Continuity of the derivative in the `B`-part. -/
theorem rk_B_deriv_continuous {f : Pos → ℝ} (hf1 : ContDiff ℝ 1 f) {L : ℝ}
    (hL : ∀ w, ‖fderiv ℝ f w‖ ≤ L) {m : Pos → ℝ} (hm : Measurable m)
    (hmi : Integrable (fun z => ‖m z‖)) :
    Continuous (fun x : Pos => ∫ z, m z • fderiv ℝ f (x - z)) := by
  have hcontFD : Continuous (fderiv ℝ f) := hf1.continuous_fderiv (by norm_num)
  have hbdG : ∀ x z : Pos, ‖m z • fderiv ℝ f (x - z)‖ ≤ ‖m z‖ * L := fun x z => by
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (hL _) (norm_nonneg _)
  refine continuous_of_dominated (bound := fun z => ‖m z‖ * L) (fun x => ?_)
    (fun x => Eventually.of_forall fun z => hbdG x z) (hmi.mul_const L)
    (Eventually.of_forall fun z => ?_)
  · exact (hm.smul ((hcontFD.comp (continuous_const.sub continuous_id)).measurable)).aestronglyMeasurable
  · exact (hcontFD.comp (continuous_id.sub continuous_const)).const_smul (m z)

/-- Formula `∂_e U(x) = A_e(x) + B_e(x)` for the potential (the identity of step d). -/
theorem rk_fderiv_U (g : Geometry) (hg : ValidGeometry g) (C : ℝ) (hC : 0 < C)
    (ρ : Position g → ℝ) (hρ : probabilityDensity g C ρ) {χ : ℝ → ℝ} {Gs : Pos → ℝ}
    (hχR : RkCut χ) (hGs2 : ContDiff ℝ 2 Gs) {K1 : ℝ} (hK1 : ∀ w, ‖fderiv ℝ Gs w‖ ≤ K1)
    (hsplit : ∀ z, z ∉ singularSet g → green g z = Gs z + rk_Ng g χ z)
    (R : ℝ) (hR : ∀ x, |extend g ρ x| ≤ R) (hC1 : ContDiff ℝ 1 (extend g ρ)) (x e : Pos) :
    fderiv ℝ (potential g ρ) x e = (∫ y, fderiv ℝ Gs (x - y.val) e ∂mu g ρ) +
      ∫ z, rk_M χ e z * extend g ρ (x - z) := by
  have hGs1 : ContDiff ℝ 1 Gs := hGs2.of_le (by norm_num)
  have hcontG : Continuous (fun w : Pos => fderiv ℝ Gs w e) :=
    (ContinuousLinearMap.apply ℝ ℝ e).continuous.comp (hGs1.continuous_fderiv (by norm_num))
  haveI := eb_mu_finite g C ρ hρ
  have hGint : Integrable (fun y : Position g => fderiv ℝ Gs (x - y.val) e) (mu g ρ) := by
    refine (integrable_const (K1 * ‖e‖)).mono' ?_ (Eventually.of_forall fun y => ?_)
    · exact (hcontG.comp (continuous_const.sub continuous_subtype_val)).measurable.aestronglyMeasurable
    · exact le_trans ((fderiv ℝ Gs _).le_opNorm e) (mul_le_mul_of_nonneg_right (hK1 _) (norm_nonneg e))
  have hae : ∀ᵐ y ∂(mu g ρ), x - y.val ∉ singularSet g := by
    filter_upwards [eb_ae_mu g ρ ((fun s => x - s) '' singularSet g)
      (((eb_sing_countable g).image _).measure_zero volume)] with y hy
    exact fun h => hy ⟨x - y.val, h, by abel⟩
  have hP : Integrable (fun y : Position g => rk_P g χ e (x - y.val)) (mu g ρ) := by
    have hG := rk_green_integrable g hg C hC ρ hρ x e
    refine (hG.sub hGint).congr ?_
    filter_upwards [hae] with y hy
    show fderiv ℝ (green g) (x - y.val) e - fderiv ℝ Gs (x - y.val) e = rk_P g χ e (x - y.val)
    rw [rk_green_fderiv hχR g hGs1 hsplit hy e]
    ring
  rw [rk_fderiv_potential g hg C hC ρ hρ x e, ← rk_P_integral hχR g C ρ hρ R hR hC1 e x,
    ← integral_add hGint hP]
  apply integral_congr_ae
  filter_upwards [hae] with y hy
  rw [rk_green_fderiv hχR g hGs1 hsplit hy e]

/-- Derivative of the `A`-part (CLM valued). -/
noncomputable def rk_DA (g : Geometry) (ρ : Position g → ℝ) (Gs : Pos → ℝ) (e x : Pos) : Pos →L[ℝ] ℝ :=
  ∫ a : Position g, (rk_Le e).comp (fderiv ℝ (fderiv ℝ Gs) (x - a.val)) ∂mu g ρ

/-- Derivative of the `B`-part (CLM valued). -/
noncomputable def rk_EB (g : Geometry) (ρ : Position g → ℝ) (χ : ℝ → ℝ) (e x : Pos) : Pos →L[ℝ] ℝ :=
  ∫ z, rk_M χ e z • fderiv ℝ (extend g ρ) (x - z)

theorem rk_DD_bound {Gs : Pos → ℝ} {K2 : ℝ} (hK2 : ∀ w, ‖fderiv ℝ (fderiv ℝ Gs) w‖ ≤ K2) (e w : Pos) :
    ‖(rk_Le e).comp (fderiv ℝ (fderiv ℝ Gs) w)‖ ≤ ‖e‖ * K2 :=
  le_trans (rk_Le_comp_norm e _) (mul_le_mul_of_nonneg_left (hK2 w) (norm_nonneg e))

/-- Core analytic statement: `U ∈ C²` and the bound on the Hessian. -/
theorem rk_potential_c2_core (g : Geometry) (hg : ValidGeometry g) (C : ℝ) (hC : 0 < C)
    (ρ : Position g → ℝ) (hρ : probabilityDensity g C ρ) {χ : ℝ → ℝ} {Gs : Pos → ℝ}
    (hχR : RkCut χ) (hGs2 : ContDiff ℝ 2 Gs) {K1 K2 : ℝ} (hK1 : ∀ w, ‖fderiv ℝ Gs w‖ ≤ K1)
    (hK2 : ∀ w, ‖fderiv ℝ (fderiv ℝ Gs) w‖ ≤ K2)
    (hsplit : ∀ z, z ∉ singularSet g → green g z = Gs z + rk_Ng g χ z)
    (R : ℝ) (hR : ∀ x, |extend g ρ x| ≤ R) (L : ℝ)
    (hL : ∀ x y, |extend g ρ x - extend g ρ y| ≤ L * ‖x - y‖)
    (hC1 : ContDiff ℝ 1 (extend g ρ)) {K₁ : ℝ} (hK₁0 : 0 ≤ K₁)
    (hKint : ∀ e : Pos, Integrable (fun z => ‖rk_M χ e z‖) ∧ ∫ z, ‖rk_M χ e z‖ ≤ K₁ * ‖e‖) :
    ContDiff ℝ 2 (potential g ρ) ∧
      ∀ x, ‖iteratedFDeriv ℝ 2 (potential g ρ) x‖ ≤ K2 + K₁ * L := by
  haveI := mu_probability_proof g C ρ hρ
  have hK2_0 : 0 ≤ K2 := le_trans (norm_nonneg (fderiv ℝ (fderiv ℝ Gs) 0)) (hK2 0)
  have hL0 : 0 ≤ L := by
    have h := hL 0 (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))
    have hn : ‖(0 : Pos) - EuclideanSpace.single (0 : Fin 3) (1 : ℝ)‖ = 1 := by simp
    rw [hn, mul_one] at h
    linarith [abs_nonneg (extend g ρ 0 - extend g ρ (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)))]
  have hLip : LipschitzWith (Real.toNNReal L) (extend g ρ) := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    simpa [dist_eq_norm, Real.norm_eq_abs, Real.coe_toNNReal _ hL0] using hL x y
  have hF1 : ∀ w, ‖fderiv ℝ (extend g ρ) w‖ ≤ L := fun w => by
    have := norm_fderiv_le_of_lipschitz ℝ (x₀ := w) hLip
    simpa [Real.coe_toNNReal _ hL0] using this
  have hGs1 : ContDiff ℝ 1 Gs := hGs2.of_le (by norm_num)
  have hdiffU : Differentiable ℝ (potential g ρ) := fun x =>
    (eb_hasFDerivAt g hg C hC ρ hρ x).differentiableAt
  -- the scalar derivative in direction e
  have hΦ : ∀ e x : Pos, HasFDerivAt
      (fun x' : Pos => (∫ y : Position g, fderiv ℝ Gs (x' - y.val) e ∂mu g ρ) +
        ∫ z, rk_M χ e z * extend g ρ (x' - z))
      (rk_DA g ρ Gs e x + rk_EB g ρ χ e x) x := by
    intro e x
    have hA := rk_A_hasFDerivAt (mu g ρ) (fun y : Position g => y.val) measurable_subtype_coe hGs2
      hK1 hK2 e x
    have hB := rk_B_hasFDerivAt hC1 (R := R) (L := L) (fun w => by simpa [Real.norm_eq_abs] using hR w)
      hF1 (m := rk_M χ e) (rk_M_measurable χ e) (hKint e).1 x
    exact hA.add hB
  have hfun : ∀ e : Pos, (fun x => fderiv ℝ (potential g ρ) x e) = fun x =>
      (∫ y : Position g, fderiv ℝ Gs (x - y.val) e ∂mu g ρ) +
        ∫ z, rk_M χ e z * extend g ρ (x - z) :=
    fun e => funext fun x => rk_fderiv_U g hg C hC ρ hρ hχR hGs2 hK1 hsplit R hR hC1 x e
  have hTe : ∀ e : Pos, ContDiff ℝ 1 (fun x => fderiv ℝ (potential g ρ) x e) := by
    intro e
    rw [hfun e, contDiff_one_iff_fderiv]
    refine ⟨fun x => (hΦ e x).differentiableAt, ?_⟩
    have hd : fderiv ℝ (fun x' : Pos => (∫ y : Position g, fderiv ℝ Gs (x' - y.val) e ∂mu g ρ) +
        ∫ z, rk_M χ e z * extend g ρ (x' - z)) = fun x => rk_DA g ρ Gs e x + rk_EB g ρ χ e x :=
      funext fun x => (hΦ e x).fderiv
    rw [hd]
    exact (rk_A_deriv_continuous (mu g ρ) (fun y : Position g => y.val) measurable_subtype_coe
      hGs2 hK2 e).add (rk_B_deriv_continuous hC1 hF1 (rk_M_measurable χ e) (hKint e).1)
  have hT1 : ContDiff ℝ 1 (fderiv ℝ (potential g ρ)) := contDiff_clm_apply_iff.2 hTe
  have hU2 : ContDiff ℝ 2 (potential g ρ) := by
    have h : ContDiff ℝ (1 + 1) (potential g ρ) :=
      contDiff_succ_iff_fderiv.2 ⟨hdiffU, fun h => absurd h (by norm_num), hT1⟩
    exact h
  refine ⟨hU2, fun x => ?_⟩
  have hcomp := norm_iteratedFDeriv_fderiv (𝕜 := ℝ) (n := 1) (f := potential g ρ) (x := x)
  rw [norm_iteratedFDeriv_one] at hcomp
  show ‖iteratedFDeriv ℝ (1 + 1) (potential g ρ) x‖ ≤ _
  rw [← hcomp]
  have hM : 0 ≤ K2 + K₁ * L := add_nonneg hK2_0 (mul_nonneg hK₁0 hL0)
  refine ContinuousLinearMap.opNorm_le_bound _ hM (fun f => ?_)
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hM (norm_nonneg f)) (fun e => ?_)
  -- the key identity: `fderiv (fderiv U) x f e = (DA e x + EB e x) f`
  have hk : fderiv ℝ (fun y => fderiv ℝ (potential g ρ) y e) x =
      (fderiv ℝ (fderiv ℝ (potential g ρ)) x).flip e := by
    have h1 := fderiv_clm_apply (c := fderiv ℝ (potential g ρ)) (u := fun _ : Pos => e) (x := x)
      (hT1.differentiable (by norm_num) x) (differentiableAt_const e)
    simpa using h1
  have hkey : (fderiv ℝ (fderiv ℝ (potential g ρ)) x f) e = (rk_DA g ρ Gs e x + rk_EB g ρ χ e x) f := by
    have hψ : HasFDerivAt (fun y => fderiv ℝ (potential g ρ) y e) (rk_DA g ρ Gs e x + rk_EB g ρ χ e x) x := by
      rw [hfun e]
      exact hΦ e x
    rw [← ContinuousLinearMap.flip_apply, ← hk, hψ.fderiv]
  -- bounds on the two parts
  have hDA : ‖rk_DA g ρ Gs e x‖ ≤ ‖e‖ * K2 := by
    have := norm_integral_le_of_norm_le_const (μ := mu g ρ) (C := ‖e‖ * K2)
      (Eventually.of_forall fun a : Position g => rk_DD_bound hK2 e (x - a.val))
    simpa [rk_DA] using this
  have hEB : ‖rk_EB g ρ χ e x‖ ≤ K₁ * ‖e‖ * L := by
    unfold rk_EB
    have hint : Integrable (fun z => ‖rk_M χ e z‖ * L) :=
      (hKint e).1.mul_const L
    have h := norm_integral_le_of_norm_le (f := fun z : Pos => rk_M χ e z • fderiv ℝ (extend g ρ) (x - z))
      hint (Eventually.of_forall fun z : Pos => by
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_left (hF1 (x - z)) (norm_nonneg _))
    rw [integral_mul_const] at h
    calc ‖rk_EB g ρ χ e x‖ ≤ (∫ z, ‖rk_M χ e z‖) * L := h
      _ ≤ (K₁ * ‖e‖) * L := mul_le_mul_of_nonneg_right (hKint e).2 hL0
      _ = K₁ * ‖e‖ * L := by ring
  have hsum : ‖rk_DA g ρ Gs e x + rk_EB g ρ χ e x‖ ≤ (K2 + K₁ * L) * ‖e‖ := by
    calc ‖rk_DA g ρ Gs e x + rk_EB g ρ χ e x‖ ≤ ‖rk_DA g ρ Gs e x‖ + ‖rk_EB g ρ χ e x‖ :=
          norm_add_le _ _
      _ ≤ ‖e‖ * K2 + K₁ * ‖e‖ * L := add_le_add hDA hEB
      _ = (K2 + K₁ * L) * ‖e‖ := by ring
  rw [Real.norm_eq_abs, hkey]
  calc |(rk_DA g ρ Gs e x + rk_EB g ρ χ e x) f|
      ≤ ‖rk_DA g ρ Gs e x + rk_EB g ρ χ e x‖ * ‖f‖ := by
        have := ((rk_DA g ρ Gs e x + rk_EB g ρ χ e x).le_opNorm f)
        rw [Real.norm_eq_abs] at this
        exact this
    _ ≤ ((K2 + K₁ * L) * ‖e‖) * ‖f‖ := mul_le_mul_of_nonneg_right hsum (norm_nonneg _)
    _ = (K2 + K₁ * L) * ‖f‖ * ‖e‖ := by ring

/-- EC5 [R]. `C²` regularity of the potential from a Lipschitz density (frozen statement, proof here). -/
theorem ec_potential_c2 (g : Geometry) (hg : ValidGeometry g) :
    ∃ K : ℝ, 0 < K ∧ ∀ (C R L : ℝ) (ρ : Position g → ℝ), probabilityDensity g C ρ →
      ContDiff ℝ 1 (extend g ρ) → (∀ x, |extend g ρ x| ≤ R) → (∀ x y, |extend g ρ x - extend g ρ y| ≤ L * ‖x - y‖) →
      ContDiff ℝ 2 (potential g ρ) ∧ ∀ x, ‖iteratedFDeriv ℝ 2 (potential g ρ) x‖ ≤ K * (R + L + 1) := by
  obtain ⟨χ, Gs, hχsm, hχ01, -, hχ0, hGsC, hGsb, hsplit⟩ := ec_local_split g hg
  have hχR : RkCut χ := ⟨hχsm, hχ01, hχ0⟩
  have hGs2 : ContDiff ℝ 2 Gs := hGsC.of_le (by simp)
  have hsplit' : ∀ z, z ∉ singularSet g → green g z = Gs z + rk_Ng g χ z := fun z hz => by
    cases g with
    | torus => exact hsplit z hz
    | trap ω => exact hsplit z hz
  obtain ⟨K1, hK1'⟩ := hGsb 1
  obtain ⟨K2, hK2'⟩ := hGsb 2
  have hK1 : ∀ w, ‖fderiv ℝ Gs w‖ ≤ K1 := fun w => by
    rw [← norm_iteratedFDeriv_one (𝕜 := ℝ)]
    exact hK1' w
  have hK2 : ∀ w, ‖fderiv ℝ (fderiv ℝ Gs) w‖ ≤ K2 := fun w => by
    have h := norm_iteratedFDeriv_fderiv (𝕜 := ℝ) (n := 1) (f := Gs) (x := w)
    rw [norm_iteratedFDeriv_one] at h
    rw [h]
    exact hK2' w
  obtain ⟨K₁, hK₁0, hKint⟩ : ∃ K₁ : ℝ, 0 ≤ K₁ ∧ ∀ e : Pos,
      Integrable (fun z => ‖rk_M χ e z‖) ∧ ∫ z, ‖rk_M χ e z‖ ≤ K₁ * ‖e‖ := by
    obtain ⟨K₁, h0, h⟩ := rk_M_integrable hχR
    exact ⟨K₁, h0, h⟩
  have hK2_0 : 0 ≤ K2 := le_trans (norm_nonneg (fderiv ℝ (fderiv ℝ Gs) 0)) (hK2 0)
  refine ⟨K2 + K₁ + 1, by positivity, fun C R L ρ hρ hC1 hR hL => ?_⟩
  have hC : 0 < C := by
    by_contra hneg
    push Not at hneg
    have h0 : ∀ᵐ y ∂positionMeasure g, ρ y = 0 :=
      hρ.2.1.mono fun y hy => le_antisymm (le_trans hy.2 hneg) hy.1
    have h1 := integral_eq_zero_of_ae h0
    rw [hρ.2.2.2] at h1
    norm_num at h1
  have hR0 : 0 ≤ R := le_trans (abs_nonneg _) (hR 0)
  have hL0 : 0 ≤ L := by
    have h := hL 0 (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))
    have hn : ‖(0 : Pos) - EuclideanSpace.single (0 : Fin 3) (1 : ℝ)‖ = 1 := by simp
    rw [hn, mul_one] at h
    linarith [abs_nonneg (extend g ρ 0 - extend g ρ (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)))]
  obtain ⟨hU2, hb⟩ := rk_potential_c2_core g hg C hC ρ hρ hχR hGs2 hK1 hK2
    hsplit' R hR L hL hC1 hK₁0 hKint
  refine ⟨hU2, fun x => (hb x).trans ?_⟩
  nlinarith [mul_nonneg hK2_0 (add_nonneg hR0 hL0), mul_nonneg hK₁0 (add_nonneg (add_nonneg hR0 hL0) zero_le_one),
    mul_nonneg hK₁0 hL0]

end ThermalChaos.EquilibriumProofs
