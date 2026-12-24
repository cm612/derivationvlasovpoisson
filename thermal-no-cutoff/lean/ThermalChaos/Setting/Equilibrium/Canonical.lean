module

public import ThermalChaos.Setting.Equilibrium.PotentialBounds
public import ThermalChaos.Setting.Equilibrium.Norm
public import ThermalChaos.Setting.Equilibrium.Gaussian

/-! Part E, block EC: regularity and stationarity of the canonical density
`ρ̃ = canonicalRho`, plan EC1, EC2, EC7 (`harness/blueprint/lean/EquilibriumProofs.lean`). -/

@[expose] public section
namespace ThermalChaos.EquilibriumProofs

open MeasureTheory Set Filter Topology

/-- EC1. Reduction to the canonical representative. -/
theorem ec_canonical_rep (g : Geometry) (s : Sign) (β C : ℝ) (ρ : Position g → ℝ) (heq : Equilibrium g s β C ρ) :
    mu g ρ = mu g (fun x => canonicalRho g s β ρ x.val) ∧
      potential g ρ = potential g (fun x => canonicalRho g s β ρ x.val) := by
  have hae : (fun x => ENNReal.ofReal (ρ x)) =ᵐ[positionMeasure g]
      (fun x => ENNReal.ofReal (canonicalRho g s β ρ x.val)) :=
    heq.gibbs.mono fun x hx => congrArg ENNReal.ofReal hx
  have h1 : mu g ρ = mu g (fun x => canonicalRho g s β ρ x.val) := by
    unfold mu
    exact withDensity_congr_ae hae
  refine ⟨h1, funext fun x => ?_⟩
  unfold potential
  rw [h1]

/-- The weight `W` is `C¹`. -/
theorem ec_W_contDiff (g : Geometry) : ContDiff ℝ 1 (W g) := by
  cases g with
  | torus => unfold W; exact contDiff_const
  | trap ω =>
    show ContDiff ℝ 1 (fun x : Pos => ω ^ 2 * ‖x‖ ^ 2 / 2)
    have h2 : ContDiff ℝ 1 (fun x : Pos => ‖x‖ ^ 2) := contDiff_norm_sq ℝ
    exact (contDiff_const.mul h2).div_const 2

theorem ec_smul_apply' (c : ℝ) (L : Pos →L[ℝ] ℝ) (v : Pos) : (c • L) v = c * L v := rfl

theorem ec_neg_apply' (L : Pos →L[ℝ] ℝ) (v : Pos) : (-L) v = -L v := rfl

theorem ec_sub_apply' (L M : Pos →L[ℝ] ℝ) (v : Pos) : (L - M) v = L v - M v := rfl

theorem ec_add_apply' (L M : Pos →L[ℝ] ℝ) (v : Pos) : (L + M) v = L v + M v := rfl

/-- For a real function on `Pos`, its Fréchet derivative is the inner product with its gradient. -/
theorem ec_fderiv_eq_inner (f : Pos → ℝ) (x v : Pos) :
    fderiv ℝ f x v = inner ℝ (gradient f x) v := by
  rw [gradient, InnerProductSpace.toDual_symm_apply]

/-- Derivative of the Maxwell density: `D m(v) [w] = −β m(v) ⟪v, w⟫`. -/
theorem ec_maxwell_hasFDerivAt (β : ℝ) (v : Pos) :
    HasFDerivAt (maxwell β) ((-β * maxwell β v) • innerSL ℝ v) v := by
  have h := (((hasStrictFDerivAt_norm_sq v).hasFDerivAt.const_mul (-β / 2)).exp).const_mul
    ((β / (2 * Real.pi)) ^ (3 / 2 : ℝ))
  have hfun : maxwell β = fun y : Pos => (β / (2 * Real.pi)) ^ (3 / 2 : ℝ) *
      Real.exp (-β / 2 * ‖y‖ ^ 2) := by
    funext y
    unfold maxwell
    rw [show -β * ‖y‖ ^ 2 / 2 = -β / 2 * ‖y‖ ^ 2 by ring]
  rw [hfun]
  convert h using 1
  ext w
  simp [innerSL_apply_apply]
  ring

/-- EC2. `canonicalRho` is `C¹`, positive, with gradient `β ρ̃ E`. -/
theorem ec_canonical_c1 (g : Geometry) (s : Sign) (β C : ℝ) (hβ : 0 < β) (hC : 0 < C) (ρ : Position g → ℝ)
    (hU : ContDiff ℝ 1 (potential g ρ)) (hN : 0 < thermalNorm g s β ρ) :
    ContDiff ℝ 1 (canonicalRho g s β ρ) ∧ (∀ x, 0 < canonicalRho g s β ρ x) ∧
      ∀ x, gradient (canonicalRho g s β ρ) x = (β * canonicalRho g s β ρ x) • E g s ρ x := by
  have hW := ec_W_contDiff g
  have hdens : ∀ x : Pos, HasFDerivAt (canonicalRho g s β ρ)
      (InnerProductSpace.toDual ℝ Pos ((β * canonicalRho g s β ρ x) • E g s ρ x)) x := by
    intro x
    have hWx := (hW.differentiable (by norm_num) x).hasFDerivAt
    have hUx := (hU.differentiable (by norm_num) x).hasFDerivAt
    have h1 := (((hWx.sub (hUx.const_mul s.val)).const_mul (-β)).exp).const_mul
      (thermalNorm g s β ρ)⁻¹
    have hfun : canonicalRho g s β ρ = fun y => (thermalNorm g s β ρ)⁻¹ *
        Real.exp (-β * (W g y - s.val * potential g ρ y)) := by
      funext y
      simp only [canonicalRho, thermalShape, div_eq_inv_mul]
    have hρx : canonicalRho g s β ρ x = (thermalNorm g s β ρ)⁻¹ *
        Real.exp (-β * (W g x - s.val * potential g ρ x)) := by
      simp only [canonicalRho, thermalShape, div_eq_inv_mul]
    convert h1 using 1
    ext v
    rw [InnerProductSpace.toDual_apply_apply, hρx]
    simp only [E, ec_smul_apply', ec_sub_apply', ec_neg_apply', ec_add_apply', ec_fderiv_eq_inner,
      real_inner_smul_left, inner_add_left, inner_neg_left, real_inner_smul_right, inner_sub_left,
      smul_eq_mul, Pi.sub_apply]
    ring_nf
  have hcont_rho : Continuous (canonicalRho g s β ρ) :=
    continuous_iff_continuousAt.2 fun x => (hdens x).continuousAt
  have hgW : Continuous (gradient (W g)) :=
    (InnerProductSpace.toDual ℝ Pos).symm.continuous.comp (hW.continuous_fderiv one_ne_zero)
  have hgU : Continuous (gradient (potential g ρ)) :=
    (InnerProductSpace.toDual ℝ Pos).symm.continuous.comp (hU.continuous_fderiv one_ne_zero)
  have hE : Continuous (E g s ρ) := by
    show Continuous fun x => -gradient (W g) x + s.val • gradient (potential g ρ) x
    exact hgW.neg.add (hgU.const_smul s.val)
  have hfd : fderiv ℝ (canonicalRho g s β ρ) = fun x =>
      InnerProductSpace.toDual ℝ Pos ((β * canonicalRho g s β ρ x) • E g s ρ x) :=
    funext fun x => (hdens x).fderiv
  refine ⟨contDiff_one_iff_fderiv.2 ⟨fun x => (hdens x).differentiableAt, ?_⟩, fun x => ?_, fun x => ?_⟩
  · rw [hfd]
    exact (InnerProductSpace.toDual ℝ Pos).continuous.comp ((continuous_const.mul hcont_rho).smul hE)
  · unfold canonicalRho thermalShape
    exact div_pos (Real.exp_pos _) hN
  · rw [gradient, (hdens x).fderiv, LinearIsometryEquiv.symm_apply_apply]

/-- EC7. Stationarity and normalisations. -/
theorem ec_stationary (g : Geometry) (hg : ValidGeometry g) (s : Sign) (β C : ℝ) (hβ : 0 < β) (hC : 0 < C)
    (ρ : Position g → ℝ) (heq : Equilibrium g s β C ρ) (hreg : ContDiff ℝ 1 (canonicalRho g s β ρ)) :
    Integrable (maxwell β) volume ∧ (∫ v, maxwell β v) = 1 ∧ IsProbabilityMeasure (phaseLaw g β ρ) ∧
      (∀ z : LiftPhase, fderiv ℝ (fun w : LiftPhase => canonicalRho g s β ρ w.1 * maxwell β w.2) z (z.2, E g s ρ z.1) = 0) := by
  obtain ⟨hmI, hmN⟩ := ea_maxwell β hβ
  obtain ⟨B, -, hB⟩ := eb_potential_c1 g hg C hC
  have hN : 0 < thermalNorm g s β ρ := (thermalNorm_facts_proof g hg s β C hβ hC ρ heq.density).2
  have hcan := ec_canonical_c1 g s β C hβ hC ρ (hB ρ heq.density).1 hN
  have hmax_meas : Measurable (maxwell β) := by
    unfold maxwell
    fun_prop
  have hnn_m : ∀ v, 0 ≤ maxwell β v := fun v => by unfold maxwell; positivity
  refine ⟨hmI, hmN, ?_, ?_⟩
  · have hρm : Measurable ρ := heq.density.1
    have hρnn : 0 ≤ᵐ[positionMeasure g] ρ := heq.density.2.1.mono fun x hx => hx.1
    have hinner : ∀ x : Position g, 0 ≤ ρ x → ∫⁻ y, ENNReal.ofReal (ρ x * maxwell β y) ∂volume =
        ENNReal.ofReal (ρ x) := by
      intro x hx
      simp_rw [ENNReal.ofReal_mul hx]
      rw [lintegral_const_mul _ hmax_meas.ennreal_ofReal,
        ← ofReal_integral_eq_lintegral_ofReal hmI (Filter.Eventually.of_forall hnn_m), hmN,
        ENNReal.ofReal_one, mul_one]
    have hmass : ∫⁻ z, ENNReal.ofReal (thermalDensity g β ρ z) ∂(phaseMeasure g) = 1 := by
      unfold phaseMeasure thermalDensity
      have hmeasF : Measurable (fun z : Position g × Pos => ENNReal.ofReal (ρ z.1 * maxwell β z.2)) :=
        ENNReal.measurable_ofReal.comp ((hρm.comp measurable_fst).mul (hmax_meas.comp measurable_snd))
      rw [lintegral_prod (fun z : Position g × Pos => ENNReal.ofReal (ρ z.1 * maxwell β z.2)) hmeasF.aemeasurable]
      rw [lintegral_congr_ae (hρnn.mono fun x hx => hinner x hx)]
      rw [← ofReal_integral_eq_lintegral_ofReal heq.density.2.2.1 hρnn, heq.density.2.2.2,
        ENNReal.ofReal_one]
    constructor
    unfold phaseLaw
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, hmass]
  · intro z
    have hρd : HasFDerivAt (canonicalRho g s β ρ) (fderiv ℝ (canonicalRho g s β ρ) z.1) z.1 :=
      (hcan.1.differentiable (by norm_num) z.1).hasFDerivAt
    have hdρ : ∀ v, fderiv ℝ (canonicalRho g s β ρ) z.1 v =
        β * canonicalRho g s β ρ z.1 * inner ℝ (E g s ρ z.1) v := by
      intro v
      rw [ec_fderiv_eq_inner, hcan.2.2 z.1, real_inner_smul_left]
    have hprod := (hρd.comp z hasFDerivAt_fst).mul ((ec_maxwell_hasFDerivAt β z.2).comp z hasFDerivAt_snd)
    change fderiv ℝ (canonicalRho g s β ρ ∘ Prod.fst * maxwell β ∘ Prod.snd) z (z.2, E g s ρ z.1) = 0
    rw [hprod.fderiv]
    simp [hdρ, innerSL_apply_apply]
    rw [real_inner_comm z.2 (E g s ρ z.1)]
    ring

/-- The weight is nonnegative. -/
theorem ec_W_nonneg (g : Geometry) (x : Pos) : 0 ≤ W g x := by
  cases g with
  | torus => simp [W]
  | trap ω => unfold W; positivity

/-- Integrability of `exp(−β W)` on the position space. -/
theorem ec_expW_integrable (g : Geometry) (hg : ValidGeometry g) (β : ℝ) (hβ : 0 < β) :
    Integrable (fun x : Position g => Real.exp (-β * W g x.val)) (positionMeasure g) := by
  refine (integrable_position_iff g (fun x => Real.exp (-β * W g x))).2 ?_
  cases g with
  | torus =>
    have hfun : (fun x : Pos => Real.exp (-β * W .torus x)) = fun _ => (1 : ℝ) := by
      funext x
      simp [W]
    rw [hfun, positionDomain]
    exact integrableOn_const cell_volume_lt_top.ne
  | trap ω =>
    have hω : 0 < ω := hg
    have hc : 0 < β * ω ^ 2 / 2 := by positivity
    have hG := (ea_gaussian (β * ω ^ 2 / 2) hc).1
    have hfun : (fun x : Pos => Real.exp (-β * W (.trap ω) x)) =
        fun x : Pos => Real.exp (-(β * ω ^ 2 / 2) * ‖x‖ ^ 2) := by
      funext x
      unfold W
      congr 1
      ring
    rw [hfun]
    exact (integrableOn_univ).2 hG

/-- Elementary Gaussian estimate `r e^{−c r²} ≤ 1/(2√c)`. -/
theorem ec_gauss_mul_le (c : ℝ) (hc : 0 < c) (r : ℝ) (hr : 0 ≤ r) :
    r * Real.exp (-(c * r ^ 2)) ≤ 1 / (2 * √c) := by
  have h1 : Real.exp (-(c * r ^ 2)) ≤ 1 / (1 + c * r ^ 2) := by
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ (by positivity) (by linarith [Real.add_one_le_exp (c * r ^ 2)])
  have hs : 0 < √c := Real.sqrt_pos.2 hc
  have hsq : √c ^ 2 = c := Real.sq_sqrt hc.le
  have hcr : c * r ^ 2 = (√c * r) ^ 2 := by rw [mul_pow, hsq]
  have h2 : r / (1 + c * r ^ 2) ≤ 1 / (2 * √c) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [sq_nonneg (√c * r - 1)]
  calc r * Real.exp (-(c * r ^ 2)) ≤ r * (1 / (1 + c * r ^ 2)) := mul_le_mul_of_nonneg_left h1 hr
    _ = r / (1 + c * r ^ 2) := by ring
    _ ≤ 1 / (2 * √c) := h2

/-- EC3 (corrected). Uniform bounds of the canonical density, and of `‖x‖ ρ̃` in the trap case. -/
theorem ec_canonical_bounds (g : Geometry) (hg : ValidGeometry g) (s : Sign) (β C : ℝ) (hβ : 0 < β) (hC : 0 < C) :
    ∃ K₀ K₁ : ℝ, 0 < K₀ ∧ 0 < K₁ ∧ ∀ ρ : Position g → ℝ, probabilityDensity g C ρ → ∀ x : Pos,
      canonicalRho g s β ρ x ≤ K₀ ∧ (∀ ω : ℝ, g = .trap ω → ‖x‖ * canonicalRho g s β ρ x ≤ K₁) := by
  obtain ⟨U₀, hU₀, hsh⟩ := ea_shape_bounds g hg s β C hβ hC
  have hI := ec_expW_integrable g hg β hβ
  have hZ : 0 < ∫ x : Position g, Real.exp (-β * W g x.val) ∂positionMeasure g :=
    integral_pos_of_pos_fun g (fun x : Position g => Real.exp (-β * W g x.val))
      (fun x => Real.exp_pos _) hI
  set Z := ∫ x : Position g, Real.exp (-β * W g x.val) ∂positionMeasure g with hZdef
  set K₀ := Real.exp (β * U₀) / (Real.exp (-(β * U₀)) * Z) with hK₀
  have hK₀pos : 0 < K₀ := by positivity
  have hKe : K₀ * (Real.exp (-(β * U₀)) * Z) = Real.exp (β * U₀) := by
    rw [hK₀]
    field_simp
  have hdom : ∀ ρ : Position g → ℝ, probabilityDensity g C ρ → ∀ x : Pos,
      canonicalRho g s β ρ x ≤ K₀ * Real.exp (-β * W g x) := by
    intro ρ hρ x
    obtain ⟨hint, hpos⟩ := thermalNorm_facts_proof g hg s β C hβ hC ρ hρ
    have hlow : Real.exp (-(β * U₀)) * Z ≤ thermalNorm g s β ρ := by
      unfold thermalNorm
      calc Real.exp (-(β * U₀)) * Z
          = ∫ y : Position g, Real.exp (-(β * U₀)) * Real.exp (-β * W g y.val) ∂positionMeasure g := by
            rw [integral_const_mul]
        _ ≤ ∫ y : Position g, thermalShape g s β ρ y.val ∂positionMeasure g := by
            apply integral_mono ((ec_expW_integrable g hg β hβ).const_mul _) hint
            intro y
            have h := (hsh ρ hρ y.val).1
            rw [show -β * U₀ - β * W g y.val = -(β * U₀) + -β * W g y.val by ring, Real.exp_add] at h
            exact h
    have hup : thermalShape g s β ρ x ≤ Real.exp (β * U₀) * Real.exp (-β * W g x) := by
      have h := (hsh ρ hρ x).2
      rw [show β * U₀ - β * W g x = β * U₀ + -β * W g x by ring, Real.exp_add] at h
      exact h
    unfold canonicalRho
    rw [div_le_iff₀ hpos]
    have h2 : K₀ * Real.exp (-β * W g x) * (Real.exp (-(β * U₀)) * Z) =
        Real.exp (β * U₀) * Real.exp (-β * W g x) := by
      rw [← hKe]; ring
    calc thermalShape g s β ρ x ≤ Real.exp (β * U₀) * Real.exp (-β * W g x) := hup
      _ = K₀ * Real.exp (-β * W g x) * (Real.exp (-(β * U₀)) * Z) := h2.symm
      _ ≤ K₀ * Real.exp (-β * W g x) * thermalNorm g s β ρ :=
          mul_le_mul_of_nonneg_left hlow (by positivity)
  have hK1 : ∃ K₁ : ℝ, 0 < K₁ ∧ ∀ ω : ℝ, g = .trap ω → ∀ ρ : Position g → ℝ,
      probabilityDensity g C ρ → ∀ x : Pos, ‖x‖ * canonicalRho g s β ρ x ≤ K₁ := by
    cases g with
    | torus => exact ⟨1, one_pos, fun ω h => nomatch h⟩
    | trap ω' =>
      have hω' : 0 < ω' := hg
      have hc : 0 < β * ω' ^ 2 / 2 := by positivity
      refine ⟨K₀ / (2 * √(β * ω' ^ 2 / 2)), by positivity, fun ω h ρ hρ x => ?_⟩
      have hω : ω = ω' := (Geometry.trap.inj h).symm
      subst hω
      have hdx := hdom ρ hρ x
      have hWx : -β * W (.trap ω) x = -(β * ω ^ 2 / 2 * ‖x‖ ^ 2) := by unfold W; ring
      rw [hWx] at hdx
      have hg1 := ec_gauss_mul_le (β * ω ^ 2 / 2) hc ‖x‖ (norm_nonneg _)
      calc ‖x‖ * canonicalRho (.trap ω) s β ρ x
          ≤ ‖x‖ * (K₀ * Real.exp (-(β * ω ^ 2 / 2 * ‖x‖ ^ 2))) :=
            mul_le_mul_of_nonneg_left hdx (norm_nonneg _)
        _ = K₀ * (‖x‖ * Real.exp (-(β * ω ^ 2 / 2 * ‖x‖ ^ 2))) := by ring
        _ ≤ K₀ * (1 / (2 * √(β * ω ^ 2 / 2))) := mul_le_mul_of_nonneg_left hg1 hK₀pos.le
        _ = K₀ / (2 * √(β * ω ^ 2 / 2)) := by ring
  obtain ⟨K₁, hK₁, hK₁b⟩ := hK1
  refine ⟨K₀, K₁, hK₀pos, hK₁, fun ρ hρ x => ⟨?_, fun ω hω => hK₁b ω hω ρ hρ x⟩⟩
  refine (hdom ρ hρ x).trans ?_
  have hexp : Real.exp (-β * W g x) ≤ 1 :=
    Real.exp_le_one_iff.2 (by rw [neg_mul]; exact neg_nonpos.2 (mul_nonneg hβ.le (ec_W_nonneg g x)))
  exact mul_le_of_le_one_right hK₀pos.le hexp

end ThermalChaos.EquilibriumProofs
