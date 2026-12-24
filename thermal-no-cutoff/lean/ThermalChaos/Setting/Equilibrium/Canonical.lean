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

end ThermalChaos.EquilibriumProofs
