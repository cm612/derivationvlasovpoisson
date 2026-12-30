module

public import RieszChaos.ProofsB.E4Free.E4FreeQuadBound

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
set_option linter.unnecessarySimpa false
set_option linter.style.haveILetI false

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology Finset
open scoped ENNReal InnerProductSpace

namespace RieszChaos.ProofsB.E4Inc

open RieszChaos RieszChaos.Proofs RieszChaos.ProofsB
open RieszChaos.ProofsB.E3

variable {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}

/-- The Riesz-kernel tail integral `K_tail = ∫_{|u| ≤ 2} |K(u)| du`. -/
noncomputable def tailBallK : ℝ :=
  ∫ u in Metric.ball (0 : Pos) 2, ‖rieszKernel 2 u‖

lemma tailBallK_nonneg : 0 ≤ tailBallK :=
  setIntegral_nonneg Metric.isOpen_ball.measurableSet (fun _ _ => norm_nonneg _)

/-- The logarithmic factor `1 + log N`. -/
noncomputable def quadLog (N : ℕ) : ℝ := 1 + Real.log (N : ℝ)

/-- The truncated time modulus `m = min (√(t' - t)) ((t' - t) / √d)`. -/
noncomputable def quadM (σ : ℝ) (N : ℕ) (t t' : ℝ) : ℝ :=
  min (Real.sqrt (t' - t)) ((t' - t) / Real.sqrt (softCutoffScale σ N))

lemma quadM_nonneg {σ : ℝ} {N : ℕ} {t t' : ℝ} (hΔ : 0 ≤ t' - t) :
    0 ≤ quadM σ N t t' :=
  le_min (Real.sqrt_nonneg _) (div_nonneg hΔ (Real.sqrt_nonneg _))

/-- The uniform-in-`N` data collected once from the exact-Coulomb input. -/
structure FreeQuadUniformData (D : ExactCoulombSetup σ T0 χ f) (T : ℝ) : Type where
  Cg : ℝ
  Cr : ℝ
  Ms : ℝ
  Ct : ℝ
  Cu : ℝ
  CEreg : ℝ
  Cρ : ℝ
  CT : ℝ
  C0row : ℝ
  CP : ℝ
  Bψ : ℝ
  hCg0 : 0 ≤ Cg
  hCr0 : 0 ≤ Cr
  hMs0 : 0 ≤ Ms
  hCt0 : 0 ≤ Ct
  hCu0 : 0 ≤ Cu
  hCEreg0 : 0 ≤ CEreg
  hCρ0 : 0 ≤ Cρ
  hCT0 : 0 ≤ CT
  hC0row0 : 0 ≤ C0row
  hCP0 : 0 ≤ CP
  hBψ0 : 0 ≤ Bψ
  hgradN : ∀ᶠ N : ℕ in atTop, ∀ s ∈ Set.Icc (0 : ℝ) T,
      ∀ t ∈ Set.Icc s T, ∀ t' ∈ Set.Icc t T,
        gradL2 (vlasovMeasure f 0) (qKernelD D N s t t') ≤
          Cg * (1 / softCutoffScale σ N) * quadM σ N t t'
  hrowN : ∀ᶠ N : ℕ in atTop, ∀ s ∈ Set.Icc (0 : ℝ) T,
      ∀ t ∈ Set.Icc s T, ∀ t' ∈ Set.Icc t T,
        rowSupL2 (vlasovMeasure f 0) (qKernelD D N s t t') ≤
          Cr * min (Real.sqrt ((t' - t) * (1 + Real.log (1 / softCutoffScale σ N))))
            ((t' - t) / Real.sqrt (softCutoffScale σ N))
  hMs : ∀ s ∈ softTimeInterval T0, ∀ w : Phase,
      ‖fderiv ℝ (fun x : Phase => D.Φ 0 s x) w‖ ≤ Ms
  htime : ∀ N : ℕ, 2 ≤ N → ∀ s t Tau : ℝ,
      s ∈ softTimeInterval T0 → t ∈ softTimeInterval T0 → Tau ∈ softTimeInterval T0 →
      s ≤ t → t ≤ Tau → ∀ z z' : Phase,
        ‖beG (physIncrementKernel D N s t Tau) z z'‖ ≤
          Ct * (Tau - t) / (softCutoffScale σ N) ^ 3
  hunif : ∀ N : ℕ, 1 ≤ N → ∀ s ∈ softTimeInterval T0,
      ∀ t ∈ softTimeInterval T0, ∀ t' ∈ softTimeInterval T0, ∀ z z' : Phase,
        ‖beG (physIncrementKernel D N s t t') z z'‖ ≤
          Cu / (softCutoffScale σ N) ^ 3
  hCEreg : ∀ R : ℝ, ∀ t ∈ softTimeInterval T0, ∀ x : Pos,
      ‖regularisedRieszField 2 χ R f t x‖ ≤ CEreg
  hρb : ∀ t ∈ softTimeInterval T0, ∀ x : Pos, |spatialDensity f t x| ≤ Cρ
  hCT : ∀ R : ℝ, 0 < R → R ≤ 1 → ∀ s ∈ softTimeInterval T0,
      kernelHSSq (vlasovMeasure f s) (regularisedLinearisedKernel 2 χ R f s) ≤
        CT * R ^ (-1 : ℝ)
  hrowR : ∀ R : ℝ, 0 < R → R ≤ 1 → ∀ s ∈ softTimeInterval T0, ∀ x : Phase,
      ∫ z : Phase, ‖regularisedForceKernel 2 χ R f s x z‖ ^ 2 ∂(vlasovMeasure f s) ≤
        C0row * R ^ (-1 : ℝ)
  hCP : ∀ N : ℕ, 1 ≤ N → ∀ s ∈ softTimeInterval T0, ∀ t ∈ softTimeInterval T0,
      ∀ z z' : Phase, |D.ops.Pkernel N s t z z'| ≤ CP / softCutoffScale σ N
  hBψ : ∀ t ∈ softTimeInterval T0, ∀ z : Phase, ‖velocityScore f t z‖ ≤ Bψ

namespace FreeQuadUniformData

variable {D : ExactCoulombSetup σ T0 χ f} {T : ℝ} (U : FreeQuadUniformData D T)

/-- `R_g = M_s^2 C_g^2`. -/
noncomputable def RgC : ℝ := U.Ms ^ 2 * U.Cg ^ 2

noncomputable def K1c : ℝ := 1 + 16 * U.Cr ^ 2 * U.CT

noncomputable def K2c : ℝ := 1 + 80 * U.C0row * (U.Cu + U.Ct) ^ 2

noncomputable def K3c : ℝ := 1 + 352 * (U.Cρ * tailBallK) ^ 2 * U.RgC

noncomputable def K4c : ℝ := 1 + 352 * U.CEreg ^ 2 * U.RgC

noncomputable def Cfinal : ℝ := 1 + U.K1c + U.K2c + U.K3c + U.K4c

/-- The repeated-pair majorant `M_g = (C_u + C_t) m / d^3`. -/
noncomputable def Mg (σ : ℝ) (N : ℕ) (t t' : ℝ) : ℝ :=
  (U.Cu + U.Ct) * quadM σ N t t' / (softCutoffScale σ N) ^ 3

/-- The squared-`g` bound `R_g = R_gC d^{-2} m^2`. -/
noncomputable def Rg (σ : ℝ) (N : ℕ) (t t' : ℝ) : ℝ :=
  U.RgC * (softCutoffScale σ N) ^ (-2 : ℝ) * (quadM σ N t t') ^ 2

lemma RgC_nonneg : 0 ≤ U.RgC := by
  dsimp [RgC]
  exact mul_nonneg (sq_nonneg _) (sq_nonneg _)

lemma K1c_pos : 0 < U.K1c := by
  dsimp [K1c]
  have h : 0 ≤ 16 * U.Cr ^ 2 * U.CT :=
    mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) U.hCT0
  linarith

lemma K2c_pos : 0 < U.K2c := by
  dsimp [K2c]
  have h : 0 ≤ 80 * U.C0row * (U.Cu + U.Ct) ^ 2 :=
    mul_nonneg (mul_nonneg (by norm_num) U.hC0row0) (sq_nonneg _)
  linarith

lemma K3c_pos : 0 < U.K3c := by
  dsimp [K3c]
  have h : 0 ≤ 352 * (U.Cρ * tailBallK) ^ 2 * U.RgC :=
    mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) U.RgC_nonneg
  linarith

lemma K4c_pos : 0 < U.K4c := by
  dsimp [K4c]
  have h : 0 ≤ 352 * U.CEreg ^ 2 * U.RgC :=
    mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) U.RgC_nonneg
  linarith

lemma K1c_nonneg : 0 ≤ U.K1c := U.K1c_pos.le
lemma K2c_nonneg : 0 ≤ U.K2c := U.K2c_pos.le
lemma K3c_nonneg : 0 ≤ U.K3c := U.K3c_pos.le
lemma K4c_nonneg : 0 ≤ U.K4c := U.K4c_pos.le

lemma Cfinal_nonneg : 0 ≤ U.Cfinal := by
  dsimp [Cfinal]
  linarith [U.K1c_nonneg, U.K2c_nonneg, U.K3c_nonneg, U.K4c_nonneg]

lemma Mg_nonneg {σ : ℝ} {N : ℕ} {t t' : ℝ} (hΔ : 0 ≤ t' - t) :
    0 ≤ U.Mg σ N t t' := by
  dsimp [Mg]
  exact div_nonneg (mul_nonneg (add_nonneg U.hCu0 U.hCt0) (quadM_nonneg hΔ))
    (pow_nonneg (softCutoffScale_nonneg σ N) 3)

lemma Rg_nonneg {σ : ℝ} {N : ℕ} {t t' : ℝ} :
    0 ≤ U.Rg σ N t t' := by
  dsimp [Rg]
  exact mul_nonneg (mul_nonneg U.RgC_nonneg
    (Real.rpow_nonneg (softCutoffScale_nonneg σ N) _)) (sq_nonneg _)

end FreeQuadUniformData

/-- First summand of the free-transport/quadratic remainder: the scaled
truncated composition block `(2/N) B_N(S_a)`. -/
noncomputable def freeQuadF1 (D : ExactCoulombSetup σ T0 χ f) (N : ℕ) (s t t' : ℝ)
    (Z : Config N) : ℝ :=
  (2 / (N : ℝ)) * pairKernelAverage
    (physIncCompKernel D N s t t' (exactTruncationScale N)) Z

/-- Second summand: `-N` times the repeated-pair sum against the field
difference `E - E^a`. -/
noncomputable def freeQuadF2 (D : ExactCoulombSetup σ T0 χ f) (N : ℕ) (s t t' : ℝ)
    (Z : Config N) : ℝ :=
  -((N : ℝ) * forceRepeatedPairSum (beG (physIncrementKernel D N s t t'))
      (fun x _ : Phase => rieszField 2 f s (position x) -
        regularisedRieszField 2 χ (exactTruncationScale N) f s (position x)) N Z)

/-- Third summand: the repeated-pair sum against the one-variable field kernel
`forceFieldKernel`. -/
noncomputable def freeQuadF3 (D : ExactCoulombSetup σ T0 χ f) (N : ℕ) (s t t' : ℝ)
    (Z : Config N) : ℝ :=
  - forceRepeatedPairSum (beG (physIncrementKernel D N s t t'))
      (forceFieldKernel χ f (exactTruncationScale N) s) N Z

/-- Fourth summand: the centred repeated-pair residual of the truncated
force kernel. -/
noncomputable def freeQuadF4 (D : ExactCoulombSetup σ T0 χ f) (N : ℕ) (s t t' : ℝ)
    (Z : Config N) : ℝ :=
  physIncRepeatedPairResidual D N s t t' Z

/-- The per-instance data at fixed `(N, s, t, t')`, derived once from the
uniform data and the soft-gradient estimates. -/
structure FreeQuadInstance
    {D : ExactCoulombSetup σ T0 χ f} {T : ℝ}
    (U : FreeQuadUniformData D T) (N : ℕ) (s t t' : ℝ) : Prop where
  hN2 : 2 ≤ N
  hs : s ∈ Set.Icc (0 : ℝ) T
  ht : t ∈ Set.Icc s T
  ht' : t' ∈ Set.Icc t T
  hgrad : gradL2 (vlasovMeasure f 0) (qKernelD D N s t t') ≤
      U.Cg * (1 / softCutoffScale σ N) * quadM σ N t t'
  hQg_bd : ∀ z z' : Phase,
      ‖beG (physIncrementKernel D N s t t') z z'‖ ≤ U.Mg σ N t t'
  hgm : Measurable (Function.uncurry (beG (physIncrementKernel D N s t t')))
  hQm : Measurable (Function.uncurry (physIncrementKernel D N s t t'))
  hQb : ∀ z z' : Phase,
      |physIncrementKernel D N s t t' z z'| ≤ 2 * (U.CP / softCutoffScale σ N)
  hIntG2 : Integrable (fun p : Phase × Phase =>
      ‖beG (physIncrementKernel D N s t t') p.1 p.2‖ ^ 2)
      ((vlasovMeasure f s).prod (vlasovMeasure f s))
  hg_le : ∫ p : Phase × Phase,
      ‖beG (physIncrementKernel D N s t t') p.1 p.2‖ ^ 2
        ∂((vlasovMeasure f s).prod (vlasovMeasure f s)) ≤ U.Rg σ N t t'
  hQ2 : kernelHSSq (vlasovMeasure f s) (physIncrementKernel D N s t t') ≤
      (U.Cr * quadLog N * quadM σ N t t') ^ 2
  hcent : ∀ x : Phase, ∫ y : Phase,
      beG (physIncrementKernel D N s t t') x y ∂(vlasovMeasure f s) = 0

end RieszChaos.ProofsB.E4Inc
