module
public import RepulsiveChaos.Stress.Setting

@[expose] public section
namespace RepulsiveChaos
open MeasureTheory Set
open scoped ENNReal

def fixedStressParams (p : StressParams) (D Delta sigma B : ℝ) : Prop :=
  p.D=D ∧ p.delta=Delta ∧ p.sigma=sigma ∧ p.extBound=B

noncomputable def budgetE {n : ℕ} (a : StressPaths n) (s : ℝ) : ℝ :=
  ∫ t in Icc 0 s, ∑ i, ‖a.f t i‖

noncomputable def scaledAccel {n : ℕ} (p : StressParams) (a : StressPaths n)
    (H τ : ℝ) (i : Fin n) : Pos := (H^2)⁻¹ • dimAccel p a (τ/H) i

noncomputable def chordK {n d : ℕ} (a : StressPaths n) (P : CoordinateProj d)
    (H τ : ℝ) (b : Frame) (φ : Space (d+1) → ℝ) (i j : Fin n) (u : ℝ) : ℝ :=
  quad φ (chord u (frameZ a P H τ b i) (frameZ a P H τ b j))
    (chord u (frameH a P H τ b i) (frameH a P H τ b j))

noncomputable def chordBudgetU {n d : ℕ} (p : StressParams) (a : StressPaths n)
    (P : CoordinateProj d) (H s : ℝ) (c : FrameTests d) : ℝ :=
  ell p H * (∫ τ in Icc 0 (H*s), ∑ b ∈ c.frames, ∑ i, ∑ j ∈ Finset.Ioi i,
    stressMu (scaledR a H τ i j) * stressPsi (scaledW a H τ i j) *
    (∫ u in Icc 0 1,
      velocityWeight (chord u (scaledV a H τ i) (scaledV a H τ j)-frameVec b) *
        chordK a P H τ b (c.test b) i j u))

noncomputable def correctionC (p : StressParams) (H r : ℝ) : ℝ :=
  ell p H * if r ≤ 1 then
    (1+1/(2-p.sigma))*stressTheta r-r^(2-p.sigma)/(2-p.sigma)
    else r⁻¹

noncomputable def locA {d : ℕ} (P : CoordinateProj d) (b : Frame)
    (v : Pos) : Space (d+1) :=
  velocityWeight (v-frameVec b) • spaceTimeVector 1 (projection P (v-frameVec b))

noncomputable def locSecond {d : ℕ} (P : CoordinateProj d) (b : Frame)
    (v n : Pos) : Space (d+1) :=
  fderiv ℝ (fun w : Pos => fderiv ℝ (locA P b) w n) v n

noncomputable def correctionIntegrand {n d : ℕ} (a : StressPaths n) (P : CoordinateProj d)
    (H τ : ℝ) (c : FrameTests d) (b : Frame) (i j : Fin n) : ℝ :=
  stressPsi (scaledW a H τ i j) *
    (∫ u in Icc 0 1,
      inner ℝ (locSecond P b (chord u (scaledV a H τ i) (scaledV a H τ j))
        (scaledN a H τ i j))
        (gradient (c.test b) (chord u (frameZ a P H τ b i) (frameZ a P H τ b j))))

noncomputable def transitionIntegral {n d : ℕ} (p : StressParams) (a : StressPaths n)
    (P : CoordinateProj d) (H s : ℝ) (c : FrameTests d) : ℝ :=
  (1+1/(2-p.sigma))*ell p H * (∫ τ in Icc 0 (H*s),
    ∑ b ∈ c.frames, ∑ i, ∑ j ∈ Finset.Ioi i,
      deriv stressTheta (scaledR a H τ i j) *
        inner ℝ (scaledW a H τ i j) (scaledN a H τ i j) *
        correctionIntegrand a P H τ c b i j)

/-- D4: scaled acceleration and kinetic chord budget (III:eq:acc,U).
    D1 supplies finite family action and integrability. -/
theorem stress_chord_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ {n d : ℕ} (p : StressParams) (a : StressPaths n),
      StressData p a → ∀ (P : CoordinateProj d) H s, speedScale p H → s ∈ Icc 0 p.T →
      ∀ c : FrameTests d, c.Valid →
      (∫ τ in Icc 0 (H*s), ∑ i, ∑ j ∈ Finset.Ioi i,
        stressMu (scaledR a H τ i j)*(‖scaledAccel p a H τ i‖+‖scaledAccel p a H τ j‖)) ≤
        C/H*(budgetB p a s+p.k*budgetE a s) ∧
      chordBudgetU p a P H s c ≤
        C*(p.lam*p.k*(actionFamily p a P H s c).toReal +
          p.lam*((p.k:ℝ)^2+budgetB p a s+p.k*budgetE a s)+budgetW p a s) := by
  sorry

/-- D5: radial primitive has matching value and derivative at r=1. -/
theorem correction_primitive_facts (p : StressParams) (H : ℝ) (hp : p.Valid) (hH : 0 < H) :
    ContDiffOn ℝ 1 (correctionC p H) (Ioi 0) ∧
    ∀ r > 0, |correctionC p H r| ≤ 12*(dimStress p r/H^2) ∧
      deriv (correctionC p H) r = -dimForce p r/H^2 +
        (1+1/(2-p.sigma))*ell p H*deriv stressTheta r := by
  sorry

/-- D5: differentiated radial correction apart from the explicit transition integral.
    Uses D4 and finite-family action (D1); no bound on the supremum assumed. -/
theorem pair_correction_bound (sigma B alpha : ℝ)
    (hsigma : 0 < sigma) (hsigma' : sigma < 1) (hB : 0 ≤ B) (halpha : 0 < alpha) :
    ∃ C : ℝ, 0 < C ∧ ∀ {n d : ℕ} (p : StressParams) (a : StressPaths n),
      p.sigma=sigma → p.extBound=B → StressData p a →
      ∀ (P : CoordinateProj d) H s, speedScale p H → s ∈ Icc 0 p.T →
      ∀ c : FrameTests d, c.Valid →
      (actionFamily p a P H s c).toReal ≤
      C*(p.k + p.lam*(p.k:ℝ)^2 + budgetW p a s + budgetT p a s +
        p.lam*budgetB p a s + chordBudgetU p a P H s c) +
        alpha*(actionFamily p a P H s c).toReal + |transitionIntegral p a P H s c| := by
  sorry

/-- D6: signed transition coarea cancellation (shallow and deep excursions).
    D2 supplies measurable finite excursions, V2 pairs crossings. -/
theorem transition_correction_bound (sigma B alpha : ℝ)
    (hsigma : 0 < sigma) (hsigma' : sigma < 1) (hB : 0 ≤ B) (halpha : 0 < alpha) :
    ∃ C : ℝ, 0 < C ∧ ∀ {n d : ℕ} (p : StressParams) (a : StressPaths n),
      p.sigma=sigma → p.extBound=B → StressData p a →
      ∀ (P : CoordinateProj d) H s, (d=1 ∨ d=2) → speedScale p H → s ∈ Icc 0 p.T →
      ∀ c : FrameTests d, c.Valid →
      |transitionIntegral p a P H s c| ≤
        C*(p.lam*(p.k:ℝ)^2 + budgetW p a s + budgetT p a s +
          p.lam*budgetB p a s + chordBudgetU p a P H s c + (excursionBudget p a s).toReal) +
        alpha*(actionFamily p a P H s c).toReal := by
  sorry

/-- D3a/D6: each finite family bound implies finite extended J. -/
theorem stress_action_bound (D Delta sigma B : ℝ) (hDelta : 0 < Delta)
    (hD : 0 < D) (hsigma : 0 < sigma) (hsigma' : sigma < 1) (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ {n : ℕ} (p : StressParams) (a : StressPaths n),
      fixedStressParams p D Delta sigma B → N₀ ≤ p.N → StressData p a →
      ∀ s ∈ Icc 0 p.T, stressJ p a s ≤ ENNReal.ofReal (C*budgetZ p a s) ∧
        stressJ p a s < ⊤ ∧ (p.k:ℝ) ≤ stressJReal p a s := by
  sorry

/-- D7: variation of a convex nonnegative gap along a chord. -/
theorem chord_slack {d : ℕ} (φ : Space d → ℝ) (hφ : AdmissibleTest φ)
    (z₀ z₁ ξ z : Space d) (hξ : ξ ∈ supportSlopes φ z) :
    (∫ u in Icc 0 1, |inner ℝ (z₁-z₀) (gradient φ (chord u z₁ z₀)-ξ)|) ≤
      (φ z₀-φ z-inner ℝ ξ (z₀-z))+(φ z₁-φ z-inner ℝ ξ (z₁-z)) := by
  sorry

end RepulsiveChaos
