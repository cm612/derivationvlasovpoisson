module
public import RepulsiveChaos.Stress.Setting
public import RepulsiveChaos.Stress.ChordSlackProof
public import RepulsiveChaos.Stress.CorrectionPrimitiveProof
public import RepulsiveChaos.Stress.Chord.Defs
public import RepulsiveChaos.Stress.Chord.Budget
public import RepulsiveChaos.Stress.Chord.Primitive
public import RepulsiveChaos.Stress.Chord.CorrectionAssemble
public import RepulsiveChaos.Stress.Chord.CorrectionDeriv
public import RepulsiveChaos.Stress.Rest.ActionBound
public import RepulsiveChaos.Stress.Rest.TransitionAssembly

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [RepulsiveChaos.ProfileFamily]
namespace RepulsiveChaos
open MeasureTheory Set
open scoped ENNReal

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
  exact StressChord.stress_chord_bound_of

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
  exact StressChord.pair_correction_bound_of StressChord.ci_ac_deriv sigma B alpha hsigma hsigma' hB halpha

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
  exact StressRest.transition_correction_bound_assembly sigma B alpha hsigma hsigma' hB halpha

/-- D3a/D6: each finite family bound implies finite extended J. -/
theorem stress_action_bound (D Delta sigma B : ℝ) (hDelta : 0 < Delta)
    (hD : 0 < D) (hsigma : 0 < sigma) (hsigma' : sigma < 1) (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ {n : ℕ} (p : StressParams) (a : StressPaths n),
      fixedStressParams p D Delta sigma B → N₀ ≤ p.N → StressData p a →
      ∀ s ∈ Icc 0 p.T, stressJ p a s ≤ ENNReal.ofReal (C*budgetZ p a s) ∧
        stressJ p a s < ⊤ ∧ (p.k:ℝ) ≤ stressJReal p a s :=
  stress_action_bound_of transition_correction_bound D Delta sigma B hDelta hD hsigma hsigma' hB

/-- D7: variation of a convex nonnegative gap along a chord. -/
theorem chord_slack {d : ℕ} (φ : Space d → ℝ) (hφ : AdmissibleTest φ)
    (z₀ z₁ ξ z : Space d) (hξ : ξ ∈ supportSlopes φ z) :
    (∫ u in Icc 0 1, |inner ℝ (z₁-z₀) (gradient φ (chord u z₁ z₀)-ξ)|) ≤
      (φ z₀-φ z-inner ℝ ξ (z₀-z))+(φ z₁-φ z-inner ℝ ξ (z₁-z)) := chord_slack_proof φ hφ z₀ z₁ ξ z hξ

end RepulsiveChaos
