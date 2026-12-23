module
public import RepulsiveChaos.Stress.Setting
public import RepulsiveChaos.Stress.ChordSlackProof
public import RepulsiveChaos.Stress.CorrectionPrimitiveProof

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

/-- Regularity and the derivative identities of the primitive, proved in one place. -/
theorem correction_primitive_facts_proof (p : StressParams) (H : ℝ) (hp : p.Valid) (hH : 0 < H) :
    ContDiffOn ℝ 1 (correctionC p H) (Ioi 0) ∧
    ∀ r > 0, |correctionC p H r| ≤ 12*(dimStress p r/H^2) ∧
      deriv (correctionC p H) r = -dimForce p r/H^2 +
        (1+1/(2-p.sigma))*ell p H*deriv stressTheta r := by
  obtain ⟨-, -, -, -, -, hσ0, hσ1, hlam, -, -, -⟩ := hp
  have hℓ : 0 < ell p H := div_pos hlam (by positivity)
  have hder : ∀ r : ℝ, 0 < r → HasDerivAt (correctionC p H)
      (ell p H * (if r ≤ 1 then (1 + 1 / (2 - p.sigma)) * deriv stressTheta r - r ^ (1 - p.sigma)
        else -(r ^ 2)⁻¹)) r :=
    fun r hr => primG_hasDerivAt (σ := p.sigma) (ℓ := ell p H) hσ1 hr
  have hC1 : ContDiffOn ℝ 1 (correctionC p H) (Ioi 0) := by
    rw [contDiffOn_one_iff_derivWithin isOpen_Ioi.uniqueDiffOn]
    refine ⟨fun r hr => (hder r hr).differentiableAt.differentiableWithinAt, ?_⟩
    have hcontD : ContinuousOn (deriv (correctionC p H)) (Ioi 0) :=
      (primDeriv_continuousOn (ℓ := ell p H) hσ1).congr (fun r hr => (hder r hr).deriv)
    exact hcontD.congr (fun r hr => derivWithin_of_isOpen isOpen_Ioi hr)
  refine ⟨hC1, fun r hr => ⟨?_, ?_⟩⟩
  · rcases le_or_gt r 1 with hr1 | hr1
    · have hcorr : correctionC p H r = ell p H * ((1 + 1 / (2 - p.sigma)) * stressTheta r
          - r ^ (2 - p.sigma) / (2 - p.sigma)) := by
        unfold correctionC
        rw [if_pos hr1]
      have hdim : dimStress p r = r * (p.lam * r ^ (1 - p.sigma)) := by
        unfold dimStress
        rw [dimForce_eq_of_le hσ1 hr hr1]
      have hkey : 12 * (dimStress p r / H ^ 2) = ell p H * (12 * r ^ (2 - p.sigma)) := by
        rw [hdim, rpow_one_sub_sigma_mul hr]
        unfold ell
        field_simp
      rw [hcorr, abs_mul, abs_of_pos hℓ, hkey]
      exact mul_le_mul_of_nonneg_left (primX_bound hσ0 hσ1 hr hr1) hℓ.le
    · have hcorr : correctionC p H r = ell p H * r⁻¹ := by
        unfold correctionC
        rw [if_neg (not_le.2 hr1)]
      have hdim : dimStress p r = r * (p.lam * (r ^ 2)⁻¹) := by
        unfold dimStress
        rw [dimForce_eq_of_one_le hσ1 hr1.le, rpow_neg_two_eq hr]
      have hkey : 12 * (dimStress p r / H ^ 2) = 12 * (ell p H * r⁻¹) := by
        rw [hdim]
        unfold ell
        field_simp
      have hnn : 0 ≤ ell p H * r⁻¹ := mul_nonneg hℓ.le (inv_nonneg.2 hr.le)
      rw [hcorr, abs_of_nonneg hnn, hkey]
      linarith
  · rw [(hder r hr).deriv]
    rcases le_or_gt r 1 with hr1 | hr1
    · rw [if_pos hr1, dimForce_eq_of_le hσ1 hr hr1]
      unfold ell
      field_simp
      ring
    · rw [if_neg (not_le.2 hr1), deriv_stressTheta_of_one_lt hr1, dimForce_eq_of_one_le hσ1 hr1.le,
        rpow_neg_two_eq hr]
      unfold ell
      field_simp
      ring

/-- D5: radial primitive has matching value and derivative at r=1. -/
theorem correction_primitive_facts (p : StressParams) (H : ℝ) (hp : p.Valid) (hH : 0 < H) :
    ContDiffOn ℝ 1 (correctionC p H) (Ioi 0) ∧
    ∀ r > 0, |correctionC p H r| ≤ 12*(dimStress p r/H^2) ∧
      deriv (correctionC p H) r = -dimForce p r/H^2 +
        (1+1/(2-p.sigma))*ell p H*deriv stressTheta r :=
  correction_primitive_facts_proof p H hp hH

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
      (φ z₀-φ z-inner ℝ ξ (z₀-z))+(φ z₁-φ z-inner ℝ ξ (z₁-z)) := chord_slack_proof φ hφ z₀ z₁ ξ z hξ

end RepulsiveChaos
