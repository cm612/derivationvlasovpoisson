module
public import RepulsiveChaos.Stress.Setting
public import RepulsiveChaos.Stress.CorrectionPrimitiveProof
public import RepulsiveChaos.Stress.Chord.Defs

/-! # Radial primitive of the correction (D5): moved unchanged from `Stress/Correction.lean`. -/

@[expose] public section
namespace RepulsiveChaos
open MeasureTheory Set
open scoped ENNReal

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


end RepulsiveChaos
