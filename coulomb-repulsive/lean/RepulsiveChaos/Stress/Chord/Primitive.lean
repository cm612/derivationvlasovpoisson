module
public import RepulsiveChaos.Stress.Setting
public import RepulsiveChaos.Stress.CorrectionPrimitiveProof
public import RepulsiveChaos.Stress.Chord.Defs

/-! # Radial primitive of the correction (D5): moved unchanged from `Stress/Correction.lean`. -/

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [RepulsiveChaos.ProfileFamily]
namespace RepulsiveChaos
open MeasureTheory Set
open scoped ENNReal

theorem corrK_ge_twelve : 12 ≤ corrK := by
  unfold corrK
  have := ProfileFamily.one_le
  nlinarith

theorem corrK_pos : 0 < corrK := by linarith [corrK_ge_twelve]

theorem corrM_ge_twelve : 12 ≤ corrM := by
  unfold corrM
  have h1 := corrK_ge_twelve
  have h2 : 1 ≤ ProfileFamily.Cg := ProfileFamily.one_le
  nlinarith

theorem corrK_le_corrM : corrK ≤ corrM := by
  unfold corrM
  have h1 := corrK_pos
  have h2 : 1 ≤ ProfileFamily.Cg := ProfileFamily.one_le
  nlinarith

theorem corrM_pos : 0 < corrM := by linarith [corrM_ge_twelve]

/-- Regularity and the derivative identities of the primitive, proved in one place. -/
theorem correction_primitive_facts_proof (p : StressParams) (H : ℝ) (hp : p.Valid) (hH : 0 < H) :
    ContDiffOn ℝ 1 (correctionC p H) (Ioi 0) ∧
    ∀ r > 0, |correctionC p H r| ≤ corrK*(dimStress p r/H^2) ∧
      deriv (correctionC p H) r = -dimForce p r/H^2 +
        (corrC0 p)*ell p H*deriv stressTheta r := by
  obtain ⟨-, -, -, -, -, hσ0, hσ1, hlam, -, -, -⟩ := hp
  have hℓ : 0 < ell p H := div_pos hlam (by positivity)
  have hspec := ProfileFamily.spec p.N p.sigma hσ0 hσ1
  have hCg1 : 1 ≤ ProfileFamily.Cg := ProfileFamily.one_le
  have hCg0 : 0 < ProfileFamily.Cg := by linarith
  have hG : ∀ r : ℝ, 0 < r → HasDerivAt (corrG p) (ProfileFamily.g p.N p.sigma r) r :=
    fun r hr => hspec.hasDerivAt_prim hCg0.le hσ1 hr
  have hc₀ : corrC0 p = 1 + corrG p 1 := rfl
  have hder : ∀ r : ℝ, 0 < r → HasDerivAt (correctionC p H)
      (ell p H * (corrC0 p * deriv stressTheta r - ProfileFamily.g p.N p.sigma r)) r :=
    fun r hr => primG_hasDerivAt (ℓ := ell p H) hG hspec.outer hc₀ hr
  have hC1 : ContDiffOn ℝ 1 (correctionC p H) (Ioi 0) := by
    rw [contDiffOn_one_iff_derivWithin isOpen_Ioi.uniqueDiffOn]
    refine ⟨fun r hr => (hder r hr).differentiableAt.differentiableWithinAt, ?_⟩
    have hcontD : ContinuousOn (deriv (correctionC p H)) (Ioi 0) :=
      (primDeriv_continuousOn (ℓ := ell p H) (c₀ := corrC0 p) hspec.cont).congr
        (fun r hr => (hder r hr).deriv)
    exact hcontD.congr (fun r hr => derivWithin_of_isOpen isOpen_Ioi hr)
  have hdF : ∀ r : ℝ, 0 < r → dimForce p r = p.lam * ProfileFamily.g p.N p.sigma r := fun r _ => rfl
  refine ⟨hC1, fun r hr => ⟨?_, ?_⟩⟩
  · have hK := corrK_ge_twelve
    have hdS : dimStress p r / H ^ 2 = ell p H * (r * ProfileFamily.g p.N p.sigma r) := by
      unfold dimStress ell dimForce
      field_simp
    rw [hdS]
    rcases le_or_gt r 1 with hr1 | hr1
    · have hcorr : correctionC p H r = ell p H * (corrC0 p * stressTheta r - corrG p r) := by
        unfold correctionC
        rw [if_pos hr1]
      have hpw : 0 < r ^ (1 - p.sigma) := Real.rpow_pos_of_pos hr _
      have hmin : min (r ^ (1 - p.sigma)) (r ^ (-2 : ℝ)) = r ^ (1 - p.sigma) :=
        min_eq_left (Real.rpow_le_rpow_of_exponent_ge hr hr1 (by linarith))
      have hrg : (ProfileFamily.Cg)⁻¹ * r ^ (2 - p.sigma) ≤ r * ProfileFamily.g p.N p.sigma r := by
        have h := hspec.env_le r hr
        rw [hmin] at h
        rw [rpow_one_sub_sigma_mul hr]
        nlinarith [mul_le_mul_of_nonneg_left h hr.le]
      have hG0 : 0 ≤ corrG p r := hspec.prim_nonneg hr.le
      have hG1 : corrG p r ≤ corrG p 1 := hspec.prim_mono hCg0.le hσ1 hr.le hr1
      have hG1' : corrG p 1 ≤ ProfileFamily.Cg := by
        have this : corrG p 1 ≤ ProfileFamily.Cg * ((1:ℝ) ^ (2 - p.sigma) / (2 - p.sigma)) :=
          hspec.prim_le hCg0.le hσ1 (zero_le_one : (0 : ℝ) ≤ 1)
        rw [Real.one_rpow] at this
        have h2 : 1 / (2 - p.sigma) ≤ 1 := by
          rw [div_le_one (by linarith)]; linarith
        nlinarith [mul_le_mul_of_nonneg_left h2 hCg0.le]
      have hGr : corrG p r ≤ ProfileFamily.Cg * r ^ (2 - p.sigma) := by
        have this : corrG p r ≤ ProfileFamily.Cg * (r ^ (2 - p.sigma) / (2 - p.sigma)) :=
          hspec.prim_le hCg0.le hσ1 hr.le
        have h2 : r ^ (2 - p.sigma) / (2 - p.sigma) ≤ r ^ (2 - p.sigma) :=
          div_le_self (Real.rpow_nonneg hr.le _) (by linarith)
        nlinarith [mul_le_mul_of_nonneg_left h2 hCg0.le]
      have hθ0 := stressTheta_nonneg r
      have hθ1 := stressTheta_le_one r
      have hc0 : corrC0 p = 1 + corrG p 1 := rfl
      rw [hcorr, abs_mul, abs_of_pos hℓ]
      rw [show corrK * (ell p H * (r * ProfileFamily.g p.N p.sigma r)) =
        ell p H * (corrK * (r * ProfileFamily.g p.N p.sigma r)) by ring]
      refine mul_le_mul_of_nonneg_left ?_ hℓ.le
      have hq : 0 < r ^ (2 - p.sigma) := Real.rpow_pos_of_pos hr _
      unfold corrK
      rcases le_or_gt r (1 / 2) with hh | hh
      · rw [stressTheta_zero_of_le hh, mul_zero, zero_sub, abs_neg, abs_of_nonneg hG0]
        have hinv : (ProfileFamily.Cg)⁻¹ * ProfileFamily.Cg = 1 := inv_mul_cancel₀ hCg0.ne'
        have h12 : 12 * ProfileFamily.Cg ^ 2 * ((ProfileFamily.Cg)⁻¹ * r ^ (2 - p.sigma)) =
            12 * ProfileFamily.Cg * r ^ (2 - p.sigma) := by
          field_simp
        have := mul_le_mul_of_nonneg_left hrg (by positivity : (0 : ℝ) ≤ 12 * ProfileFamily.Cg ^ 2)
        nlinarith [mul_pos hCg0 hq]
      · have hq14 : 1 / 4 ≤ r ^ (2 - p.sigma) := by
          have hA : (1 / 2 : ℝ) ^ (2 - p.sigma) ≤ r ^ (2 - p.sigma) :=
            Real.rpow_le_rpow (by norm_num) hh.le (by linarith)
          have hB : (1 / 2 : ℝ) ^ (2 : ℝ) ≤ (1 / 2 : ℝ) ^ (2 - p.sigma) :=
            Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by linarith)
          have h14 : (1 / 2 : ℝ) ^ (2 : ℝ) = 1 / 4 := by norm_num
          linarith
        have habs : |corrC0 p * stressTheta r - corrG p r| ≤ 3 * ProfileFamily.Cg := by
          rw [abs_le]
          constructor <;> nlinarith [mul_nonneg (by linarith : 0 ≤ corrC0 p) hθ0]
        refine habs.trans ?_
        have h3 : 12 * ProfileFamily.Cg ^ 2 * ((ProfileFamily.Cg)⁻¹ * r ^ (2 - p.sigma)) =
            12 * ProfileFamily.Cg * r ^ (2 - p.sigma) := by field_simp
        have := mul_le_mul_of_nonneg_left hrg (by positivity : (0 : ℝ) ≤ 12 * ProfileFamily.Cg ^ 2)
        nlinarith [mul_pos hCg0 hq]
    · have hcorr : correctionC p H r = ell p H * r⁻¹ := by
        unfold correctionC
        rw [if_neg (not_le.2 hr1)]
      have hrg : r * ProfileFamily.g p.N p.sigma r = r⁻¹ := by
        rw [hspec.outer r hr1.le, rpow_neg_two_eq hr]
        field_simp
      rw [hcorr, hrg, abs_of_nonneg (mul_nonneg hℓ.le (inv_nonneg.2 hr.le))]
      have hnn : 0 ≤ ell p H * r⁻¹ := mul_nonneg hℓ.le (inv_nonneg.2 hr.le)
      nlinarith [mul_nonneg (sub_nonneg.2 (by linarith [corrK_ge_twelve] : (1:ℝ) ≤ corrK)) hnn]
  · rw [(hder r hr).deriv]
    unfold dimForce ell
    field_simp
    ring

/-- D5: radial primitive has matching value and derivative at r=1. -/
theorem correction_primitive_facts (p : StressParams) (H : ℝ) (hp : p.Valid) (hH : 0 < H) :
    ContDiffOn ℝ 1 (correctionC p H) (Ioi 0) ∧
    ∀ r > 0, |correctionC p H r| ≤ corrK*(dimStress p r/H^2) ∧
      deriv (correctionC p H) r = -dimForce p r/H^2 +
        (corrC0 p)*ell p H*deriv stressTheta r :=
  correction_primitive_facts_proof p H hp hH


/-- `1 ≤ c₀ ≤ 2 Cg` (Part D: `1 + 1/(2-σ) ≤ 2`). -/
theorem corrC0_bounds {p : StressParams} (hs0 : 0 < p.sigma) (hs1 : p.sigma < 1) :
    1 ≤ corrC0 p ∧ corrC0 p ≤ 2 * ProfileFamily.Cg := by
  have hspec := ProfileFamily.spec p.N p.sigma hs0 hs1
  have hCg1 : 1 ≤ ProfileFamily.Cg := ProfileFamily.one_le
  have hCg0 : 0 < ProfileFamily.Cg := by linarith
  have hc0 : corrC0 p = 1 + corrG p 1 := rfl
  have h0 : 0 ≤ corrG p 1 := hspec.prim_nonneg zero_le_one
  have h2 : corrG p 1 ≤ ProfileFamily.Cg * ((1:ℝ) ^ (2 - p.sigma) / (2 - p.sigma)) :=
    hspec.prim_le hCg0.le hs1 (zero_le_one : (0:ℝ) ≤ 1)
  rw [Real.one_rpow] at h2
  have h3 : 1 / (2 - p.sigma) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
  constructor
  · linarith
  · nlinarith [mul_le_mul_of_nonneg_left h3 hCg0.le]

end RepulsiveChaos
