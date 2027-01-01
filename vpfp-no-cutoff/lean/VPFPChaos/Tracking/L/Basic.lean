module

public import VPFPChaos.Tracking.Statements

/-!
# Block L: basic definitions and elementary estimates

This file collects the elementary facts about the Coulomb kernel `kC`, the empirical
force `forceC`, the tracked error `trackSup` and the sample law `sampleLaw` that are used
in the proof of the tracking lower bound (`trkLAll`).  The declarations are prefixed by
`trkL_`.  Nothing here needs the reference flow or the probabilistic estimates of the
other block-L files.

Main declarations: `trkL_ell`, `trkL_kC_norm`, `trkL_kC_continuousAt`,
`trkL_avgNorm_one`, `trkL_lt_trackSup`, `trkL_initialMeasure_isProbabilityMeasure`.
-/

@[expose] public section

namespace VPFPChaos.Tracking

open CoulombCutoff MeasureTheory Set
open scoped NNReal ENNReal

/-- The scale `ℓ = N^{-1/3}` of the tracking estimate. -/
noncomputable def trkL_ell (N : ℕ) : ℝ := (N : ℝ) ^ (-(1 / 3 : ℝ))

/-- The Coulomb kernel never vanishes identically: its norm is `|x|⁻²` away from `0`. -/
theorem trkL_kC_norm {x : Pos} (hx : x ≠ 0) : ‖kC x‖ = (‖x‖ ^ 2)⁻¹ := by
  have hx0 : 0 < ‖x‖ := norm_pos_iff.mpr hx
  unfold kC
  rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_pow, abs_of_nonneg (norm_nonneg x)]
  field_simp [hx0.ne']

/-- `kC` is continuous away from the origin. -/
theorem trkL_kC_continuousAt {x : Pos} (hx : x ≠ 0) : ContinuousAt kC x := by
  have hx0 : 0 < ‖x‖ := norm_pos_iff.mpr hx
  unfold kC
  have hcont : ContinuousAt (fun y : Pos => ‖y‖ ^ 3) x :=
    (continuous_norm.continuousAt).pow 3
  have hne : ‖x‖ ^ 3 ≠ 0 := by positivity
  exact ((hcont.inv₀ hne).smul (continuousAt_id (x := x)))

/-- `avgNorm 1` is the plain average. -/
theorem trkL_avgNorm_one {N : ℕ} (u : Fin N → ℝ≥0∞) :
    avgNorm 1 u = (N : ℝ≥0∞)⁻¹ * ∑ i, u i := by
  unfold avgNorm
  simp [ENNReal.rpow_one]

/-- A single time `t ∈ (0,T]` gives a lower bound for `trackSup`. -/
theorem trkL_lt_trackSup {N : ℕ} {r T : ℝ} {Z : Config N × Noise N → ℝ → Config N}
    {γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase} {ω : Config N × Noise N} {t : ℝ}
    (ht0 : 0 < t) (htT : t ≤ T) :
    avgNorm r (fun i => dev Z γ ω i t) / ENNReal.ofReal t ≤ trackSup r T Z γ ω := by
  unfold trackSup
  exact le_iSup₂_of_le t ⟨ht0, htT⟩ le_rfl

/-- `dev` is nonnegative. -/
theorem trkL_dev_nonneg {N : ℕ} (Z : Config N × Noise N → ℝ → Config N)
    (γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase) (ω : Config N × Noise N) (i : Fin N) (t : ℝ) :
    0 ≤ dev Z γ ω i t := by
  unfold dev dPhase
  positivity

/-- The initial measure of a probability density is a probability measure. -/
theorem trkL_initialMeasure_isProbabilityMeasure {fIn : Phase → ℝ}
    (_hmeas : Measurable fIn) (_hnonneg : ∀ z, 0 ≤ fIn z)
    (hmass : ∫⁻ z, ENNReal.ofReal (fIn z) = 1) :
    IsProbabilityMeasure (initialMeasure fIn) := by
  constructor
  unfold initialMeasure
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  exact hmass

end VPFPChaos.Tracking
