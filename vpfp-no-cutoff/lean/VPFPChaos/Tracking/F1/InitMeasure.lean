module

public import VPFPChaos.Tracking.F1.Moments
public import VPFPChaos.Hierarchy.FluxKernel
public import Mathlib.Basic.ENNReal.BigOperators

/-!
# Block F1: the initial spatial marginal and its density bound

For a density `fIn` satisfying the `IsData` bound
`fIn(x,v) ≤ C₀ (1+|x|²)^{-m/2} e^{-κ|v|²}` with `m > 3`, `κ > 0`, the position marginal
`ν = marginalX (initialMeasure fIn)` is `volume.withDensity ρ` with
`ρ x = ∫⁻ v, ofReal (fIn (x,v))`, and `ρ` is bounded by a constant times
`(1+|x|²)^{-m/2}`.  We also define the truncated inverse-distance kernel
`trkF1_cut N y = min ‖y‖⁻¹ N` and record its elementary bounds.
-/

@[expose] public section

namespace VPFPChaos.Tracking.F1

open VPFPChaos
open VPFPChaos.Tracking
open VPFPChaos.Tracking.Interface
open CoulombCutoff MeasureTheory Set
open scoped NNReal ENNReal

/-- The truncated inverse-distance kernel `min ‖y‖⁻¹ N`.  On configurations with all
pair distances `> 1/N`, this agrees with `‖y‖⁻¹`. -/
noncomputable def trkF1_cut (N : ℕ) (y : Pos) : ℝ := min ‖y‖⁻¹ (N : ℝ)

/-- Elementary properties of the truncated kernel. -/
theorem trkF1_cut_spec (N : ℕ) (hN : 0 < N) :
    (∀ y, 0 ≤ trkF1_cut N y) ∧
    (∀ y, trkF1_cut N y ≤ (N : ℝ)) ∧
    (∀ y, trkF1_cut N y ≤ ‖y‖⁻¹) ∧
    (∀ y, (1 / (N : ℝ)) < ‖y‖ → trkF1_cut N y = ‖y‖⁻¹) ∧
    Measurable (trkF1_cut N) := by
  have hNr : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  refine ⟨fun y => le_min (inv_nonneg.mpr (norm_nonneg _)) hNr.le, fun y => min_le_right _ _,
    fun y => min_le_left _ _, fun y hy => ?_, ?_⟩
  · have hpos : 0 < ‖y‖ := lt_of_lt_of_le (by positivity) hy.le
    have hlt : ‖y‖⁻¹ < (N : ℝ) := by
      have hy' : (N : ℝ)⁻¹ < ‖y‖ := by simpa [one_div] using hy
      simpa using (inv_lt_inv₀ hpos (inv_pos.mpr hNr)).mpr hy'
    exact min_eq_left hlt.le
  · unfold trkF1_cut
    exact measurable_norm.inv.min measurable_const

/-- The spatial marginal density `ρ(x) = ∫⁻ v, ofReal (fIn (x,v))`. -/
noncomputable def trkF1_rho (fIn : Phase → ℝ) (x : Pos) : ℝ≥0∞ :=
  ∫⁻ v : Pos, ENNReal.ofReal (fIn (x, v))


/-- Measurability of the spatial marginal density. -/
theorem trkF1_rho_measurable {fIn : Phase → ℝ} (hfm : Measurable fIn) :
    Measurable (trkF1_rho fIn) := by
  have hF : Measurable (fun z : Phase => ENNReal.ofReal (fIn z)) :=
    ENNReal.measurable_ofReal.comp hfm
  exact hF.lintegral_prod_right'

/-- The position marginal of `initialMeasure fIn` is `volume.withDensity` of the spatial
density `trkF1_rho fIn`. -/
theorem trkF1_marginalX_eq (fIn : Phase → ℝ) (hfm : Measurable fIn) :
    marginalX (initialMeasure fIn) = volume.withDensity (trkF1_rho fIn) := by
  have hF : Measurable (fun z : Phase => ENNReal.ofReal (fIn z)) :=
    ENNReal.measurable_ofReal.comp hfm
  ext s hs
  unfold marginalX initialMeasure
  rw [Measure.map_apply measurable_fst hs, withDensity_apply _ (measurable_fst hs),
    withDensity_apply _ hs]
  have he : Prod.fst ⁻¹' s = s ×ˢ (univ : Set Pos) := by
    ext z; simp
  rw [he, Measure.volume_eq_prod, ← Measure.prod_restrict s univ, Measure.restrict_univ,
    lintegral_prod _ hF.aemeasurable]
  rfl

/-- The Gaussian integral in the velocity variable is finite. -/
theorem trkF1_gauss_lintegral_lt_top {κ : ℝ} (hκ : 0 < κ) :
    (∫⁻ v : Pos, ENNReal.ofReal (Real.exp (-(κ * ‖v‖ ^ 2)))) < ⊤ := by
  have h := VPFPChaos.Hierarchy.gauss_lintegral_lt_top κ hκ
  refine lt_of_le_of_lt (lintegral_mono fun v => ?_) h
  apply ENNReal.ofReal_le_ofReal
  apply Real.exp_le_exp.mpr
  exact le_of_eq (by ring)

/-- Pointwise bound of the spatial marginal density by the initial spatial decay profile. -/
theorem trkF1_rho_le_bound {T C₀ m κ ν : ℝ} {fIn : Phase → ℝ}
    {W : Measure C(ℝ≥0, Pos)} {E : ℝ → Pos → Pos}
    {γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase}
    (hD : IsData T C₀ m κ ν fIn W E γ) (hκ : 0 < κ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : Pos,
      trkF1_rho fIn x ≤ ENNReal.ofReal (C * (1 + ‖x‖ ^ 2) ^ (-(m / 2))) := by
  classical
  let C₀' : ℝ := max C₀ 0
  have hC₀' : 0 ≤ C₀' := le_max_right _ _
  let G : ℝ≥0∞ := ∫⁻ v : Pos, ENNReal.ofReal (Real.exp (-(κ * ‖v‖ ^ 2)))
  have hG : G < ⊤ := trkF1_gauss_lintegral_lt_top hκ
  let B : ℝ := G.toReal
  have hB : 0 ≤ B := ENNReal.toReal_nonneg
  refine ⟨C₀' * B, mul_nonneg hC₀' hB, fun x => ?_⟩
  have hA : 0 ≤ (1 + ‖x‖ ^ 2) ^ (-(m / 2)) := Real.rpow_nonneg (by positivity) _
  have hpt : ∀ v : Pos, ENNReal.ofReal (fIn (x, v)) ≤
      ENNReal.ofReal (C₀' * (1 + ‖x‖ ^ 2) ^ (-(m / 2)) * Real.exp (-(κ * ‖v‖ ^ 2))) := by
    intro v
    apply ENNReal.ofReal_le_ofReal
    have hb := hD.bound (x, v)
    have hexp : 0 ≤ Real.exp (-(κ * ‖v‖ ^ 2)) := (Real.exp_pos _).le
    have hle : C₀ * (1 + ‖x‖ ^ 2) ^ (-(m / 2)) * Real.exp (-(κ * ‖v‖ ^ 2))
        ≤ C₀' * (1 + ‖x‖ ^ 2) ^ (-(m / 2)) * Real.exp (-(κ * ‖v‖ ^ 2)) := by
      gcongr
      exact le_max_left _ _
    exact hb.trans hle
  calc trkF1_rho fIn x
      = ∫⁻ v : Pos, ENNReal.ofReal (fIn (x, v)) := rfl
    _ ≤ ∫⁻ v : Pos,
          ENNReal.ofReal (C₀' * (1 + ‖x‖ ^ 2) ^ (-(m / 2)) * Real.exp (-(κ * ‖v‖ ^ 2))) :=
        lintegral_mono hpt
    _ = ENNReal.ofReal (C₀' * (1 + ‖x‖ ^ 2) ^ (-(m / 2))) *
          ∫⁻ v : Pos, ENNReal.ofReal (Real.exp (-(κ * ‖v‖ ^ 2))) := by
        have hmul : ∀ v : Pos,
            ENNReal.ofReal (C₀' * (1 + ‖x‖ ^ 2) ^ (-(m / 2)) * Real.exp (-(κ * ‖v‖ ^ 2)))
              = ENNReal.ofReal (C₀' * (1 + ‖x‖ ^ 2) ^ (-(m / 2)))
                * ENNReal.ofReal (Real.exp (-(κ * ‖v‖ ^ 2))) := by
          intro v
          rw [ENNReal.ofReal_mul (mul_nonneg hC₀' hA)]
        simp_rw [hmul]
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ = ENNReal.ofReal (C₀' * (1 + ‖x‖ ^ 2) ^ (-(m / 2))) * ENNReal.ofReal B := by
        rw [show ENNReal.ofReal B = G from ENNReal.ofReal_toReal hG.ne]
    _ = ENNReal.ofReal (C₀' * B * (1 + ‖x‖ ^ 2) ^ (-(m / 2))) := by
        rw [← ENNReal.ofReal_mul (mul_nonneg hC₀' hA)]
        congr 1
        ring

end VPFPChaos.Tracking.F1
