module

public import RieszChaos.ProofsB.SoftReverse.Sdsa0Pi
public import RieszChaos.ProofsB.SoftReverse.SdeDefs

/-! # Item (2): the change of measure `sdsa_change` (prefix `sdsa_`)

For a regularised particle flow `S` (volume preserving, `IsRegularisedParticleFlow`) and a profile `g` with the
bounds of `SdyData`, the density of the initial product law at `Z` is
`∏ g 0 (Z i) = exp(Λ_s(Z)) ∏ g s (S_s Z i)`, where `Λ_s = pathLogRatio S g (g 0) s`.  Hence on `{Λ_s ≤ L}`
the initial law is at most `exp L` times the image of the time-`s` law under `S_s`, and volume preservation of
`S_s` gives the claim.  No constant is involved. -/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace RieszChaos.ProofsB

open RieszChaos

/-- **Item (2).** The change-of-measure inequality for the path log-likelihood `Λ_s`. -/
theorem sdsa_change {C d T : ℝ} {χ : ℝ → ℝ} {g : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    {N : ℕ} {S : ℝ → Config N → Config N}
    (hD : SdyData C d T χ g Φ) (hS : IsRegularisedParticleFlow χ d S)
    {s : ℝ} (hs : s ∈ softTimeInterval T)
    (F : Config N → ℝ≥0∞) (hF : Measurable F) (L : ℝ) :
    ∫⁻ Z in {Z : Config N | pathLogRatio S g (g 0) s Z ≤ L}, F (S s Z) ∂(initialProductLaw (g 0) N)
      ≤ ENNReal.ofReal (Real.exp L) * ∫⁻ Y, F Y ∂(productLaw g s N) := by
  have hs0 : (0 : ℝ) ∈ softTimeInterval T := ⟨le_rfl, hD.T_pos.le⟩
  have hpos0 : ∀ z : Phase, 0 < g 0 z := fun z => hD.pos 0 hs0 z
  have hposs : ∀ z : Phase, 0 < g s z := fun z => hD.pos s hs z
  have hg0 : Measurable (g 0) := (hD.regularity.slice_contDiff 0 hs0).continuous.measurable
  have hgs : Measurable (g s) := (hD.regularity.slice_contDiff s hs).continuous.measurable
  have : SigmaFinite ((volume : Measure Phase).withDensity (fun z => ENNReal.ofReal (g 0 z))) :=
    sigmaFinite_vlasovMeasure g 0
  have : SigmaFinite ((volume : Measure Phase).withDensity (fun z => ENNReal.ofReal (g s z))) :=
    sigmaFinite_vlasovMeasure g s
  set ρ0 : Config N → ℝ≥0∞ := fun Z => ∏ i, ENNReal.ofReal (g 0 (Z i)) with hρ0def
  set ρs : Config N → ℝ≥0∞ := fun Y => ∏ i, ENNReal.ofReal (g s (Y i)) with hρsdef
  have hρ0 : Measurable ρ0 :=
    Finset.measurable_prod _ (fun i _ => (hg0.ennreal_ofReal).comp (measurable_pi_apply i))
  have hρs : Measurable ρs :=
    Finset.measurable_prod _ (fun i _ => (hgs.ennreal_ofReal).comp (measurable_pi_apply i))
  have hI : initialProductLaw (g 0) N = (volume : Measure (Config N)).withDensity ρ0 := by
    unfold initialProductLaw productMeasure oneParticleMeasure
    rw [sdsa_pi_withDensity (volume : Measure Phase) (fun z => ENNReal.ofReal (g 0 z))
      (hg0.ennreal_ofReal) N, ← volume_pi]
  have hJ : productLaw g s N = (volume : Measure (Config N)).withDensity ρs := by
    unfold productLaw productMeasure oneParticleMeasure
    rw [sdsa_pi_withDensity (volume : Measure Phase) (fun z => ENNReal.ofReal (g s z))
      (hgs.ennreal_ofReal) N, ← volume_pi]
  -- pointwise density identity `ρ0 Z = exp(Λ_s Z) ρs (S_s Z)`
  have hid : ∀ Z : Config N, ρ0 Z
      = ENNReal.ofReal (Real.exp (pathLogRatio S g (g 0) s Z)) * ρs (S s Z) := by
    intro Z
    have hprod : ∏ i, g 0 (Z i)
        = Real.exp (pathLogRatio S g (g 0) s Z) * ∏ i, g s ((S s Z) i) := by
      unfold pathLogRatio
      rw [Real.exp_sum, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl (fun i _ => ?_)
      rw [Real.exp_sub, Real.exp_log (hpos0 _), Real.exp_log (hposs _)]
      have hne : g s ((S s Z) i) ≠ 0 := (hposs _).ne'
      field_simp
    simp only [hρ0def, hρsdef]
    rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ => (hpos0 _).le), hprod,
      ENNReal.ofReal_mul (Real.exp_pos _).le,
      ENNReal.ofReal_prod_of_nonneg (fun i _ => (hposs _).le)]
  have hΛm : Measurable (fun Z : Config N => pathLogRatio S g (g 0) s Z) := by
    unfold pathLogRatio
    exact Finset.measurable_sum _ (fun i _ =>
      (Real.measurable_log.comp (hg0.comp (measurable_pi_apply i))).sub
        (Real.measurable_log.comp (hgs.comp ((measurable_pi_apply i).comp (hS.measurable s)))))
  have hA : MeasurableSet {Z : Config N | pathLogRatio S g (g 0) s Z ≤ L} :=
    measurableSet_le hΛm measurable_const
  have hGm : Measurable ((fun Z : Config N => F (S s Z))) := hF.comp (hS.measurable s)
  rw [hI, hJ, ← lintegral_indicator hA, lintegral_withDensity_eq_lintegral_mul _ hρ0
    (hGm.indicator hA), lintegral_withDensity_eq_lintegral_mul _ hρs hF]
  have hpt : ∀ Z : Config N, ρ0 Z * {Z : Config N | pathLogRatio S g (g 0) s Z ≤ L}.indicator
      (fun Z => F (S s Z)) Z
      ≤ ENNReal.ofReal (Real.exp L) * (ρs (S s Z) * F (S s Z)) := by
    intro Z
    by_cases hZ : pathLogRatio S g (g 0) s Z ≤ L
    · have hmem : Z ∈ {Z : Config N | pathLogRatio S g (g 0) s Z ≤ L} := hZ
      rw [indicator_of_mem hmem, hid Z]
      calc ENNReal.ofReal (Real.exp (pathLogRatio S g (g 0) s Z)) * ρs (S s Z) * F (S s Z)
          = ENNReal.ofReal (Real.exp (pathLogRatio S g (g 0) s Z)) * (ρs (S s Z) * F (S s Z)) := by
            ring
        _ ≤ ENNReal.ofReal (Real.exp L) * (ρs (S s Z) * F (S s Z)) :=
            mul_le_mul' (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 hZ)) le_rfl
    · have hnmem : Z ∉ {Z : Config N | pathLogRatio S g (g 0) s Z ≤ L} := hZ
      rw [indicator_of_notMem hnmem, mul_zero]
      exact zero_le
  calc ∫⁻ Z, ρ0 Z * {Z : Config N | pathLogRatio S g (g 0) s Z ≤ L}.indicator
        (fun Z => F (S s Z)) Z ∂(volume : Measure (Config N))
      ≤ ∫⁻ Z, ENNReal.ofReal (Real.exp L) * (ρs (S s Z) * F (S s Z))
          ∂(volume : Measure (Config N)) := lintegral_mono hpt
    _ = ENNReal.ofReal (Real.exp L) * ∫⁻ Z, ρs (S s Z) * F (S s Z) ∂(volume : Measure (Config N)) :=
        lintegral_const_mul _ ((hρs.comp (hS.measurable s)).mul (hF.comp (hS.measurable s)))
    _ = ENNReal.ofReal (Real.exp L) * ∫⁻ Y, ρs Y * F Y ∂(volume : Measure (Config N)) := by
        congr 1
        exact (hS.volume_preserving s).lintegral_comp (hρs.mul hF)

end RieszChaos.ProofsB
