module

public import ChaosF.Final.Proofs.SmcSep4
public import ChaosF.Final.Proofs.FinDens
public import ChaosF.Setting.Law

/-! # Part F, `smc_sep_compl`, step (4): the likelihood transfer at a fixed time.

On `goodInitial`, the event `{flow_s Z in E, |Lambda_s(Z)| <= l}` has `Z(0)`-probability at most `e^l` times the product law
at time `s` of `E`: the density version (`DensityVersion`) gives the density of `Z(s)` as `e^{Lambda}` times the reference
density `prod f_s`. -/

@[expose] public section

namespace ChaosF

open MeasureTheory InformationTheory Set Filter
open scoped ENNReal ContDiff Topology

/-- The likelihood transfer: `P(Z(s) in E, |Lambda_s| <= l) <= e^l f_s^{⊗N}(E)`. -/
theorem smc_transfer {T pad C₀ c₀ : ℝ} {f : ℝ → Phase → ℝ} (hf : ChaosData T pad C₀ c₀ f) (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (β : ℝ) {N : ℕ}
    (hN : 1 ≤ N) (hDV : DensityVersion ζ β f N) {s : ℝ} (hs : s ∈ Icc 0 T) (ℓ : ℝ) (E : Set (Config N))
    (hE : MeasurableSet E) :
    productLaw f 0 N {Z | Z ∈ goodInitial ζ β ∧ particleFlow ζ β s Z ∈ E ∧ |likelihood ζ β f s Z| ≤ ℓ} ≤
      ENNReal.ofReal (Real.exp ℓ) * productLaw f s N E := by
  have h0 : (0 : ℝ) ∈ paddedWindow T pad := ⟨by linarith [hf.pad_pos], by linarith [hf.T_pos, hf.pad_pos]⟩
  have hsw : s ∈ paddedWindow T pad := ⟨by linarith [hs.1, hf.pad_pos], by linarith [hs.2, hf.pad_pos]⟩
  have hmeasf : Measurable (f s) := (fin_dens_chaos hf.toBaseData hsw).meas
  have hflowM : Measurable (particleFlow ζ β s) :=
    (ChaosF.Proofs.tag_flow_meas ζ hζ β hN).comp (measurable_const.prodMk measurable_id)
  have hflowAE : AEMeasurable (particleFlow ζ β s) (productLaw f 0 N) := hflowM.aemeasurable
  have hD : Measurable (fun Y : Config N => particleDensity ζ β f s Y) :=
    hDV.1.comp (measurable_const.prodMk measurable_id)
  have hTm : MeasurableSet {Y : Config N | Y ∈ E ∧
      |Real.log (particleDensity ζ β f s Y) - Real.log (referenceDensity f s Y)| ≤ ℓ} := by
    have hR : Measurable (fun Y : Config N => referenceDensity f s Y) :=
      Finset.measurable_prod _ fun i _ => hmeasf.comp (measurable_pi_apply i)
    have hA : Measurable (fun Y : Config N =>
        |Real.log (particleDensity ζ β f s Y) - Real.log (referenceDensity f s Y)|) :=
      continuous_abs.measurable.comp ((Real.measurable_log.comp hD).sub (Real.measurable_log.comp hR))
    exact hE.inter (measurableSet_le hA measurable_const)
  set T_ := {Y : Config N | Y ∈ E ∧
      |Real.log (particleDensity ζ β f s Y) - Real.log (referenceDensity f s Y)| ≤ ℓ} with hT_
  -- the pointwise density bound on `T_`
  have hpt : ∀ Y ∈ T_, ENNReal.ofReal (particleDensity ζ β f s Y) ≤
      ENNReal.ofReal (Real.exp ℓ) * ∏ i, ENNReal.ofReal (f s (Y i)) := by
    intro Y hY
    obtain ⟨-, hY2⟩ := hY
    have hRpos : 0 < referenceDensity f s Y := Finset.prod_pos fun i _ => hf.positive s hsw (Y i)
    have hDnn : 0 ≤ particleDensity ζ β f s Y := by
      unfold particleDensity
      split_ifs
      · exact Finset.prod_nonneg fun i _ => (hf.positive 0 h0 _).le
      · exact le_rfl
    have hkey : particleDensity ζ β f s Y ≤ Real.exp ℓ * referenceDensity f s Y := by
      rcases hDnn.eq_or_lt with hD0 | hDpos
      · rw [← hD0]
        exact (mul_pos (Real.exp_pos ℓ) hRpos).le
      · have hl : Real.log (particleDensity ζ β f s Y) ≤ Real.log (Real.exp ℓ * referenceDensity f s Y) := by
          rw [Real.log_mul (Real.exp_pos ℓ).ne' hRpos.ne', Real.log_exp]
          have := (abs_le.1 hY2).2
          linarith
        exact (Real.log_le_log_iff hDpos (mul_pos (Real.exp_pos ℓ) hRpos)).1 hl
    calc ENNReal.ofReal (particleDensity ζ β f s Y)
        ≤ ENNReal.ofReal (Real.exp ℓ * referenceDensity f s Y) := ENNReal.ofReal_le_ofReal hkey
      _ = ENNReal.ofReal (Real.exp ℓ) * ∏ i, ENNReal.ofReal (f s (Y i)) := by
          rw [ENNReal.ofReal_mul (Real.exp_pos ℓ).le]
          congr 1
          exact ENNReal.ofReal_prod_of_nonneg fun i _ => (hf.positive s hsw (Y i)).le
  -- the chain of inequalities
  have hsub : {Z : Config N | Z ∈ goodInitial ζ β ∧ particleFlow ζ β s Z ∈ E ∧ |likelihood ζ β f s Z| ≤ ℓ} ⊆
      (particleFlow ζ β s) ⁻¹' T_ := by
    rintro Z ⟨hZ, hZE, hZl⟩
    refine ⟨hZE, ?_⟩
    have hlik : likelihood ζ β f s Z = Real.log (particleDensity ζ β f s (particleFlow ζ β s Z)) -
        Real.log (referenceDensity f s (particleFlow ζ β s Z)) := by
      unfold likelihood
      rw [if_pos hZ]
    rw [← hlik]
    exact hZl
  have hPL : productLaw f s N = volume.withDensity (fun Y : Config N => ∏ i, ENNReal.ofReal (f s (Y i))) :=
    CoulombCutoff.initialLaw_eq_withDensity (N := N) hmeasf
  calc productLaw f 0 N {Z | Z ∈ goodInitial ζ β ∧ particleFlow ζ β s Z ∈ E ∧ |likelihood ζ β f s Z| ≤ ℓ}
      ≤ productLaw f 0 N ((particleFlow ζ β s) ⁻¹' T_) := measure_mono hsub
    _ ≤ (productLaw f 0 N).map (particleFlow ζ β s) T_ := Measure.le_map_apply hflowAE T_
    _ = ∫⁻ Y in T_, ENNReal.ofReal (particleDensity ζ β f s Y) := by
        rw [show Measure.map (particleFlow ζ β s) (productLaw f 0 N) = particleLaw (N := N) ζ β f s from rfl,
          hDV.2.2.1 s, withDensity_apply _ hTm]
    _ ≤ ∫⁻ Y in T_, ENNReal.ofReal (Real.exp ℓ) * ∏ i, ENNReal.ofReal (f s (Y i)) :=
        setLIntegral_mono' hTm hpt
    _ ≤ ∫⁻ Y in E, ENNReal.ofReal (Real.exp ℓ) * ∏ i, ENNReal.ofReal (f s (Y i)) :=
        lintegral_mono_set (fun Y hY => hY.1)
    _ = ENNReal.ofReal (Real.exp ℓ) * productLaw f s N E := by
        rw [hPL, withDensity_apply _ hE, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]

end ChaosF
