module

public import RieszChaos.ProofsB.ZeroSub.ZsbLayers
public import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence

/-! # Uniform convergence of density-weighted kernels -/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology ENNReal

namespace RieszChaos.ProofsB

/-- Uniform pointwise convergence with an integrable squared envelope gives
uniform convergence in the common Lebesgue second norm. -/
theorem zsk_uniform_eLpNorm {I : Set ℝ}
    {G : ℕ → ℝ → Phase × Phase → ℝ} {b : Phase × Phase → ℝ≥0∞}
    (hG : ∀ n t, t ∈ I → Measurable (G n t))
    (hbound : ∀ n t, t ∈ I → ∀ p, ‖G n t p‖ₑ ^ 2 ≤ b p)
    (hb : ∫⁻ p, b p ∂volume ≠ ⊤)
    (hpt : ∀ p ε, 0 < ε → ∀ᶠ n in atTop, ∀ t ∈ I, ‖G n t p‖ < ε) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ t ∈ I,
      eLpNorm (G n t) 2 volume ≤ ENNReal.ofReal ε := by
  classical
  intro ε hε
  by_contra hn
  have hbad : ∃ᶠ n in atTop, ∃ t ∈ I,
      ENNReal.ofReal ε < eLpNorm (G n t) 2 volume := by
    exact (show ∃ᶠ n : ℕ in atTop, ¬ ∀ t ∈ I,
      eLpNorm (G n t) 2 volume ≤ ENNReal.ofReal ε by simpa [Filter.Frequently] using hn).mono fun n h => by
      push Not at h
      simpa only [exists_prop] using h
  obtain ⟨n₀, t₀, ht₀, _⟩ := hbad.exists
  let Bad (n : ℕ) := ∃ t ∈ I, ENNReal.ofReal ε < eLpNorm (G n t) 2 volume
  let sample (n : ℕ) : ℝ := if h : Bad n then h.choose else t₀
  have hsample (n : ℕ) : sample n ∈ I := by
    by_cases h : Bad n
    · simpa only [sample, dite_eq_left h] using h.choose_spec.1
    · simpa only [sample, dite_eq_right h] using ht₀
  have hpoint (p : Phase × Phase) :
      Tendsto (fun n => G n (sample n) p) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro δ hδ
    filter_upwards [hpt p δ hδ] with n hn
    simpa only [dist_zero_right] using hn _ (hsample n)
  have hint : Tendsto (fun n => ∫⁻ p, ‖G n (sample n) p‖ₑ ^ 2 ∂volume)
      atTop (𝓝 0) := by
    have h := tendsto_lintegral_filter_of_dominated_convergence (μ := volume)
      (l := atTop) (F := fun n p => ‖G n (sample n) p‖ₑ ^ 2) (f := fun _ => 0) b
      (Eventually.of_forall fun n => (hG n _ (hsample n)).eNorm.pow_const 2)
      (Eventually.of_forall fun n => ae_of_all _ (hbound n _ (hsample n))) hb
      (ae_of_all _ fun p => by
        have he := (continuous_eNorm.tendsto (0 : ℝ)).comp (hpoint p)
        simpa only [Function.comp_def, eNorm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)] using
          ((ENNReal.continuous_pow 2).tendsto ‖(0 : ℝ)‖ₑ).comp he)
    simpa only [lintegral_zero] using h
  have hnorm : Tendsto (fun n => eLpNorm (G n (sample n)) 2 volume) atTop (𝓝 0) := by
    have h := (ENNReal.continuous_rpow_const (y := (2 : ℝ)⁻¹)).tendsto 0 |>.comp hint
    simpa [Function.comp_def, eLpNorm_eq_eLpNorm' (by norm_num : (2 : ℝ≥0∞) ≠ 0)
      (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) (hG _ _ (hsample _)).aestronglyMeasurable,
      eLpNorm', ENNReal.zero_rpow_of_pos] using h
  have hsmall := hnorm.eventually_lt_const (ENNReal.ofReal_pos.mpr hε)
  obtain ⟨n, hgood, hlarge⟩ := (hbad.and_eventually hsmall).exists
  change Bad n at hgood
  have hselected := hgood.choose_spec.2
  rw [show hgood.choose = sample n by simp only [sample, dite_eq_left hgood]] at hselected
  exact (not_lt_of_ge hlarge.le) hselected

#print axioms zsk_uniform_eLpNorm

end RieszChaos.ProofsB
