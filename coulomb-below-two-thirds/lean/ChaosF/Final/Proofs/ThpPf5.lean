module

public import ChaosF.Final.Proofs.ThpPf4
public import CoulombCutoff.Infra.VP.Apriori.Energy
public import CoulombCutoff.Infra.Potential.SupBound
public import CoulombCutoff.Infra.Potential.LocalIntegrability
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

@[expose] public section

namespace CoulombCutoff.Thp

open MeasureTheory Set Filter Topology Metric
/-- Pfaffelmoser's increment estimate (M, assembly):
`|V(s₁) - V(s₁-Δ)| ≤ C₁ p² Δ + C₂ r Δ (1 + log(2P/p)) + 12K/r`. Hint: `norm_velocity_sub_le`,
`norm_selfField_le_split` at each `s` (integrability from `density_field_le`), integrate:
`setIntegral_pfSet₁_le` (`F = A`, mass) and `setIntegral_pfSet₂_le` (`le_exp_of_dispLe`) give
`Δ` times a constant, `integral_pfSet₃_le` gives `12 KE(s₁)/r ≤ 12K/r`. -/
theorem IsVPFlowOn.pfaffelmoser_increment {ω : ℝ} (hω : ω = 1 ∨ ω = -1) (c M B : ℝ) :
    ∃ C₁ C₂ : ℝ, 0 ≤ C₁ ∧ 0 ≤ C₂ ∧ ∀ (fin : Phase → ℝ) (f : ℝ → Phase → ℝ) (T₀ : ℝ)
      (G : ℝ → Pos → Pos) (φ : ℝ → ℝ → Phase → Phase), TheTail c M B fin →
      IsVPFlowOn ω f fin T₀ G φ → ∀ t P K Eb p r Δ s₁ : ℝ, t ≤ T₀ → 1 ≤ P → DispLe φ t P →
      (∀ s ∈ Icc 0 t, kineticEnergy f s ≤ K) →
      (∀ s ∈ Icc 0 t, ∀ x, ‖selfField ω f s x‖ ≤ Eb) → 0 < p → p ≤ 2 * P → 0 < r → 0 ≤ Δ →
      Δ * Eb ≤ p / 8 → s₁ ∈ Icc Δ t → ∀ z : Phase,
        ‖z.2 - (φ (s₁ - Δ) s₁ z).2‖ ≤
          C₁ * p ^ 2 * Δ + C₂ * r * Δ * (1 + Real.log (2 * P / p)) + 12 * K / r := by
  by_cases hc : 0 < c
  swap
  · exact ⟨0, 0, le_rfl, le_rfl, fun fin f T₀ G φ h => absurd h.c_pos hc⟩
  obtain ⟨A, hA0, hA⟩ := TheTail.exists_le_exp c M B
  obtain ⟨C₂', hC₂', hC₂⟩ := setIntegral_pfSet₂_le hc
  refine ⟨1 + 110 * A, C₂' * A, by positivity, by positivity,
    fun fin f T₀ G φ hfin hfl t P K Eb p r Δ s₁ ht hP hdisp hK hEb hp hpP hr hΔ hΔE hs₁ z => ?_⟩
  have hs₁T : s₁ ≤ T₀ := hs₁.2.trans ht
  have hs₁0 : 0 ≤ s₁ - Δ := sub_nonneg.2 hs₁.1
  have hle : s₁ - Δ ≤ s₁ := by linarith
  have hvel := hfl.norm_velocity_sub_le hΔ hs₁0 hs₁T z
  -- the density bound on `[0, t]`
  obtain ⟨C₀, hC₀, hdens⟩ := IsVPFlowOn.density_field_le hω c M B
  have hρ := fun s (hs : s ∈ Icc 0 t) => hdens fin f T₀ G φ hfin hfl t P ht hP hdisp s hs
  have htail := hfl.le_exp_of_dispLe hA0.le (hA fin hfin) hc.le ht hdisp
  -- pointwise bound at each time
  have hpt : ∀ s ∈ Icc (s₁ - Δ) s₁, ‖selfField ω f s (φ s s₁ z).1‖ ≤
      ((1 + 110 * A) * p ^ 2 + C₂' * A * r * (1 + Real.log (2 * P / p))) +
      ∫ ζ in pfSet₃ p r (φ s s₁ z).1 (φ s s₁ z).2, f s ζ * ‖(φ s s₁ z).1 - ζ.1‖ ^ (-(2 : ℝ)) := by
    intro s hs
    have hst : s ∈ Icc 0 t := ⟨by linarith [hs.1], hs.2.trans hs₁.2⟩
    have hsT : s ∈ Icc 0 T₀ := ⟨hst.1, hst.2.trans ht⟩
    obtain ⟨hf0, hfi, -, -, -⟩ := hfl.mass hfin hsT
    have hint := integrable_mul_inv_sq hf0 hfi (R := C₀ * P ^ 3)
      (fun y => (hρ s hst y).1) (φ s s₁ z).1
    have hsplit := norm_selfField_le_split hω f s hf0 hfi p r (φ s s₁ z).1 (φ s s₁ z).2 hint
    have h1 := setIntegral_pfSet₁_le (F := A) hA0.le hp (g := f s) hf0
      (fun ζ => (htail s hst ζ).trans (by
        calc A * Real.exp (-(c * max 0 (‖ζ.2‖ - P))) ≤ A * 1 := by
              gcongr
              rw [Real.exp_le_one_iff]
              have := hc.le
              have : 0 ≤ c * max 0 (‖ζ.2‖ - P) := mul_nonneg this (le_max_left _ _)
              linarith
          _ = A := mul_one A)) hfi (hfl.integral_eq_one hfin hsT).le (φ s s₁ z).1 (φ s s₁ z).2
    have h2 := hC₂ A P p r (f s) hA0.le hP hp hpP hr hf0 (htail s hst) (φ s s₁ z).1 (φ s s₁ z).2
    have : C₂' * A * r * (1 + Real.log (2 * P / p)) =
        C₂' * A * r * (1 + Real.log (2 * P / p)) := rfl
    linarith
  have hEint : IntervalIntegrable (fun s => ‖selfField ω f s (φ s s₁ z).1‖) volume (s₁ - Δ) s₁ := by
    have hcont : Continuous (fun s => ‖G s (φ s s₁ z).1‖) := by
      have h1 : Continuous (fun s : ℝ => (φ s s₁ z)) :=
        hfl.continuous.comp (by fun_prop : Continuous fun s : ℝ => (s, s₁, z))
      exact (hfl.field_continuous.comp
        (by fun_prop : Continuous fun s : ℝ => (s, (φ s s₁ z).1))).norm
    refine (hcont.continuousOn (s := Set.uIcc (s₁ - Δ) s₁)).congr (fun s hs => ?_)
      |>.intervalIntegrable
    rw [Set.uIcc_of_le hle] at hs
    rw [hfl.field_eq s ⟨by linarith [hs.1], by linarith [hs.2]⟩]
  refine hvel.trans ?_
  have hlog : 0 ≤ Real.log (2 * P / p) := Real.log_nonneg (by rw [le_div_iff₀ hp]; linarith)
  set c₀ : ℝ := (1 + 110 * A) * p ^ 2 + C₂' * A * r * (1 + Real.log (2 * P / p)) with hc₀def
  have hc₀ : 0 ≤ c₀ := by positivity
  have hKE0 : kineticEnergy f s₁ ≤ K := hK s₁ ⟨by linarith [hs₁.1], hs₁.2⟩
  have hKnn : 0 ≤ K := by
    refine le_trans ?_ hKE0
    unfold kineticEnergy
    exact integral_nonneg fun w => mul_nonneg (sq_nonneg _)
      ((hfl.mass hfin ⟨by linarith [hs₁.1], hs₁.2.trans ht⟩).1 w)
  have hmain : ∀ s ∈ Ioc (s₁ - Δ) s₁, ENNReal.ofReal ‖selfField ω f s (φ s s₁ z).1‖ ≤
      ENNReal.ofReal c₀ + ∫⁻ ζ in pfSet₃ p r (φ s s₁ z).1 (φ s s₁ z).2,
        ENNReal.ofReal (f s ζ * ‖(φ s s₁ z).1 - ζ.1‖ ^ (-(2 : ℝ))) := by
    intro s hs
    have hs' : s ∈ Icc (s₁ - Δ) s₁ := ⟨hs.1.le, hs.2⟩
    have hst : s ∈ Icc 0 t := ⟨by linarith [hs.1, hs₁.1], hs.2.trans hs₁.2⟩
    have hsT : s ∈ Icc 0 T₀ := ⟨hst.1, hst.2.trans ht⟩
    have hI0 : 0 ≤ ∫ ζ in pfSet₃ p r (φ s s₁ z).1 (φ s s₁ z).2,
        f s ζ * ‖(φ s s₁ z).1 - ζ.1‖ ^ (-(2 : ℝ)) :=
      setIntegral_nonneg (measurableSet_pfSet₃ _ _ _ _) fun ζ _ =>
        mul_nonneg ((hfl.mass hfin hsT).1 ζ) (Real.rpow_nonneg (norm_nonneg _) _)
    refine (ENNReal.ofReal_le_ofReal (hpt s hs')).trans ?_
    rw [ENNReal.ofReal_add hc₀ hI0]
    gcongr
    exact ofReal_setIntegral_le_lintegral fun ζ =>
      mul_nonneg ((hfl.mass hfin hsT).1 ζ) (Real.rpow_nonneg (norm_nonneg _) _)
  have hl : ∫⁻ s in Ioc (s₁ - Δ) s₁, ENNReal.ofReal ‖selfField ω f s (φ s s₁ z).1‖ ≤
      ENNReal.ofReal (c₀ * Δ + 12 * K / r) := by
    calc ∫⁻ s in Ioc (s₁ - Δ) s₁, ENNReal.ofReal ‖selfField ω f s (φ s s₁ z).1‖
        ≤ ∫⁻ s in Ioc (s₁ - Δ) s₁, (ENNReal.ofReal c₀ + ∫⁻ ζ in pfSet₃ p r (φ s s₁ z).1
            (φ s s₁ z).2, ENNReal.ofReal (f s ζ * ‖(φ s s₁ z).1 - ζ.1‖ ^ (-(2 : ℝ)))) :=
          lintegral_mono_ae (ae_restrict_of_forall_mem measurableSet_Ioc hmain)
      _ = ENNReal.ofReal c₀ * ENNReal.ofReal Δ + ∫⁻ s in Ioc (s₁ - Δ) s₁, ∫⁻ ζ in
            pfSet₃ p r (φ s s₁ z).1 (φ s s₁ z).2,
            ENNReal.ofReal (f s ζ * ‖(φ s s₁ z).1 - ζ.1‖ ^ (-(2 : ℝ))) := by
          rw [lintegral_add_left measurable_const, setLIntegral_const, Real.volume_Ioc,
            show s₁ - (s₁ - Δ) = Δ by ring]
      _ ≤ ENNReal.ofReal c₀ * ENNReal.ofReal Δ + ENNReal.ofReal (12 * K / r) := by
          gcongr
          refine (hfl.lintegral_pfSet₃_le hfin ht hEb hp hr hΔ hΔE hs₁ z).trans ?_
          exact ENNReal.ofReal_le_ofReal (by gcongr)
      _ = _ := by
          rw [← ENNReal.ofReal_mul hc₀, ← ENNReal.ofReal_add (mul_nonneg hc₀ hΔ) (by positivity)]
  have hmeasE : AEStronglyMeasurable (fun s => ‖selfField ω f s (φ s s₁ z).1‖)
      (volume.restrict (Ioc (s₁ - Δ) s₁)) :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hle).1 hEint).aestronglyMeasurable
  rw [intervalIntegral.integral_of_le hle,
    integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun s => norm_nonneg _) hmeasE]
  refine (ENNReal.toReal_le_of_le_ofReal (by positivity) hl).trans (le_of_eq ?_)
  rw [hc₀def]; ring


end CoulombCutoff.Thp
