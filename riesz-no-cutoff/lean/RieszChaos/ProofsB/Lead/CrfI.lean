module

public import RieszChaos.ProofsB.Lead.CrfH

@[expose] public section
open MeasureTheory Set Filter Topology RieszChaos
open scoped ENNReal InnerProduct InnerProductSpace RealInnerProductSpace
namespace RieszChaos.ProofsB

/-- The free side: integrability, the value `2π I_r`, a uniform bound on `I_r`, and the
tail bound outside the good set, all with one constant. -/
theorem crs_free {T0 : ℝ} {f : ℝ → Phase → ℝ} (hb : SoftProfileCoulomb T0 f) (hT0 : 0 < T0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r ∈ softTimeInterval T0,
      Integrable (crsFree f r) ∧ ∫ p, crsFree f r p = 2 * Real.pi * landauCoefficient f r ∧
        landauCoefficient f r ≤ C ∧
        ∀ ρ : ℝ, 0 < ρ → ρ ≤ 1 → ∫ p in (crsGood ρ)ᶜ, |crsFree f r p| ≤ C * ρ := by
  obtain ⟨B, hB0, hBb⟩ := crf_score_bound hb
  obtain ⟨K, hK0, hKb⟩ := crf_hP hb
  refine ⟨192 * B ^ 2 * K, by positivity, fun r hr => ?_⟩
  have hPr : ∀ a b : ℝ, 0 < a → 0 < b → crfP f r {ω : CrsVar | ‖ω.2.2‖ ≤ a ∧
      ‖ω.2.2 + (ω.1.2 - ω.2.1)‖ ≤ b} ≤ ENNReal.ofReal (K * min (min (a ^ 3) (b ^ 3))
        (a ^ 3 * b ^ 3 / 1 ^ 3)) := hKb r hr
  have ht := crf_total (T0 := T0) hK0 hPr
  have hfin : ∫⁻ p, crfG p ∂(crfP f r) ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top ht
  have hint : Integrable (crsFree f r) := crf_integrable hb hB0 hBb hr hfin
  have hval := crf_free_value hint
  have hn := crf_total_real hb hB0 hBb hr hK0 hPr
  have hA : ∫ p, crsFree f r p ≤ ∫ p, ‖crsFree f r p‖ :=
    (le_abs_self _).trans (by rw [← Real.norm_eq_abs]; exact norm_integral_le_integral_norm _)
  have hBK : 0 ≤ B ^ 2 * K := by positivity
  refine ⟨hint, hval, ?_, ?_⟩
  · have h2 : 2 * Real.pi * landauCoefficient f r ≤ 60 * B ^ 2 * K := by
      nlinarith
    by_contra hcon
    push_neg at hcon
    have hL0 : 0 < landauCoefficient f r := by linarith
    have h3 : 3 * landauCoefficient f r < Real.pi * landauCoefficient f r :=
      mul_lt_mul_of_pos_right Real.pi_gt_three hL0
    nlinarith
  · intro ρ hρ _
    have ht2 := crf_tail_real hb hB0 hBb hr hK0 hPr hρ
    simp only [← Real.norm_eq_abs]
    have hρK : 0 ≤ B ^ 2 * K * ρ := by positivity
    nlinarith

end RieszChaos.ProofsB
