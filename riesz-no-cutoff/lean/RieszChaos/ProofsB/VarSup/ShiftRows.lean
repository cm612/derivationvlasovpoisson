module

public import RieszChaos.ProofsB.VarSup.LossShells
public import RieszChaos.ProofsB.VarSup.LossRows
public import RieszChaos.ProofsB.VarSup.LossExpansion

@[expose] public section

namespace RieszChaos.ProofsB

open MeasureTheory Set
open scoped ENNReal

/-- Translation from elapsed time to the original time coordinate. -/
theorem varSup_shift_lintegral {s T : ℝ} (hs : 0 ≤ s) (F : ℝ → ℝ≥0∞) :
    (∫⁻ u in Icc 0 (T - s), F (s + u)) ≤ ∫⁻ r in Icc 0 T, F r := by
  let e : ℝ ≃ᵐ ℝ := MeasurableEquiv.addLeft s
  have hp : e ⁻¹' Icc s T = Icc 0 (T - s) := by
    ext u
    change (s ≤ s + u ∧ s + u ≤ T) ↔ (0 ≤ u ∧ u ≤ T - s)
    constructor <;> rintro ⟨h₁, h₂⟩ <;> exact ⟨by linarith, by linarith⟩
  have he : MeasurePreserving e (volume : Measure ℝ) volume :=
    measurePreserving_add_left volume s
  have hm := he.restrict_preimage (measurableSet_Icc (a := s) (b := T))
  rw [hp] at hm
  have hEq : (∫⁻ u in Icc 0 (T - s), F (s + u)) = ∫⁻ r in Icc s T, F r :=
    (hm.lintegral_map_equiv F e).symm
  rw [hEq]
  apply lintegral_mono' (Measure.restrict_mono_set _ _)
  · exact le_rfl
  · exact fun _ hr => ⟨hs.trans hr.1, hr.2⟩

/-- Uniform Schur and time-integrated square estimates on a translated interval. -/
theorem varSup_shift_rows
    {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hf : BaseProfile α T f) (ha : 1 < α ∧ α < 2) (D : LinearisedData α T f)
    {s : ℝ} (hs : s ∈ Icc 0 T) :
    let μ := vlasovMeasure f 0
    let K := fun u => varSupGenerator α T f D.Φ (s + u)
    ∃ C R : ℝ≥0∞, C < ⊤ ∧ R < ⊤ ∧
      (∀ u ∈ Icc 0 (T - s), VarSupUniform μ (K u) R) ∧
      (∀ x, (∫⁻ y, (∫⁻ u in Icc 0 (T - s), ‖K u x y‖ₑ)^2 ∂μ) ≤ C) ∧
      (∀ z, (∫⁻ y, (∫⁻ u in Icc 0 (T - s), ‖K u y z‖ₑ)^2 ∂μ) ≤ C) := by
  dsimp only
  obtain ⟨C₀, hC₀, hshell⟩ := varSup_loss_shells hf D.frame ha
  obtain ⟨C, hC, hrow, hcol⟩ := varSup_loss_rows hf (Φ := D.Φ) hC₀ hshell
  have hα : IsRieszExponent α := ⟨ha.1, ha.2.trans (by norm_num)⟩
  obtain ⟨R, hR, huniform⟩ := varSup_loss_uniform hf hα D
  refine ⟨C, R, hC, hR, ?_, ?_, ?_⟩
  · intro u hu
    have ht : s + u ∈ profileTimeInterval T :=
      ⟨add_nonneg hs.1 hu.1, by linarith [hu.2]⟩
    exact (huniform (s + u) ht).2.1
  · intro x
    exact (lintegral_mono fun y => pow_le_pow_left
      (varSup_shift_lintegral (T := T) hs.1
        (fun r => ‖varSupGenerator α T f D.Φ r x y‖ₑ)) 2).trans (hrow x)
  · intro z
    exact (lintegral_mono fun y => pow_le_pow_left
      (varSup_shift_lintegral (T := T) hs.1
        (fun r => ‖varSupGenerator α T f D.Φ r y z‖ₑ)) 2).trans (hcol z)

end RieszChaos.ProofsB
