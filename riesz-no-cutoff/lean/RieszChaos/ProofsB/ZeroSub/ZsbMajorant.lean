module

public import RieszChaos.ProofsB.ZeroSub.ZsbDefs
public import RieszChaos.ProofsB.Zero.ZmoInt

/-! # A single integrable majorant for the squared lifts at all row sizes -/
@[expose] public section

open MeasureTheory Filter
open scoped ENNReal

namespace RieszChaos.ProofsB

theorem zsb_lift_majorant {α T : ℝ} {f : ℝ → Phase → ℝ} {F : ℕ → ℝ → Phase → ℝ}
    {E : ℝ → Pos → Pos} (H : ZsbFamily α T f F E) :
    ∃ B : Phase × Phase → ℝ,
      (∀ n : ℕ, 1 ≤ n → ∀ p : Phase × Phase, F n 0 p.1 * F n 0 p.2 ≤ B p) ∧
      (∫⁻ p, (ENNReal.ofReal (B p ^ ((1:ℝ)/2 - 2 * (1/8)))) ^ 2 ∂volume) ≠ ⊤ := by
  obtain ⟨A,hA,h⟩ := H.decay 28
  let M := fun z : Phase => max A 1 * (1 + ‖z‖) ^ (-(14:ℝ))
  let D := fun p : Phase × Phase => M p.1 * M p.2
  have hp : ∀ p, 0 ≤ D p := by
    intro p
    have hm : ∀ z, 0 ≤ M z := fun z => by unfold M; positivity
    exact mul_nonneg (hm _) (hm _)
  have hi : Integrable M := (Zmo.zmo_integrable_pow (r := 14) (by norm_num)).const_mul _
  have hj : Integrable D := by
    rw [Measure.volume_eq_prod]
    exact hi.mul_prod hi
  refine ⟨fun p => D p ^ 2, ?_, ?_⟩
  · intro n hn p
    have h0 : (0 : ℝ) ∈ profileTimeInterval T := ⟨le_rfl, by linarith [H.hT]⟩
    have hpos := (H.trans n hn).positive 0 h0
    have hb (z : Phase) : Real.sqrt (F n 0 z) ≤ M z := by
      rw [Real.sqrt_eq_rpow, show (1:ℝ) / 2 = 1 - 1/2 by norm_num]
      exact Zmo.zmo_majorant hA hpos (h n hn 0 h0) (by norm_num) le_rfl z
    have hd : Real.sqrt (F n 0 p.1 * F n 0 p.2) ≤ D p := by
      rw [Real.sqrt_mul (hpos _).le]
      exact mul_le_mul (hb _) (hb _) (Real.sqrt_nonneg _) ((Real.sqrt_nonneg _).trans (hb _))
    exact (Real.sqrt_le_iff.mp hd).2
  · have he : (fun p => ENNReal.ofReal ((D p ^ 2) ^ ((1:ℝ)/2 - 2 * (1/8))) ^ 2) =
        fun p => ENNReal.ofReal (D p) := by
      funext p
      rw [← ENNReal.ofReal_pow (by positivity), ← Real.rpow_mul_natCast (by positivity),
        ← Real.rpow_natCast_mul (hp p)]
      norm_num
    rw [he, ← ofReal_integral_eq_lintegral_ofReal hj (Eventually.of_forall hp)]
    exact ENNReal.ofReal_ne_top

#print axioms zsb_lift_majorant

end RieszChaos.ProofsB
