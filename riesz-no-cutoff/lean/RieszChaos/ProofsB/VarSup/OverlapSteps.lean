module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic

@[expose] public section

open MeasureTheory

namespace RieszChaos.ProofsB

/-- The two endpoint corrections and the change between corrected weights
control the mean absolute change of the uncorrected weights. -/
theorem varSup_overlap_steps {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (s t u v : Ω → ℝ) {A B : ℝ}
    (hs : Integrable (fun z => u z - s z) μ ∧ (∫ z, |u z - s z| ∂μ) ≤ A)
    (ht : Integrable (fun z => v z - t z) μ ∧ (∫ z, |v z - t z| ∂μ) ≤ A)
    (h : Integrable (fun z => v z - u z) μ ∧ (∫ z, |v z - u z| ∂μ) ≤ B) :
    (∫ z, |t z - s z| ∂μ) ≤ 2*A + B := by
  have hdecomp (z : Ω) : t z - s z = (u z - s z) + (v z - u z) - (v z - t z) := by
    ring
  have hi : Integrable (fun z => |t z - s z|) μ := by
    have h₀ : Integrable (fun z => |(u z - s z) + (v z - u z) - (v z - t z)|) μ :=
      ((hs.1.add h.1).sub ht.1).abs
    simpa only [← hdecomp] using h₀
  have hj := (hs.1.abs.add h.1.abs).add ht.1.abs
  calc
    (∫ z, |t z - s z| ∂μ) ≤ ∫ z, |u z - s z| + |v z - u z| + |v z - t z| ∂μ := by
      apply integral_mono hi hj
      intro z
      change |t z - s z| ≤ |u z - s z| + |v z - u z| + |v z - t z|
      rw [hdecomp z, sub_eq_add_neg]
      have h₁ := abs_add_le ((u z - s z) + (v z - u z)) (-(v z - t z))
      rw [abs_neg] at h₁
      exact h₁.trans (add_le_add (abs_add_le (u z - s z) (v z - u z)) le_rfl)
    _ = (∫ z, |u z - s z| ∂μ) + (∫ z, |v z - u z| ∂μ) + (∫ z, |v z - t z| ∂μ) := by
      exact (integral_add (hs.1.abs.add h.1.abs) ht.1.abs).trans
        (congrArg (fun x => x + ∫ z, |v z - t z| ∂μ) (integral_add hs.1.abs h.1.abs))
    _ ≤ 2*A + B := by linarith [hs.2, ht.2, h.2]

end RieszChaos.ProofsB
