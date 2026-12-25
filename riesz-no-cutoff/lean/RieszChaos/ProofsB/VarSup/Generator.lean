module

public import RieszChaos.ProofsB.VarSup.Physical

/-! # The time-integrable majorant for the pulled-back generator -/

@[expose] public section
namespace RieszChaos.ProofsB

open scoped ENNReal

theorem varSup_generator_bound {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hf : BaseProfile α T f) (Φ : ℝ → ℝ → Phase → Phase) :
    ∃ D : ℝ≥0∞, D < ⊤ ∧ ∀ s ∈ profileTimeInterval T, ∀ x y : Phase,
      ENNReal.ofReal |pulledBackKernel α f Φ s x y| ≤ D * varSupFrameKernel α T Φ s x y := by
  obtain ⟨E, hE, hfield⟩ := hf.field_boundedLipschitz.bounded
  obtain ⟨S, hS, hscore⟩ := hf.score_boundedLipschitz.bounded
  let D := S*(1+E)
  have hD : 0 ≤ D := mul_nonneg hS (by positivity)
  refine ⟨ENNReal.ofReal D, ENNReal.ofReal_lt_top, ?_⟩
  intro s hs x y
  let u := Φ s 0 x
  let v := Φ s 0 y
  let d := position u - position v
  let A := ‖d‖ ^ (-α)
  have hA : 0 ≤ A := Real.rpow_nonneg (norm_nonneg _) _
  have hK : ‖rieszKernel α d‖ ≤ A := by
    by_cases hd : d = 0
    · rw [hd, rieszKernel_zero, norm_zero]
      exact hA
    · exact (norm_rieszKernel α hd).le
  have habs : |pulledBackKernel α f Φ s x y| ≤ D*(1+A) := by
    calc
      _ ≤ ‖velocityScore f s u‖ * ‖rieszKernel α d - rieszField α f s (position u)‖ :=
        abs_real_inner_le_norm _ _
      _ ≤ S*(A+E) := mul_le_mul (hscore s hs u)
        ((norm_sub_le _ _).trans (add_le_add hK (hfield s hs u))) (norm_nonneg _) hS
      _ ≤ S*((1+E)*(1+A)) :=
        mul_le_mul_of_nonneg_left (by nlinarith [mul_nonneg hE hA]) hS
      _ = _ := by unfold D; rw [mul_assoc]
  apply (ENNReal.ofReal_le_ofReal habs).trans_eq
  rw [varSupFrameKernel_eq hs, ENNReal.ofReal_mul hD, ENNReal.ofReal_add zero_le_one hA,
    ENNReal.ofReal_one]
  rfl

end RieszChaos.ProofsB
