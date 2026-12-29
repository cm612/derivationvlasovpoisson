module

public import RieszChaos.Main.CentredSigma

/-! # Constant functions and the covariance on a shifted interval -/

@[expose] public section
namespace RieszChaos.ProofsB

open MeasureTheory
open scoped InnerProduct

/-- The action on constants and the average at time zero propagate to
any pair of times by the two-parameter composition rule. -/
theorem varSup_shift_fixes {α T : ℝ} {f : ℝ → Phase → ℝ}
    (D : LinearisedData α T f) {s t : ℝ}
    (hs : s ∈ profileTimeInterval T) (ht : t ∈ profileTimeInterval T) :
    letI := D.finiteMeasure
    FixesConstants (D.Ufam t s * (D.Ufam t s)†) := by
  let _ := D.finiteMeasure
  have h0 : (0:ℝ) ∈ profileTimeInterval T := ⟨le_rfl,hs.1.trans hs.2⟩
  have hu : FixesConstants (D.Ufam t s) := by
    intro c
    have he := D.propagator.composition t ht s hs 0 h0
    have h := congrArg (fun A : Lp ℝ 2 (vlasovMeasure f 0) →L[ℝ] Lp ℝ 2 (vlasovMeasure f 0) =>
      A (Lp.const 2 (vlasovMeasure f 0) c)) he
    simpa only [ContinuousLinearMap.comp_apply, D.fixesConstants s hs c,
      D.fixesConstants t ht c] using h
  have hp : PreservesAverage (D.Ufam t s) := by
    intro x
    have hx : D.Ufam s 0 (D.Ufam 0 s x) = x := by
      rw [← ContinuousLinearMap.comp_apply, D.propagator.inverse_left h0 hs]
      rfl
    calc
      _ = integralCLM₂ (vlasovMeasure f 0) (D.Ufam t 0 (D.Ufam 0 s x)) := by
        rw [← D.propagator.composition t ht s hs 0 h0, ContinuousLinearMap.comp_apply, hx]
      _ = integralCLM₂ (vlasovMeasure f 0) (D.Ufam 0 s x) :=
        D.preserves_average t ht _
      _ = _ := by
        simpa only [hx] using (D.preserves_average s hs (D.Ufam 0 s x)).symm
  have hv := fixesConstants_adjoint_of_preservesAverage hp
  intro c
  change D.Ufam t s (((D.Ufam t s)†) (Lp.const 2 (vlasovMeasure f 0) c)) = _
  rw [hv c,hu c]

end RieszChaos.ProofsB
