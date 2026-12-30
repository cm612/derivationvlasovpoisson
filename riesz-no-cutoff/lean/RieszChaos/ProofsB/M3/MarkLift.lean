module

public import RieszChaos.ProofsB.M3.MarkHyp
public import RieszChaos.ProofsB.M3.MarkActualMeasurable
public import RieszChaos.ProofsB.M3.MomentTransfer

@[expose] public section

namespace RieszChaos.ProofsB
set_option synthInstance.maxSize 256
set_option maxSynthPendingDepth 8

open MeasureTheory
open scoped ContDiff

set_option maxHeartbeats 460000 in
/-- Transfer the envelope estimates to a marked covector or its Riesz
representative and their first two derivatives. -/
theorem mthree_mark_lift_conditional
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace F]
    [BorelSpace F] [SecondCountableTopology F]
    {p : Phase → Phase → ℝ} {E : Phase → Phase → ℝ} {μ : Measure Phase}
    {α Q : ℝ} {a : MidScales} {N : ℕ}
    (hjets : mthree_primitive_jets p E (2 * (a.h N / a.r N)))
    (hrows : mthree_moment_bounds μ α E a N Q)
    (hQ : 0 ≤ Q) (hr : 0 < a.r N) (hh : 0 ≤ a.h N)
    (R : (Pos →L[ℝ] ℝ) →L[ℝ] F) (hR : ‖R‖ ≤ 1) (sourceJ : Bool) :
    let g := fun i j => R (midMarkedGradient p sourceJ i j)
    let H := fun (i j : Phase) => fderiv ℝ (fun v : Pos => g (i.1,v) j) i.2
    let M := fun (i j : Phase) => fderiv ℝ (fderiv ℝ (fun v : Pos => g (i.1,v) j)) i.2
    (∀ x j, ContDiff ℝ 2 (fun v => g (x,v) j)) ∧
    Measurable (Function.uncurry g) ∧ Measurable (Function.uncurry H) ∧
    Measurable (Function.uncurry M) ∧
    (∃ B D : ℝ, 0 ≤ B ∧ 0 ≤ D ∧ (∀ i j, ‖g i j‖ ≤ B) ∧
      (∀ i j, ‖H i j‖ ≤ B) ∧ ∀ i j, ‖M i j‖ ≤ D) ∧
    mthree_moment_jets μ α (fun i j => ‖g i j‖) (fun i j => ‖H i j‖)
      (fun i j => ‖M i j‖) a N (4 * Q) := by
  let g := fun i j => R (midMarkedGradient p sourceJ i j)
  let H := fun (i j : Phase) => fderiv ℝ (fun v : Pos => g (i.1,v) j) i.2
  let M := fun (i j : Phase) => fderiv ℝ (fderiv ℝ (fun v : Pos => g (i.1,v) j)) i.2
  obtain ⟨hm, ⟨B, hB, hBp⟩, hp⟩ := hjets
  have hgC (x : Pos) (j : Phase) : ContDiff ℝ 2 (fun v => g (x,v) j) :=
    (mthree_marked_velocity_mapped_jets R hR (hp x j.1).1 sourceJ j.2).1
  have hcov := (mthree_marked_measurable hm (fun x y => (hp x y).1) sourceJ).1
  have hgm : Measurable (Function.uncurry g) := R.continuous.measurable.comp hcov
  have hHm : Measurable (Function.uncurry H) :=
    mthree_measurable_first_velocity hgm (fun x j => (hgC x j).differentiable (by norm_num))
  have hMm : Measurable (Function.uncurry M) :=
    mthree_measurable_first_velocity hHm (fun x j =>
      ((hgC x j).fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero)
  let A := 2 * (a.h N / a.r N)
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hpt (i j : Phase) : ‖g i j‖ ≤ E i j ∧
      ‖H i j‖ ≤ A * E i j ∧ ‖M i j‖ ≤ A ^ 2 * E i j := by
    have h := (mthree_marked_velocity_mapped_jets R hR (hp i.1 j.1).1 sourceJ j.2).2 i.2
    exact ⟨h.1.trans (by simpa using (hp i.1 j.1).2 i.2 j.2 0 (by decide)),
      h.2.1.trans (by simpa using (hp i.1 j.1).2 i.2 j.2 1 (by decide)),
      h.2.2.trans ((hp i.1 j.1).2 i.2 j.2 2 le_rfl)⟩
  refine ⟨hgC, hgm, hHm, hMm, ?_, ?_⟩
  · refine ⟨B + A * B, A ^ 2 * B, by positivity, by positivity, ?_, ?_, ?_⟩
    · exact fun i j => ((hpt i j).1.trans (hBp i j).2).trans (le_add_of_nonneg_right (by positivity))
    · exact fun i j => ((hpt i j).2.1.trans (mul_le_mul_of_nonneg_left (hBp i j).2 hA)).trans
        (le_add_of_nonneg_left hB)
    · exact fun i j => (hpt i j).2.2.trans (mul_le_mul_of_nonneg_left (hBp i j).2 (sq_nonneg A))
  · exact mthree_moment_transfer hrows hQ hr hh hgm.norm hHm.norm hMm.norm
      (fun i j => norm_nonneg (g i j)) (fun i j => norm_nonneg (H i j)) (fun i j => norm_nonneg (M i j))
      (fun i j => (hpt i j).1) (fun i j => (hpt i j).2.1) (fun i j => (hpt i j).2.2)

end RieszChaos.ProofsB
