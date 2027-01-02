module

public import VPFPChaos.Tracking.H4.Close.Defs

/-!
# The velocity gradient of a test function in one label

For a smooth `ψ` with compact support on `Fin k → Phase` and a label `i`, the map
`z ↦ ∇_{v_i} ψ(z)`, that is `gradient (fun v ↦ ψ (update z i (x_i, v))) v_i`, is continuous with compact
support. It equals `(fderiv ψ z) ∘ slot_i` with `slot_i w = (0, w)` placed in the `i`-th slot.

Main declarations: `trkH4d_gradTest`.
-/

@[expose] public section

namespace VPFPChaos.Tracking.H4.Close

open CoulombCutoff MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

/-- The embedding of a velocity increment into the `i`-th slot of a configuration. -/
noncomputable def trkH4d_slot {k : ℕ} (i : Fin k) : Pos →L[ℝ] (Fin k → Phase) :=
  (ContinuousLinearMap.single ℝ (fun _ : Fin k => Phase) i).comp (ContinuousLinearMap.inr ℝ Pos Pos)

lemma trkH4d_update_eq {k : ℕ} (z : Fin k → Phase) (i : Fin k) (v : Pos) :
    Function.update z i ((z i).1, v) = z + trkH4d_slot i (v - (z i).2) := by
  funext j
  by_cases hj : j = i
  · subst hj
    simp [trkH4d_slot, Prod.ext_iff]
  · simp [trkH4d_slot, hj]

lemma trkH4d_fderiv_slot {k : ℕ} (i : Fin k) (ψ : (Fin k → Phase) → ℝ) (hψ : Differentiable ℝ ψ)
    (z : Fin k → Phase) :
    fderiv ℝ (fun v : Pos => ψ (Function.update z i ((z i).1, v))) (z i).2
      = (fderiv ℝ ψ z).comp (trkH4d_slot i) := by
  have h1 : HasFDerivAt (fun v : Pos => v - (z i).2) (ContinuousLinearMap.id ℝ Pos) (z i).2 :=
    (hasFDerivAt_id _).sub_const _
  have h2 := ((trkH4d_slot i).hasFDerivAt.comp (z i).2 h1).const_add z
  have hfun : (fun v : Pos => Function.update z i ((z i).1, v))
      = fun v : Pos => z + trkH4d_slot i (v - (z i).2) := funext fun v => trkH4d_update_eq z i v
  have h3 : HasFDerivAt (fun v : Pos => Function.update z i ((z i).1, v)) (trkH4d_slot i) (z i).2 := by
    rw [hfun]
    simpa using h2
  have hpt : Function.update z i ((z i).1, (z i).2) = z := by
    rw [Prod.mk.eta, Function.update_eq_self]
  have h4 : HasFDerivAt ψ (fderiv ℝ ψ z) (Function.update z i ((z i).1, (z i).2)) := by
    rw [hpt]
    exact (hψ z).hasFDerivAt
  exact (h4.comp (z i).2 h3).fderiv

/-- **(Grad)** The velocity gradient of a test function in one label is continuous with compact support. -/
theorem trkH4d_gradTest {k : ℕ} (i : Fin k) (ψ : (Fin k → Phase) → ℝ)
    (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hψc : HasCompactSupport ψ) :
    Continuous (fun z : Fin k → Phase => gradient (fun v => ψ (Function.update z i ((z i).1, v)))
      (z i).2) ∧
    HasCompactSupport (fun z : Fin k → Phase => gradient (fun v => ψ (Function.update z i ((z i).1, v)))
      (z i).2) := by
  have hd : Differentiable ℝ ψ := ContDiff.differentiable (𝕜 := ℝ) hψ (by simp)
  have hform : (fun z : Fin k → Phase => gradient (fun v => ψ (Function.update z i ((z i).1, v)))
      (z i).2) = fun z => (InnerProductSpace.toDual ℝ Pos).symm ((fderiv ℝ ψ z).comp (trkH4d_slot i)) := by
    funext z
    unfold gradient
    rw [trkH4d_fderiv_slot i ψ hd z]
  rw [hform]
  have hcont : Continuous (fun z => fderiv ℝ ψ z) :=
    ContDiff.continuous_fderiv (𝕜 := ℝ) hψ (by simp)
  constructor
  · exact (InnerProductSpace.toDual ℝ Pos).symm.continuous.comp (hcont.clm_comp continuous_const)
  · have hsupp : HasCompactSupport (fun z => fderiv ℝ ψ z) := HasCompactSupport.fderiv (𝕜 := ℝ) hψc
    exact hsupp.comp_left (g := fun A : (Fin k → Phase) →L[ℝ] ℝ =>
      (InnerProductSpace.toDual ℝ Pos).symm (A.comp (trkH4d_slot i))) (by simp)

end VPFPChaos.Tracking.H4.Close
