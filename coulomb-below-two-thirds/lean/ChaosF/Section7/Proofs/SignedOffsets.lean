module

public import ChaosF.Section7.Proofs.PairSlices
public import ChaosF.Section6.Proofs.FrozenOffsets
public import ChaosF.Section7.SignedDefs

@[expose] public section

namespace ChaosF.S7

open MeasureTheory Set S6
open scoped ENNReal

/-- Identifies the unclipped pairing with the frozen variables on the full
unit-ball support of the offset law. -/
theorem paired_glue_eq {N n : ℕ} (M : Fin n → Fin N × Fin N)
    (z : Fin N → Pos) (hz : ∀ i, ‖z i‖ ≤ 1) :
    glue M z (fun e => (z (M e).1,z (M e).2)) = z := by
  classical
  funext l
  unfold glue
  split_ifs with h₁ h₂
  · rw [clip,if_pos (hz _)]
    exact congrArg z h₁.choose_spec.symm
  · rw [clip,if_pos (hz _)]
    exact congrArg z h₂.choose_spec.symm
  · rw [clip,if_pos (hz _)]

theorem frozen_singleton_eq {N n : ℕ} (M : Fin n → Fin N × Fin N)
    (e : Fin n) (z : Fin N → Pos) : freeze M {e} e z = z := by
  classical
  funext l
  simp [freeze]

/-- Each paired-coordinate configuration is represented by `glue` after
clipping; on the product of unit balls the clipping is the identity. -/
theorem pairSlice_glue {N n : ℕ} (M : Fin n → Fin N × Fin N)
    (f : Fin n ⊕ Fin n ↪ Fin N)
    (hf : ∀ e, f (.inl e) = (M e).1 ∧ f (.inr e) = (M e).2)
    [DecidablePred (· ∈ range f)] (ω : Fin n → Pos × Pos)
    (y : {i : Fin N // i ∉ range f} → Pos) :
    let ξ := fun i => if h : i ∉ range f then y ⟨i,h⟩ else 0
    glue M ξ ω = fun i => clip (pairSliceEquiv f (ω,y) i) := by
  classical
  dsimp only
  funext l
  unfold glue
  split_ifs with h₁ h₂
  · have h := congrArg (pairSliceEquiv f (ω,y)) (h₁.choose_spec.trans (hf h₁.choose).1.symm)
    rw [pairSliceEquiv_apply_pair] at h
    exact congrArg clip h.symm
  · have h := congrArg (pairSliceEquiv f (ω,y)) (h₂.choose_spec.trans (hf h₂.choose).2.symm)
    rw [pairSliceEquiv_apply_pair] at h
    exact congrArg clip h.symm
  · have hi : l ∉ range f := by
      rintro ⟨j,hj⟩
      cases j with
      | inl e => exact h₁ ⟨e,hj.symm.trans (hf e).1⟩
      | inr e => exact h₂ ⟨e,hj.symm.trans (hf e).2⟩
    dsimp only
    rw [dif_pos hi,pairSliceEquiv_apply_other f ω y l hi]

theorem offset_unit_ball_ae {N : ℕ} (F : Pred) (s : ℝ) (Z : Config N)
    (h : ∀ i, F.offLaw N s (Z i) {x | 1 < ‖x‖} = 0)
    [∀ i, IsProbabilityMeasure (F.offLaw N s (Z i))] :
    ∀ᵐ ξ ∂(Measure.pi fun i => F.offLaw N s (Z i)), ∀ i, ‖ξ i‖ ≤ 1 := by
  rw [ae_all_iff]
  intro i
  have hi : ∀ᵐ x ∂(F.offLaw N s (Z i)), ‖x‖ ≤ 1 :=
    ae_iff.mpr (by simpa only [not_le] using h i)
  exact (measurePreserving_eval (fun j => F.offLaw N s (Z j)) i).quasiMeasurePreserving.ae hi

end ChaosF.S7
