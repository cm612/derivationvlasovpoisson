module

public import ChaosF.Section7.Proofs.SignedIncrRestoreSplit
public import ChaosF.Section7.Proofs.SignedIncrRestoreLocalFTC

@[expose] public section
namespace ChaosF.S7
open Set MeasureTheory S6 ChaosF.Proofs
open scoped ENNReal RealInnerProductSpace

/-- The six spatial tests in a restoration error: two for changing the
weight, two for changing the shift, and two for changing the basepoint. -/
theorem signed_restore_point_envelope {F : Pred} {N : ℕ} {Bs : ℕ → ℝ}
    (hζ : Cutoff F.E.ζ) (hε : 0 < F.E.ε N) (hρ : F.E.ε N ≤ scRho N)
    (hsm : IsSmoothed Bs (F.E.K N) (scRho N) F.Kt)
    (x y q r v : Pos) (a b h V : ℝ) (hb : b ∈ Icc (0:ℝ) 1)
    (hw : |a-b| ≤ h) (hv : ‖v‖ ≤ V)
    (H₁ H₂ H₃ : Pos → ℝ) (h₁ : ∀ z, 0 ≤ H₁ z) (h₂ : ∀ z, 0 ≤ H₂ z)
    (h₃ : ∀ z, 0 ≤ H₃ z) (hH₃ : Measurable H₃)
    (B W l : ℝ) (hr : ‖r‖ ≤ B) (hW : 0 ≤ W) (hxy : ‖x-y‖ ≤ l)
    (hK₁ : ‖fineK F.E F.Kt N (x+q)-fineK F.E F.Kt N x‖ ≤ H₁ (x+q)+H₁ x)
    (hK₂ : ‖fineK F.E F.Kt N (x+q)-fineK F.E F.Kt N (x+r)‖ ≤ H₂ (x+q)+H₂ (x+r))
    (hK₃ : ∀ z z', ‖z-z'‖ ≤ l → B*‖fderiv ℝ (fineK F.E F.Kt N) z -
      fderiv ℝ (fineK F.E F.Kt N) z'‖ ≤ W*(H₃ z+H₃ z')) :
    let D := fineK F.E F.Kt N
    ENNReal.ofReal |a*inner ℝ (D (x+q)-D x) v-b*inner ℝ (D (y+r)-D y) v| ≤
      ENNReal.ofReal V *
        (ENNReal.ofReal h * (ENNReal.ofReal (H₁ (x+q))+ENNReal.ofReal (H₁ x)) +
          (ENNReal.ofReal (H₂ (x+q))+ENNReal.ofReal (H₂ (x+r))) +
          ENNReal.ofReal W * ∫⁻ u in Icc (0:ℝ) 1,
            (ENNReal.ofReal (H₃ (x+u • r))+ENNReal.ofReal (H₃ (y+u • r)))) := by
  let D := fineK F.E F.Kt N
  have hh := (abs_nonneg _).trans hw
  have hV := (norm_nonneg _).trans hv
  have hh₁ : |a-b| *‖D (x+q)-D x‖ ≤ h*(H₁ (x+q)+H₁ x) :=
    mul_le_mul hw hK₁ (norm_nonneg _) hh
  let Z := ‖(D (x+r)-D x)-(D (y+r)-D y)‖
  have hm := signed_restore_segment_mixed hζ hε hρ hsm H₃ hH₃ h₃ x y r B W hr hW l hxy hK₃
  have hs : |a*inner ℝ (D (x+q)-D x) v-b*inner ℝ (D (y+r)-D y) v| ≤
      V*(h*(H₁ (x+q)+H₁ x)+(H₂ (x+q)+H₂ (x+r))+Z) := by
    refine (signed_incr_restore_split D x y q r v v a b hb).trans ?_
    rw [sub_self,norm_zero,mul_zero,add_zero]
    have he : |a-b| *‖D (x+q)-D x‖*‖v‖+‖D (x+q)-D (x+r)‖*‖v‖+Z*‖v‖ =
        (|a-b| *‖D (x+q)-D x‖+‖D (x+q)-D (x+r)‖+Z)*‖v‖ := by ring
    rw [he,mul_comm V]
    exact mul_le_mul (add_le_add (add_le_add hh₁ hK₂) le_rfl) hv (norm_nonneg _) (by
      have hA := h₁ (x+q)
      have hB := h₁ x
      have hC := h₂ (x+q)
      have hD := h₂ (x+r)
      dsimp [Z]
      positivity)
  refine (ENNReal.ofReal_le_ofReal hs).trans ?_
  rw [ENNReal.ofReal_mul hV,ENNReal.ofReal_add (add_nonneg (mul_nonneg hh (add_nonneg (h₁ _) (h₁ _))) (add_nonneg (h₂ _) (h₂ _)) : 0 ≤ h*(H₁ (x+q)+H₁ x)+(H₂ (x+q)+H₂ (x+r)))
    (norm_nonneg _), ENNReal.ofReal_add (mul_nonneg hh (add_nonneg (h₁ _) (h₁ _)))
    (add_nonneg (h₂ _) (h₂ _)), ENNReal.ofReal_mul hh,
    ENNReal.ofReal_add (h₁ _) (h₁ _), ENNReal.ofReal_add (h₂ _) (h₂ _)]
  exact mul_le_mul' le_rfl (add_le_add_right hm _)

end ChaosF.S7
