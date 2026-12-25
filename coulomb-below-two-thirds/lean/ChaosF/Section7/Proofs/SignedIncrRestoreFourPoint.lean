module

public import ChaosF.Section7.Proofs.SignedIncrRestoreCoreScale
public import Mathlib.Analysis.Calculus.MeanValue

@[expose] public section
namespace ChaosF.S7
open Set Metric

/-- A double increment of a smooth kernel. Moving the base point pays
a second derivative times the original shift, while changing the shift
pays only a first derivative. -/
theorem signed_restore_four_point (K : Pos → Pos) (S : Set Pos) (hS : Convex ℝ S)
    (x y u v : Pos) (hx : x ∈ S) (hy : y ∈ S)
    (hxu : x+u ∈ S) (hyu : y+u ∈ S) (hyv : y+v ∈ S)
    (A B : ℝ) (hD : ∀ w∈S,DifferentiableAt ℝ K w)
    (hA : ∀ w∈S,‖fderiv ℝ K w‖ ≤ A)
    (hD₂ : ∀ w∈S,DifferentiableAt ℝ (fderiv ℝ K) w)
    (hB : ∀ w∈S,‖fderiv ℝ (fderiv ℝ K) w‖ ≤ B) :
    ‖(K (x+u)-K x)-(K (y+v)-K y)‖ ≤ B*‖u‖*‖x-y‖+A*‖u-v‖ := by
  let T : Set Pos := {w | w ∈ S ∧ w+u ∈ S}
  let G : Pos → Pos := fun w => K (w+u)-K w
  have hT : Convex ℝ T := by
    intro a ha b hb p q hp hq hs
    refine ⟨hS ha.1 hb.1 hp hq hs,?_⟩
    have he : p • (a+u)+q • (b+u)=(p • a+q • b)+u := by
      rw [smul_add,smul_add]
      have h := congrArg (fun s : ℝ => s • u) hs
      rw [add_smul,one_smul] at h
      calc
        _ = (p • a+q • b)+(p • u+q • u) := by abel
        _ = _ := by rw [h]
    rw [←he]
    exact hS ha.2 hb.2 hp hq hs
  have htx : x ∈ T := ⟨hx,hxu⟩
  have hty : y ∈ T := ⟨hy,hyu⟩
  have hf (w : Pos) (hw : w ∈ T) : HasFDerivAt G (fderiv ℝ K (w+u)-fderiv ℝ K w) w :=
    (((hD (w+u) hw.2).hasFDerivAt.comp w ((hasFDerivAt_id w).add_const u))).sub
      (hD w hw.1).hasFDerivAt
  have hG (w : Pos) (hw : w ∈ T) : ‖fderiv ℝ G w‖ ≤ B*‖u‖ := by
    rw [(hf w hw).fderiv]
    have hh := Convex.norm_image_sub_le_of_norm_fderiv_le hD₂ hB hS hw.1 hw.2
    rwa [show w + u - w = u by abel] at hh
  have hg : ‖G x-G y‖ ≤ B*‖u‖*‖x-y‖ :=
    Convex.norm_image_sub_le_of_norm_fderiv_le (fun w hw => (hf w hw).differentiableAt) hG hT hty htx
  have hk : ‖K (y+u)-K (y+v)‖ ≤ A*‖u-v‖ := by
    have hh := Convex.norm_image_sub_le_of_norm_fderiv_le hD hA hS hyv hyu
    simpa only [add_sub_add_left_eq_sub] using hh
  rw [show (K (x+u)-K x)-(K (y+v)-K y)=
    (G x-G y)+(K (y+u)-K (y+v)) by unfold G; abel]
  exact (norm_add_le _ _).trans (add_le_add hg hk)

end ChaosF.S7
