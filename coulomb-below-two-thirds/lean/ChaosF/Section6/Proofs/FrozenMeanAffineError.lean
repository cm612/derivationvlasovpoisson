module
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Tactic.Abel

@[expose] public section
namespace ChaosF.S6
open Set Metric

/-- Uniform C¹ error of the affine approximation on a convex
open domain where the second derivative is bounded. -/
theorem frozen_affine_error {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (f : X → Y) (U : Set X)
    (ho : IsOpen U) (hc : Convex ℝ U) (hf : ContDiffOn ℝ 2 f U)
    (K : ℝ) (hK : 0 ≤ K)
    (h₂ : ∀ z ∈ U, ‖iteratedFDeriv ℝ 2 f z‖ ≤ K)
    (x y : X) (hx : x ∈ U) (hy : y ∈ U) :
    ‖f y-f x-fderiv ℝ f x (y-x)‖ ≤ K*‖y-x‖^2 ∧
      ‖fderiv ℝ f y-fderiv ℝ f x‖ ≤ K*‖y-x‖ := by
  have hDiff (z : X) (hz : z ∈ U) : DifferentiableAt ℝ f z :=
    (hf.contDiffAt (ho.mem_nhds hz)).differentiableAt (by norm_num)
  have hDiffD (z : X) (hz : z ∈ U) : DifferentiableAt ℝ (fderiv ℝ f) z :=
    ((hf.fderiv_of_isOpen ho (m:=1) (by norm_num)).contDiffAt
      (ho.mem_nhds hz)).differentiableAt (by norm_num)
  have hDD (z : X) (hz : z ∈ U) : ‖fderiv ℝ (fderiv ℝ f) z‖ ≤ K := by
    rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
    exact h₂ z hz
  have hLip (z : X) (hz : z ∈ U) : ‖fderiv ℝ f z-fderiv ℝ f x‖ ≤ K*‖z-x‖ :=
    Convex.norm_image_sub_le_of_norm_fderiv_le hDiffD hDD hc hx hz
  refine ⟨?_,hLip y hy⟩
  let r := ‖y-x‖
  let S := segment ℝ x y
  have hSU : S ⊆ U := hc.segment_subset hx hy
  have hSB : S ⊆ closedBall x r :=
    (convex_closedBall _ _).segment_subset (mem_closedBall_self (norm_nonneg _))
      (by rw [mem_closedBall,dist_eq_norm])
  let g := fun z => f z-fderiv ℝ f x z
  have hDg (z : X) (hz : z ∈ S) :
      HasFDerivAt g (fderiv ℝ f z-fderiv ℝ f x) z :=
    ((hDiff z (hSU hz)).hasFDerivAt).sub (fderiv ℝ f x).hasFDerivAt
  have hB (z : X) (hz : z ∈ S) : ‖fderiv ℝ g z‖ ≤ K*r := by
    rw [(hDg z hz).fderiv]
    exact (hLip z (hSU hz)).trans (mul_le_mul_of_nonneg_left
      (by simpa only [mem_closedBall,dist_eq_norm] using hSB hz) hK)
  have hh := Convex.norm_image_sub_le_of_norm_fderiv_le
    (fun z hz => (hDg z hz).differentiableAt) hB (convex_segment (𝕜:=ℝ) x y)
    (left_mem_segment ℝ x y) (right_mem_segment ℝ x y)
  have he : g y-g x = f y-f x-fderiv ℝ f x (y-x) := by
    unfold g
    rw [map_sub]
    abel
  rw [he] at hh
  simpa only [r,pow_two,mul_assoc] using hh

/-- A first-order perturbation of a position map propagates through a
kernel using its first two derivative bounds on the common domain. -/
theorem frozen_comp_perturb {X Y Z : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] (K : Y → Z) (U : Set Y)
    (ho : IsOpen U) (hc : Convex ℝ U) (hK : ContDiffOn ℝ 2 K U)
    (B₁ B₂ : ℝ) (h₁ : ∀ y ∈ U, ‖fderiv ℝ K y‖ ≤ B₁)
    (h₂ : ∀ y ∈ U, ‖iteratedFDeriv ℝ 2 K y‖ ≤ B₂)
    (a b : X → Y) (x : X) (ha : DifferentiableAt ℝ a x) (hb : DifferentiableAt ℝ b x)
    (haU : a x ∈ U) (hbU : b x ∈ U) :
    ‖K (a x)-K (b x)‖ ≤ B₁*‖a x-b x‖ ∧
    ‖fderiv ℝ (K ∘ a) x-fderiv ℝ (K ∘ b) x‖ ≤
      (B₂*‖a x-b x‖)*‖fderiv ℝ a x‖ + B₁*‖fderiv ℝ a x-fderiv ℝ b x‖ := by
  have hKdiff (y : Y) (hy : y ∈ U) : DifferentiableAt ℝ K y :=
    (hK.contDiffAt (ho.mem_nhds hy)).differentiableAt (by norm_num)
  refine ⟨Convex.norm_image_sub_le_of_norm_fderiv_le hKdiff h₁ hc hbU haU,?_⟩
  have hB₂ : 0 ≤ B₂ := (norm_nonneg _).trans (h₂ _ haU)
  have hLip := (frozen_affine_error K U ho hc hK B₂ hB₂ h₂ _ _ hbU haU).2
  rw [fderiv_comp x (hKdiff _ haU) ha, fderiv_comp x (hKdiff _ hbU) hb]
  let A := fderiv ℝ K (a x)
  let B := fderiv ℝ K (b x)
  let F := fderiv ℝ a x
  let G := fderiv ℝ b x
  have he : A.comp F-B.comp G = (A-B).comp F+B.comp (F-G) := by
    ext z
    change A (F z)-B (G z) = (A (F z)-B (F z))+B (F z-G z)
    rw [map_sub]
    abel
  change ‖A.comp F-B.comp G‖ ≤ _
  rw [he]
  exact (norm_add_le _ _).trans (add_le_add
    ((ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_right hLip (norm_nonneg _)))
    ((ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_right (h₁ _ hbU) (norm_nonneg _))))

end ChaosF.S6
