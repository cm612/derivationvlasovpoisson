module
public import RieszChaos.ProofsB.InfoData.PerturbTopJet
public import Mathlib.Analysis.Calculus.ContDiff.Bounds

@[expose] public section
namespace RieszChaos.ProofsB
open Set Finset
open scoped ContDiff

/-- A fixed normalization by the inverse weight at the image point
lets the highest-order composition estimate keep the full phase weight:
one must not bound the lower derivatives of the initial datum merely
by an unweighted constant. -/
theorem w1_weighted_comp_linear_top {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {k : ℕ} (hk : 2≤k) {φ : E→F} {f : F→G} (x : E)
    (hφ : ContDiffAt ℝ k φ x) (hf : ContDiffAt ℝ k f (φ x))
    (W D A : ℝ) (hW : 0<W) (hD : 1≤D) (hA : 0≤A) (hAD : A≤D)
    (hφb : ∀ j : ℕ,1≤j→j<k→‖iteratedFDeriv ℝ j φ x‖≤D)
    (hfb : ∀ j : ℕ,1≤j→j≤k→W*‖iteratedFDeriv ℝ j f (φ x)‖≤A) :
    W*‖iteratedFDeriv ℝ k (f ∘ φ) x‖≤
      (Fintype.card (OrderedFinpartition k):ℝ)*D^(k+1)*(1+‖iteratedFDeriv ℝ k φ x‖+A) := by
  let g := fun y=>W • f y
  have hg : ContDiffAt ℝ k g (φ x) := contDiffAt_const.smul hf
  have hnorm (j : ℕ) (hj : j≤k) :
      ‖iteratedFDeriv ℝ j g (φ x)‖=W*‖iteratedFDeriv ℝ j f (φ x)‖ := by
    unfold g
    rw [iteratedFDeriv_const_smul_apply' (hf.of_le (by exact_mod_cast hj)),norm_smul,Real.norm_eq_abs,abs_of_pos hW]
  have H := w1_comp_linear_top hk x hφ hg hD hφb (fun j hj hjk=>by
    rw [hnorm j hjk.le]
    exact (hfb j hj hjk.le).trans hAD)
  have he : (g ∘ φ)=fun y=>W • (f ∘ φ) y := rfl
  rw [he,iteratedFDeriv_const_smul_apply' (hf.comp x hφ),norm_smul,Real.norm_eq_abs,abs_of_pos hW,hnorm k le_rfl] at H
  exact H.trans (mul_le_mul_of_nonneg_left (add_le_add_right (hfb k (by omega) le_rfl) _) (by positivity))

/-- First-order weighted pullback bound. This is the first rung of the
Picard recursion, before the higher-order Faà di Bruno estimates. -/
theorem w1_weighted_comp_first {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {φ : E→F} {f : F→G} (x : E)
    (hφ : DifferentiableAt ℝ φ x) (hf : DifferentiableAt ℝ f (φ x))
    (W A : ℝ) (hW : 0≤W) (hfb : W*‖fderiv ℝ f (φ x)‖≤A) :
    W*‖fderiv ℝ (f ∘ φ) x‖≤A*‖fderiv ℝ φ x‖ := by
  rw [fderiv_comp x hf hφ]
  exact (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) hW).trans
    (by rw [←mul_assoc]; exact mul_le_mul_of_nonneg_right hfb (norm_nonneg _))

end RieszChaos.ProofsB
