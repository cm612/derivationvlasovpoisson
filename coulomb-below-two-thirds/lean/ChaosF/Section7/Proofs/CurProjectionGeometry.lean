module
public import ChaosF.Setting.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Tactic

@[expose] public section
namespace ChaosF.Proofs
open Set
open scoped RealInnerProductSpace

/-- Stability of the increasing projection under a frozen translation:
the derivative threshold loses only a factor four, regardless of the
absolute velocities. -/
theorem cur_projection_geometry (v : Pos) (x y V : ℝ→Pos) (a b : ℝ)
    (hv : 0<‖v‖)
    (hx : ∀ t∈Icc a b,HasDerivAt x (V t) t)
    (hy : ContDiff ℝ 1 y)
    (hV : ContinuousOn V (Icc a b))
    (hdev : ∀ t∈Icc a b,‖V t-v‖≤‖v‖/2)
    (hshift : ∀ t∈Icc a b,‖deriv y t‖≤‖v‖/4) :
    ∃ e : Pos,‖e‖=1 ∧ ∃ g' : ℝ→ℝ,
      (∀ t∈Icc a b,HasDerivAt (fun u=>inner ℝ e (x u+y u)) (g' t) t ∧ ‖v‖/4≤g' t) ∧
      ContinuousOn g' (Icc a b) := by
  let w := ‖v‖
  let e := w⁻¹ • v
  have he : ‖e‖=1 := by unfold e; rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hv.le)]; exact inv_mul_cancel₀ hv.ne'
  have hev : inner ℝ e v=w := by
    unfold e
    rw [real_inner_smul_left,real_inner_self_eq_norm_sq]
    change w⁻¹*w^2=w
    field_simp [show w≠0 from hv.ne']
  let g' := fun t=>inner ℝ e (V t+deriv y t)
  refine ⟨e,he,g',?_,?_⟩
  · intro t ht
    have h := (hx t ht).add ((hy.differentiable (by norm_num) t).hasDerivAt)
    refine ⟨(innerSL ℝ e).hasFDerivAt.comp_hasDerivAt t h,?_⟩
    have h₁ := abs_real_inner_le_norm e (V t-v)
    rw [he,one_mul,inner_sub_right,hev] at h₁
    have h₂ := abs_real_inner_le_norm e (deriv y t)
    rw [he,one_mul] at h₂
    unfold g'
    rw [inner_add_right]
    linarith [(abs_le.mp (h₁.trans (hdev t ht))).1,(abs_le.mp (h₂.trans (hshift t ht))).1]
  · exact (innerSL ℝ e).continuous.comp_continuousOn (hV.add (hy.continuous_deriv (by norm_num)).continuousOn)

end ChaosF.Proofs
