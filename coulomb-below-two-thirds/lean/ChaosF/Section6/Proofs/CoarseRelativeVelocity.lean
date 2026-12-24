module
public import ChaosF.Section6.Proofs.CoarseVisit
public import ChaosF.Section6.Proofs.CoarsePhaseMass

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory ChaosF.S6
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false

/-- Relative velocity variation on a visiting pair, for arbitrary independent
marks and a fixed short reference horizon. -/
theorem coarse_relative_velocity {T pad C c : ℝ} {f : ℝ → Phase → ℝ}
    (hf : ChaosData T pad C c f) {φ : ℝ → ℝ → Phase → Phase} (hφ : ReferenceFlow T pad f φ)
    {s α τ : ℝ} (hs : s ∈ paddedWindow T pad) (hτ : 0 < τ)
    (hwin : Icc α (α+τ) ⊆ paddedWindow T pad) (hsmall : C*τ^2 ≤ 1/8)
    (z z' : Phase) (r : ℝ) (hr : 0 ≤ r) (t : ℝ) (ht : t ∈ Icc α (α+τ))
    (hvisit : ‖(φ t s z).1-(φ t s z').1‖ ≤ r) :
    ‖((φ t s z).2-(φ t s z').2)-((φ α s z).2-(φ α s z').2)‖ ≤
      2*C*τ*(r+τ*‖(φ α s z).2-(φ α s z').2‖) := by
  let x := fun t => (φ t s z).1-(φ t s z').1
  let v := fun t => (φ t s z).2-(φ t s z').2
  let a := fun t => E f t (φ t s z).1-E f t (φ t s z').1
  have hx (t : ℝ) (ht : t ∈ Icc α (α+τ)) : HasDerivAt x (v t) t :=
    ((ContinuousLinearMap.fst ℝ Pos Pos).hasFDerivAt.comp_hasDerivAt t (hφ.deriv s hs t (hwin ht) z)).sub
      ((ContinuousLinearMap.fst ℝ Pos Pos).hasFDerivAt.comp_hasDerivAt t (hφ.deriv s hs t (hwin ht) z'))
  have hv (t : ℝ) (ht : t ∈ Icc α (α+τ)) : HasDerivAt v (a t) t :=
    ((ContinuousLinearMap.snd ℝ Pos Pos).hasFDerivAt.comp_hasDerivAt t (hφ.deriv s hs t (hwin ht) z)).sub
      ((ContinuousLinearMap.snd ℝ Pos Pos).hasFDerivAt.comp_hasDerivAt t (hφ.deriv s hs t (hwin ht) z'))
  have ha (t : ℝ) (ht : t ∈ Icc α (α+τ)) : ‖a t‖ ≤ C*‖x t‖ :=
    sp_E_lip T pad C c f hf _ (hwin ht) _ _
  exact coarse_visit_velocity α τ r C hτ hr hf.C_pos.le hsmall x v a hx hv ha t ht hvisit t ht

theorem coarse_slow_compare {T pad C c : ℝ} {f : ℝ → Phase → ℝ}
    (hf : ChaosData T pad C c f) {φ : ℝ → ℝ → Phase → Phase} (hφ : ReferenceFlow T pad f φ)
    {s α τ : ℝ} (hs : s ∈ paddedWindow T pad) (hτ : 0 < τ)
    (hwin : Icc α (α+τ) ⊆ paddedWindow T pad) (hsmall : C*τ^2 ≤ 1/8)
    (z z' : Phase) (r u : ℝ) (hr : 0 ≤ r) (hu : 0 ≤ u) (hscale : 2*C*τ*r ≤ u/4)
    (t : ℝ) (ht : t ∈ Icc α (α+τ))
    (hvisit : ‖(φ t s z).1-(φ t s z').1‖ ≤ r) (hslow : ‖(φ α s z).2-(φ α s z').2‖ ≤ u) :
    ‖(φ t s z).2-(φ t s z').2‖ ≤ 2*u := by
  have hd := coarse_relative_velocity hf hφ hs hτ hwin hsmall z z' r hr t ht hvisit
  have ht' := norm_add_le (((φ t s z).2-(φ t s z').2)-((φ α s z).2-(φ α s z').2)) ((φ α s z).2-(φ α s z').2)
  rw [sub_add_cancel] at ht'
  have hC := hf.C_pos.le
  have h1 := mul_le_mul_of_nonneg_left hslow (show 0 ≤ 2*C*τ*τ by positivity)
  have h2 := mul_le_mul_of_nonneg_right hsmall hu
  nlinarith
end ChaosF.Proofs
