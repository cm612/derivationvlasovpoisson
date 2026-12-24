module
public import ChaosF.Section6.Proofs.CoarseRelativeVelocity
public import ChaosF.Section6.Proofs.CoarseJcap

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory ChaosF.S6
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false

/-- The occupation length times the regularized instantaneous speed, at
any point of the visit, is bounded by a constant times the radius. -/
theorem coarse_visit_regularized_cap (α τ r C : ℝ) (hτ : 0 < τ) (hr : 0 < r) (hC : 0 ≤ C)
    (hsmall : C*τ^2 ≤ 1/8) (x v a : ℝ → Pos)
    (hx : ∀ t ∈ Icc α (α+τ), HasDerivAt x (v t) t)
    (hv : ∀ t ∈ Icc α (α+τ), HasDerivAt v (a t) t)
    (ha : ∀ t ∈ Icc α (α+τ), ‖a t‖ ≤ C*‖x t‖)
    (t : ℝ) (ht : t ∈ Icc α (α+τ)) (hvisit : ‖x t‖ ≤ r) :
    (volume {u ∈ Icc α (α+τ) | ‖x u‖ ≤ r}).toReal*(r/τ+‖v t‖) ≤ 16*r := by
  let L := (volume {u ∈ Icc α (α+τ) | ‖x u‖ ≤ r}).toReal
  let w := ‖v α‖
  have hL : 0 ≤ L := ENNReal.toReal_nonneg
  have hw : 0 ≤ w := norm_nonneg _
  have hvol : volume {u ∈ Icc α (α+τ) | ‖x u‖ ≤ r} ≤ ENNReal.ofReal τ := by
    refine (measure_mono (show {u ∈ Icc α (α+τ) | ‖x u‖ ≤ r} ⊆ Icc α (α+τ) from fun _ ht => ht.1)).trans ?_
    rw [Real.volume_Icc,show α+τ-α=τ by ring]
  have hLτ : L ≤ τ := by
    have hh := ENNReal.toReal_mono ENNReal.ofReal_ne_top hvol
    rwa [ENNReal.toReal_ofReal hτ.le] at hh
  have hh := coarse_visit_length α τ r C hτ hr hC hsmall x v a hx hv ha
  have hLw : L*w ≤ 8*r := by
    have h' := ENNReal.toReal_mono ENNReal.ofReal_ne_top hh
    rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal hw,ENNReal.toReal_ofReal (by positivity : 0 ≤ 8*r)] at h'
    linarith
  have hLr : L*(r/τ) ≤ r := by
    have h' := mul_le_mul_of_nonneg_right hLτ (div_nonneg hr.le hτ.le)
    refine h'.trans_eq ?_
    field_simp
  have hd := coarse_visit_velocity α τ r C hτ hr.le hC hsmall x v a hx hv ha t ht hvisit t ht
  have htri := norm_add_le (v t-v α) (v α)
  rw [sub_add_cancel] at htri
  have hV : ‖v t‖ ≤ (5/4)*w + (1/4)*(r/τ) := by
    have h1 := mul_le_mul_of_nonneg_right hsmall hw
    have h2 := mul_le_mul_of_nonneg_right hsmall (div_nonneg hr.le hτ.le)
    have he : C*τ^2*(r/τ)=C*τ*r := by field_simp
    rw [he] at h2
    nlinarith [hd,htri]
  change L*(r/τ+‖v t‖) ≤ _
  calc
    _ ≤ L*(r/τ+((5/4)*w+(1/4)*(r/τ))) := mul_le_mul_of_nonneg_left (by linarith) hL
    _ = (5/4)*(L*w)+(5/4)*(L*(r/τ)) := by ring
    _ ≤ 16*r := by linarith

theorem coarse_ref_regularized_cap {T pad C c : ℝ} {f : ℝ → Phase → ℝ}
    (hf : ChaosData T pad C c f) {φ : ℝ → ℝ → Phase → Phase} (hφ : ReferenceFlow T pad f φ)
    {s α τ : ℝ} (hs : s ∈ paddedWindow T pad) (hτ : 0 < τ)
    (hwin : Icc α (α+τ) ⊆ paddedWindow T pad) (hsmall : C*τ^2 ≤ 1/8)
    (z z' : Phase) (r : ℝ) (hr : 0 < r) (t : ℝ) (ht : t ∈ Icc α (α+τ))
    (hvisit : ‖(φ t s z).1-(φ t s z').1‖ ≤ r) :
    (volume {u ∈ Icc α (α+τ) | ‖(φ u s z).1-(φ u s z').1‖ ≤ r}).toReal*
      (r/τ+‖(φ t s z).2-(φ t s z').2‖) ≤ 16*r := by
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
  exact coarse_visit_regularized_cap α τ r C hτ hr hf.C_pos.le hsmall x v a hx hv ha t ht hvisit
end ChaosF.Proofs
