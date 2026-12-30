module
public import RieszChaos.ProofsB.InfoData.VariantLinearisedKernel

@[expose] public section
namespace RieszChaos.ProofsB
open MeasureTheory Set
open scoped RealInnerProductSpace Interval

/-- Off a collision tube, the time-integrated symmetrized actual kernel
has a simple finite cap, sufficient for bounded cell integrability. -/
theorem w1_variant_buffered_kernel_bound {α ρ : ℝ} {χ : ℝ → ℝ}
    (hχ : VariantTailCutoff χ) (hα : 1<α ∧ α≤2) (hρ : 0≤ρ)
    (f : ℝ → Phase → ℝ) (Φ : ℝ → ℝ → Phase → Phase)
    {t B E r : ℝ} (ht : 0≤t) (hB : 0≤B) (hE : 0≤E) (hr : 0<r)
    (hscore : ∀ s∈Icc 0 t,∀ z,‖velocityScore f s z‖≤B)
    (hfield : ∀ s∈Icc 0 t,∀ x,‖variantRieszField α ρ χ f s x‖≤E)
    (z z' : Phase)
    (hsep : ∀ s∈Icc 0 t,r/4≤‖(Φ s 0 z).1-(Φ s 0 z').1‖) :
    |J_kernel (w1VariantPulledKernel α ρ χ f Φ) t z z'| ≤
      t*(2*B*(1+E)*(16/r^2+1)) := by
  have hb (s : ℝ) (hs : s∈uIoc 0 t) : ‖bKernel (w1VariantPulledKernel α ρ χ f Φ) s z z'‖≤2*B*(1+E)*(16/r^2+1) := by
    rw [uIoc_of_le ht] at hs
    have hs' := Ioc_subset_Icc_self hs
    have H₁ := w1_variant_linearised_dom hχ hα hρ f s B E hB hE (hscore s hs') (hfield s hs') (Φ s 0 z) (Φ s 0 z')
    have H₂ := w1_variant_linearised_dom hχ hα hρ f s B E hB hE (hscore s hs') (hfield s hs') (Φ s 0 z') (Φ s 0 z)
    rw [norm_sub_rev] at H₂
    have Hp : ‖(Φ s 0 z).1-(Φ s 0 z').1‖^(-(2:ℝ))≤16/r^2 := by
      calc
        _≤(r/4)^(-(2:ℝ)) := Real.rpow_le_rpow_of_nonpos (by positivity) (hsep s hs') (by norm_num)
        _=_ := by rw [Real.rpow_neg (by positivity),Real.rpow_two]; field_simp <;> norm_num
    have Hc := mul_le_mul_of_nonneg_left (add_le_add Hp (le_refl (1:ℝ))) (show 0≤B*(1+E) by positivity)
    unfold bKernel symmetrisedKernel transposedKernel w1VariantPulledKernel
    rw [Real.norm_eq_abs]
    exact (abs_add_le _ _).trans ((add_le_add (H₁.trans Hc) (H₂.trans Hc)).trans_eq (by ring))
  have H := intervalIntegral.norm_integral_le_of_norm_le_const hb
  rw [sub_zero,abs_of_nonneg ht,Real.norm_eq_abs,mul_comm] at H
  exact H

end RieszChaos.ProofsB
