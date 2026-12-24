module
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Normed.Operator.Banach
public import Mathlib.Tactic.Linarith

@[expose] public section
namespace ChaosF.S6
open Set Filter
open scoped Topology

/-- A derivative within one half of the identity is invertible, with
inverse operator norm at most two. -/
theorem frozen_near_id_linear_inverse {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] (A : X →L[ℝ] X)
    (hA : ‖A - ContinuousLinearMap.id ℝ X‖ ≤ 1/2) :
    ∃ e : X ≃L[ℝ] X, (e : X →L[ℝ] X) = A ∧ ‖(e.symm : X →L[ℝ] X)‖ ≤ 2 := by
  have hl (x : X) : (1/2:ℝ)*‖x‖ ≤ ‖A x‖ := by
    have h := ((A-ContinuousLinearMap.id ℝ X).le_opNorm x).trans
      (mul_le_mul_of_nonneg_right hA (norm_nonneg x))
    change ‖A x-x‖ ≤ _ at h
    have hh := norm_sub_le (A x) (A x-x)
    rw [sub_sub_cancel] at hh
    linarith
  have hInj : Function.Injective A := by
    intro x y hxy
    have h0 : A (x-y) = 0 := by rw [map_sub, hxy, sub_self]
    have hh := hl (x-y)
    rw [h0,norm_zero] at hh
    exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm (by linarith) (norm_nonneg _)))
  have hSurj : Function.Surjective A := LinearMap.injective_iff_surjective.mp hInj
  let e := ContinuousLinearEquiv.ofBijective A
    (LinearMap.ker_eq_bot.mpr hInj) (LinearMap.range_eq_top.mpr hSurj)
  have he : (e : X →L[ℝ] X) = A := ContinuousLinearEquiv.coe_ofBijective ..
  refine ⟨e,he,?_⟩
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro y
  have hh := hl (e.symm y)
  rw [←he,ContinuousLinearEquiv.coe_coe,e.apply_symm_apply] at hh
  change ‖e.symm y‖ ≤ 2*‖y‖
  linarith

/-- A smooth near-identity map has a local inverse of the same regularity
whose derivative satisfies the uniform first-order bound. -/
theorem frozen_near_id_local_inverse {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] {n : WithTop ENat} (hn : n ≠ 0) (φ : X → X) (x : X)
    (hφ : ContDiffAt ℝ n φ x)
    (hnear : ‖fderiv ℝ φ x-ContinuousLinearMap.id ℝ X‖ ≤ 1/2) :
    ∃ g : X → X, g (φ x) = x ∧ ContDiffAt ℝ n g (φ x) ∧
      (∀ᶠ y in 𝓝 (φ x), φ (g y) = y) ∧
      fderiv ℝ g (φ x) = ContinuousLinearMap.inverse (fderiv ℝ φ x) ∧
      ‖fderiv ℝ g (φ x)‖ ≤ 2 := by
  obtain ⟨e,he,hbound⟩ := frozen_near_id_linear_inverse (fderiv ℝ φ x) hnear
  have hder : HasFDerivAt φ (e : X →L[ℝ] X) x := by
    rw [he]
    exact (hφ.differentiableAt hn).hasFDerivAt
  have hstrict := hφ.hasStrictFDerivAt hder hn
  let g := hφ.localInverse hder hn
  have hgd : fderiv ℝ g (φ x) = (e.symm : X →L[ℝ] X) := by
    change fderiv ℝ (hstrict.localInverse φ e x) (φ x) = _
    exact hstrict.to_localInverse.hasFDerivAt.fderiv
  refine ⟨g,hφ.localInverse_apply_image hder hn,hφ.to_localInverse hder hn,
    hstrict.eventually_right_inverse,?_,?_⟩
  · rw [hgd,←he,ContinuousLinearMap.inverse_equiv]
  · rw [hgd]
    exact hbound

/-- The inverse defined by injectivity on an open set agrees locally
with the inverse-function theorem construction. -/
theorem frozen_invFunOn_contDiffAt {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] {n : WithTop ENat} (hn : n ≠ 0) (φ : X → X) (S : Set X)
    (ho : IsOpen S) (hI : Set.InjOn φ S) (x : X) (hx : x ∈ S)
    (hφ : ContDiffAt ℝ n φ x)
    (hnear : ‖fderiv ℝ φ x-ContinuousLinearMap.id ℝ X‖ ≤ 1/2) :
    ContDiffAt ℝ n (Function.invFunOn φ S) (φ x) ∧
      fderiv ℝ (Function.invFunOn φ S) (φ x) = ContinuousLinearMap.inverse (fderiv ℝ φ x) := by
  obtain ⟨g,hg₀,hg,hR,hder,_⟩ := frozen_near_id_local_inverse hn φ x hφ hnear
  have hS : ∀ᶠ y in 𝓝 (φ x), g y ∈ S :=
    hg.continuousAt.eventually (by rw [hg₀]; exact ho.mem_nhds hx)
  have hEq : Function.invFunOn φ S =ᶠ[𝓝 (φ x)] g := by
    filter_upwards [hS,hR] with y hy hv
    exact (congrArg (Function.invFunOn φ S) hv.symm).trans (hI.leftInvOn_invFunOn hy)
  exact ⟨hg.congr_of_eventuallyEq hEq,hEq.fderiv_eq.trans hder⟩

end ChaosF.S6
