module
public import CoulombCutoff.Infra.Potential.LocalIntegrability
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.Tactic.FieldSimp

@[expose] public section
namespace ChaosF.S6
open Set MeasureTheory
open CoulombCutoff (Pos)

/-- Density of the image of a smooth bump under an injective position
map with nonzero Jacobian. The formula only concerns the image set. -/
noncomputable def frozenPushDensity (φ : Pos → Pos) (S : Set Pos) (b : Pos → ℝ) (y : Pos) : ℝ :=
  let x := Function.invFunOn φ S y
  b x / |(fderiv ℝ φ x).det|

theorem frozen_push_density_integral (φ : Pos → Pos) (S : Set Pos) (hS : MeasurableSet S)
    (hφ : ∀ x ∈ S, DifferentiableAt ℝ φ x) (hinj : Set.InjOn φ S)
    (hdet : ∀ x ∈ S, (fderiv ℝ φ x).det ≠ 0)
    (b : Pos → ℝ) (f : Pos → Pos) :
    (∫ x in S, b x • f (φ x)) = ∫ y in φ '' S, frozenPushDensity φ S b y • f y := by
  rw [integral_image_eq_integral_abs_det_fderiv_smul volume hS
    (fun x hx => (hφ x hx).hasFDerivAt.hasFDerivWithinAt) hinj]
  apply setIntegral_congr_fun hS
  intro x hx
  unfold frozenPushDensity
  dsimp only
  rw [hinj.leftInvOn_invFunOn hx,smul_smul]
  have h : |(fderiv ℝ φ x).det| ≠ 0 := abs_ne_zero.mpr (hdet x hx)
  have he : |(fderiv ℝ φ x).det| * (b x / |(fderiv ℝ φ x).det|) = b x := by
    field_simp
  rw [he]

end ChaosF.S6
