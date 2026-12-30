module

public import RieszChaos.ProofsB.SignCore.SgdCutoff
public import RieszChaos.ProofsB.Sign.G2RegularizedAdjoint
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible

/-!
# Regularised inverse of the endpoint differential

Use the cofactor formula in a finite basis, then return to continuous linear
maps. Local agreement is stated on an open determinant interval so it also
applies to derivatives of the inverse.
-/

@[expose] public section

open Filter Set
open scoped ContDiff Matrix.Norms.Elementwise Topology

namespace RieszChaos.ProofsB

section
variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℝ E)

/-- The cofactor regularisation as a continuous linear endomorphism. -/
noncomputable def sgdRegularizedInverse (A : E →L[ℝ] E) : E →L[ℝ] E :=
  (Matrix.toLin b b (G2.regInv sgdReciprocal
    (LinearMap.toMatrix b b A.toLinearMap))).toContinuousLinearMap

theorem sgdRegularizedInverse_eq_inverse (A : E →L[ℝ] E)
    (hl : 1 / 2 ≤ A.det) (hu : A.det ≤ 3 / 2) :
    sgdRegularizedInverse b A = A.inverse := by
  let M := LinearMap.toMatrix b b A.toLinearMap
  have hdet : M.det = A.det := LinearMap.det_toMatrix b A.toLinearMap
  have hunit : IsUnit M.det := isUnit_iff_ne_zero.mpr (by rw [hdet]; linarith)
  have hrec : sgdReciprocal M.det = M.det⁻¹ :=
    sgdReciprocal_eq_inv (hdet.symm ▸ hl) (hdet.symm ▸ hu)
  change (Matrix.toLin b b (G2.regInv sgdReciprocal M)).toContinuousLinearMap = _
  rw [G2.regInv_eq_inv _ _ hrec]
  symm
  apply ContinuousLinearMap.inverse_eq
  · ext x
    change A.toLinearMap (Matrix.toLin b b M⁻¹ x) = x
    rw [← Matrix.toLin_toMatrix b b A.toLinearMap]
    change Matrix.toLin b b M (Matrix.toLin b b M⁻¹ x) = x
    rw [← Matrix.toLin_mul_apply, Matrix.mul_nonsing_inv _ hunit, Matrix.toLin_one]
    rfl
  · ext x
    change Matrix.toLin b b M⁻¹ (A.toLinearMap x) = x
    rw [← Matrix.toLin_toMatrix b b A.toLinearMap]
    change Matrix.toLin b b M⁻¹ (Matrix.toLin b b M x) = x
    rw [← Matrix.toLin_mul_apply, Matrix.nonsing_inv_mul _ hunit, Matrix.toLin_one]
    rfl

theorem sgdRegularizedInverse_contDiff :
    ContDiff ℝ ∞ (sgdRegularizedInverse b) := by
  let toEnd : Matrix ι ι ℝ →ₗ[ℝ] (E →L[ℝ] E) :=
    LinearMap.toContinuousLinearMap.toLinearMap.comp (Matrix.toLin b b).toLinearMap
  have hmat : ContDiff ℝ ∞
      (fun A : E →L[ℝ] E => G2.regInv sgdReciprocal
        (LinearMap.toMatrix b b A.toLinearMap)) := by
    apply contDiff_pi.mpr
    intro i
    apply contDiff_pi.mpr
    intro j
    apply G2.contDiff_regInv _ sgdReciprocal_contDiff
    intro k l
    rw [show (fun A : E →L[ℝ] E => LinearMap.toMatrix b b A.toLinearMap k l) =
      fun A => (b.coord k).toContinuousLinearMap (A (b l)) from
      funext fun A => LinearMap.toMatrix_apply b b A.toLinearMap k l]
    exact (((b.coord k).toContinuousLinearMap).comp
      (ContinuousLinearMap.apply ℝ E (b l))).contDiff
  exact toEnd.toContinuousLinearMap.contDiff.comp hmat

theorem sgdRegularizedInverse_eventuallyEq_inverse
    {A : E → E →L[ℝ] E} {x : E}
    (hdet : ContinuousAt (fun w => (A w).det) x)
    (hl : 1 / 2 < (A x).det) (hu : (A x).det < 3 / 2) :
    (fun w => sgdRegularizedInverse b (A w)) =ᶠ[𝓝 x] fun w => (A w).inverse := by
  have hmem := hdet.eventually (Ioo_mem_nhds hl hu)
  filter_upwards [hmem] with w hw
  exact sgdRegularizedInverse_eq_inverse b (A w)
    (mem_Ioo.mp hw).1.le (mem_Ioo.mp hw).2.le

/-- Pull back a constant direction in the relative endpoint coordinates. -/
noncomputable def sgdVelocity (T : E → E) (v : E) (x : E) : E :=
  sgdRegularizedInverse b (fderiv ℝ T x) v

theorem sgdVelocity_contDiff {T : E → E} {m n : WithTop ℕ∞}
    (hT : ContDiff ℝ n T) (hmn : m + 1 ≤ n) (hm : m ≤ ∞) (v : E) :
    ContDiff ℝ m (sgdVelocity b T v) :=
  (ContinuousLinearMap.apply ℝ E v).contDiff.comp
    (((sgdRegularizedInverse_contDiff b).of_le hm).comp (hT.fderiv_right hmn))

end

end RieszChaos.ProofsB

#print axioms RieszChaos.ProofsB.sgdRegularizedInverse_eq_inverse
#print axioms RieszChaos.ProofsB.sgdRegularizedInverse_contDiff
#print axioms RieszChaos.ProofsB.sgdRegularizedInverse_eventuallyEq_inverse
#print axioms RieszChaos.ProofsB.sgdVelocity_contDiff
