module

public import ChaosF.Section7.Proofs.SignedIncrProdOpenJets
public import Mathlib.Analysis.Calculus.ContDiff.Deriv

@[expose] public section
namespace ChaosF.S7
open Set Filter
open scoped ContDiff Topology

/-- A scalar cutoff pays one row derivative at first order, and at
second order the row Hessian plus the square of the first derivative.
In particular a small row does not acquire a constant cost. -/
theorem signed_incr_scalar_chain
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (c : ℝ → ℝ) (U : Set X) (hU : IsOpen U) (u : X → ℝ)
    (hc : ContDiff ℝ 2 c) (hu : ContDiffOn ℝ 2 u U) (x : X) (hx : x∈U)
    (K B D : ℝ) (hK : 0 ≤ K) (hB : 0 ≤ B) (hD : 0 ≤ D)
    (hc₁ : ‖deriv c (u x)‖ ≤ K) (hc₂ : ‖deriv (deriv c) (u x)‖ ≤ K)
    (hu₁ : ‖fderiv ℝ u x‖ ≤ B) (hu₂ : ‖iteratedFDeriv ℝ 2 u x‖ ≤ D) :
    let f := c ∘ u
    ContDiffOn ℝ 2 f U ∧ ‖iteratedFDeriv ℝ 1 f x‖ ≤ K*B ∧
      ‖iteratedFDeriv ℝ 2 f x‖ ≤ K*(B^2+D) := by
  let f := c ∘ u
  have hct (z : X) (hz : z∈U) : ContDiffAt ℝ 2 u z := hu.contDiffAt (hU.mem_nhds hz)
  have huf (z : X) (hz : z∈U) : HasFDerivAt u (fderiv ℝ u z) z :=
    ((hct z hz).differentiableAt (by norm_num)).hasFDerivAt
  have hcd (z : ℝ) : HasDerivAt c (deriv c z) z :=
    (hc.differentiable (by norm_num) z).hasDerivAt
  have hcx : HasDerivAt (deriv c) (deriv (deriv c) (u x)) (u x) :=
    ((hc.deriv' : ContDiff ℝ 1 (deriv c)).differentiable (by norm_num) _).hasDerivAt
  have hdf (z : X) (hz : z∈U) :
      fderiv ℝ f z = deriv c (u z) • fderiv ℝ u z :=
    ((hcd _).comp_hasFDerivAt z (huf z hz)).fderiv
  have hdU : HasFDerivAt (fderiv ℝ u) (fderiv ℝ (fderiv ℝ u) x) x :=
    (((hct x hx).fderiv_right (m:=1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
  have hder := ((hcx.comp_hasFDerivAt x (huf x hx)).smul hdU)
  have hEq : fderiv ℝ f =ᶠ[nhds x] fun y => deriv c (u y) • fderiv ℝ u y := by
    filter_upwards [hU.mem_nhds hx] with y hy
    exact hdf y hy
  have hdd : fderiv ℝ (fderiv ℝ f) x =
      deriv c (u x) • fderiv ℝ (fderiv ℝ u) x+
        (deriv (deriv c) (u x) • fderiv ℝ u x).smulRight (fderiv ℝ u x) := by
    rw [hEq.fderiv_eq]
    exact hder.fderiv
  change ContDiffOn ℝ 2 f U ∧ ‖iteratedFDeriv ℝ 1 f x‖ ≤ K*B ∧ ‖iteratedFDeriv ℝ 2 f x‖ ≤ _
  refine ⟨hc.comp_contDiffOn hu,?_,?_⟩
  · rw [norm_iteratedFDeriv_one,hdf x hx]
    exact (ContinuousLinearMap.opNorm_smul_le _ _).trans (mul_le_mul hc₁ hu₁ (norm_nonneg _) hK)
  · have hu₂' : ‖fderiv ℝ (fderiv ℝ u) x‖ ≤ D := by
      rw [←norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
      exact hu₂
    rw [←norm_iteratedFDeriv_fderiv (n:=1),norm_iteratedFDeriv_one,hdd]
    refine (norm_add_le (deriv c (u x) • fderiv ℝ (fderiv ℝ u) x)
      ((deriv (deriv c) (u x) • fderiv ℝ u x).smulRight (fderiv ℝ u x))).trans ?_
    have ha : ‖deriv c (u x) • fderiv ℝ (fderiv ℝ u) x‖ ≤ K*D :=
      (ContinuousLinearMap.opNorm_smul_le _ _).trans (mul_le_mul hc₁ hu₂' (norm_nonneg _) hK)
    have hb : ‖(deriv (deriv c) (u x) • fderiv ℝ u x).smulRight (fderiv ℝ u x)‖ ≤ K*B^2 := by
      rw [ContinuousLinearMap.norm_smulRight_apply]
      exact ((mul_le_mul
        ((ContinuousLinearMap.opNorm_smul_le _ _).trans (mul_le_mul hc₂ hu₁ (norm_nonneg _) hK))
        hu₁ (norm_nonneg _) (by positivity))).trans_eq (by ring)
    exact (add_le_add ha hb).trans_eq (by ring)

end ChaosF.S7
