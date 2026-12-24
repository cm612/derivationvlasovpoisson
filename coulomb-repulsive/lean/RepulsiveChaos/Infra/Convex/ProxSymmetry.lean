module

public import RepulsiveChaos.Infra.Convex.Proximal
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-! Symmetry of the derivative of the proximal map, via its scalar potential. -/

@[expose] public section
namespace RepulsiveChaos.ConvexProof

open Filter Set Asymptotics
open scoped Topology InnerProductSpace

private noncomputable def proxPotential {d : ℕ} (φ : Space d → ℝ) (P : Space d → Space d)
    (y : Space d) : ℝ := inner ℝ y (P y) - φ (P y) - ‖P y‖^2 / 2

private theorem proxPotential_max {d : ℕ} {φ : Space d → ℝ} {P : Space d → Space d}
    (hprox : ∀ y, y - P y ∈ supportSlopes φ (P y)) (y x : Space d) :
    inner ℝ y x - φ x - ‖x‖^2/2 ≤ proxPotential φ P y := by
  have hh := hprox y x
  rw [inner_sub_left, inner_sub_right, inner_sub_right, real_inner_self_eq_norm_sq] at hh
  have hns := norm_sub_sq_real (P y) x
  unfold proxPotential
  nlinarith only [hh,hns,sq_nonneg ‖P y-x‖]

private theorem proxPotential_hasFDerivAt {d : ℕ} {φ : Space d → ℝ} {P : Space d → Space d}
    (hP : LipschitzWith 1 P) (hprox : ∀ y, y - P y ∈ supportSlopes φ (P y)) (y : Space d) :
    HasFDerivAt (proxPotential φ P) (innerSL ℝ (P y)) y := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, isLittleO_iff]
  intro ε hε
  have he : ∀ᶠ u : Space d in 𝓝 0, ‖u‖ < ε := by
    filter_upwards [Metric.ball_mem_nhds (0 : Space d) hε] with u hu
    simpa [Metric.mem_ball,dist_eq_norm] using hu
  filter_upwards [he] with u hu
  let R := proxPotential φ P (y+u) - proxPotential φ P y - inner ℝ (P y) u
  have hL : 0 ≤ R := by
    have h := proxPotential_max hprox (y+u) (P y)
    rw [inner_add_left] at h
    dsimp [R,proxPotential] at *
    linarith only [h,real_inner_comm (P y) u]
  have hU : R ≤ inner ℝ (P (y+u)-P y) u := by
    have h := proxPotential_max hprox y (P (y+u))
    dsimp [R,proxPotential] at h ⊢
    rw [inner_add_left, inner_sub_left, real_inner_comm u (P (y+u))]
    linarith
  have hLp : ‖P (y+u) - P y‖ ≤ ‖u‖ := by
    have h := hP.dist_le_mul (y+u) y
    simpa [dist_eq_norm] using h
  change ‖R‖ ≤ ε * ‖u‖
  rw [Real.norm_of_nonneg hL]
  exact hU.trans ((real_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_right hLp (norm_nonneg _)).trans
    (mul_le_mul_of_nonneg_right hu.le (norm_nonneg _))))

/-- At any differentiability point, the derivative of the proximal map is self-adjoint.
The scalar potential has derivative (P), so this is symmetry of a second derivative. -/
theorem prox_fderiv_symmetric {d : ℕ} {φ : Space d → ℝ} {P : Space d → Space d}
    (hP : LipschitzWith 1 P) (hprox : ∀ y, y - P y ∈ supportSlopes φ (P y))
    {y : Space d} (hy : DifferentiableAt ℝ P y) (v w : Space d) :
    inner ℝ (fderiv ℝ P y v) w = inner ℝ v (fderiv ℝ P y w) := by
  let J : Space d →L[ℝ] Space d := fderiv ℝ P y
  let L : Space d →L[ℝ] Space d →L[ℝ] ℝ := innerSL ℝ
  have hL : HasFDerivAt (fun z => innerSL ℝ (P z)) (L.comp J) y :=
    L.hasFDerivAt.comp y hy.hasFDerivAt
  have hh := second_derivative_symmetric_of_eventually_of_real
    (Filter.Eventually.of_forall (proxPotential_hasFDerivAt hP hprox)) hL v w
  change inner ℝ (J v) w = inner ℝ (J w) v at hh
  exact hh.trans (real_inner_comm _ _)

end RepulsiveChaos.ConvexProof
