module
public import CoulombCutoff.Setting.PhaseSpace
public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Tactic

@[expose] public section
namespace ChaosF.S7
open Set Metric Filter
open CoulombCutoff (Pos)
open scoped ContDiff NNReal Topology
local notation "∞ₛ" => ((⊤ : ENat) : WithTop ENat)

/-- The second jet bound gives a Lipschitz first derivative throughout
the convex inverse-chart source ball. -/
theorem signed_incr_reference_lip_deriv (ψ : Pos → Pos) (M : ℝ)
    (hψ : ContDiffOn ℝ ∞ₛ ψ (ball (0:Pos) 3))
    (hM : ∀ x ∈ ball (0:Pos) 3, ‖iteratedFDeriv ℝ 2 ψ x‖ ≤ M) :
    ∀ x ∈ ball (0:Pos) 3, ∀ z ∈ ball (0:Pos) 3,
      ‖fderiv ℝ ψ x-fderiv ℝ ψ z‖ ≤ M*dist x z := by
  let U := ball (0:Pos) 3
  have h₁ (x : Pos) (hx : x ∈ U) :
      DifferentiableAt ℝ (fderiv ℝ ψ) x :=
    ((hψ.contDiffAt (isOpen_ball.mem_nhds hx)).fderiv_right (m:=1) (by simp)).differentiableAt
      (by norm_num : (1:WithTop ENat) ≠ 0)
  have h₂ (x : Pos) (hx : x ∈ U) : ‖fderiv ℝ (fderiv ℝ ψ) x‖ ≤ M := by
    rw [←norm_iteratedFDeriv_one (fderiv ℝ ψ),norm_iteratedFDeriv_fderiv]
    exact hM x hx
  intro x hx z hz
  rw [dist_eq_norm]
  exact Convex.norm_image_sub_le_of_norm_fderiv_le h₁ h₂ (convex_ball _ _) hz hx

/-- A fixed smooth profile constant on each of its two tails is
globally Lipschitz, with no dependence on the environment. -/
theorem signed_incr_profile_lip (χ : ℝ → ℝ) (a b : ℝ)
    (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) (ha : ∀ r ≤ a,χ r=1) (hb : ∀ r ≥ b,χ r=0) :
    ∃ K : ℝ≥0, LipschitzWith K χ := by
  have hc : Continuous (fun x => ‖fderiv ℝ χ x‖) := (hχ.continuous_fderiv (by simp)).norm
  obtain ⟨M,hM⟩ := ((isCompact_Icc (a:=a) (b:=b)).image hc).bddAbove
  let K : ℝ≥0 := ⟨max 0 M,le_max_left _ _⟩
  refine ⟨K,lipschitzWith_of_nnNorm_fderiv_le (hχ.differentiable (by simp)) ?_⟩
  intro x
  have hd : ‖fderiv ℝ χ x‖ ≤ K := by
    by_cases hx : x ∈ Icc a b
    · exact (hM ⟨x,hx,rfl⟩).trans (le_max_right _ _)
    · by_cases hx' : x<a
      · have he : χ =ᶠ[nhds x] (fun _ => 1) :=
          Filter.eventually_of_mem (Iio_mem_nhds hx') fun y hy => ha y (le_of_lt hy)
        simp only [he.fderiv_eq,fderiv_fun_const,norm_zero]
        exact K.coe_nonneg
      · have hx'' : b<x := lt_of_not_ge (fun hh => hx ⟨le_of_not_gt hx',hh⟩)
        have he : χ =ᶠ[nhds x] (fun _ => 0) :=
          Filter.eventually_of_mem (Ioi_mem_nhds hx'') fun y hy => hb y (le_of_lt hy)
        simp only [he.fderiv_eq,fderiv_fun_const,norm_zero]
        exact K.coe_nonneg
  exact_mod_cast hd

end ChaosF.S7
