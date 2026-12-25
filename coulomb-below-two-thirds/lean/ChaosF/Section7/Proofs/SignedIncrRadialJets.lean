module

public import ChaosF.Section6.PredDefs
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Calculus.ContDiff.Operations

@[expose] public section
namespace ChaosF.S7
open Set Metric Filter
open scoped Topology

/-- Radial profiles flat at the origin and at large radius have
uniform first and second derivatives, with the exact dilation costs. -/
theorem signed_incr_radial_profile_jets (c : ℝ → ℝ) (a b : ℝ)
    (ha : 0<a) (hab : a≤b) (hc : ContDiff ℝ 2 c)
    (hbase : ∀ t ≤ a, c t=c 0) (htail : ∀ t ≥ b, c t=c b) :
    ∃ C : ℝ, 0≤C ∧ ∀ r : ℝ, 0<r →
      let f := fun x : Pos => c (‖x‖/r)
      ContDiff ℝ 2 f ∧ ∀ x j, 1 ≤ j → j ≤ 2 →
        ‖iteratedFDeriv ℝ j f x‖ ≤ C*(r⁻¹)^j := by
  let f := fun x : Pos => c ‖x‖
  have hf : ContDiff ℝ 2 f := by
    refine contDiff_iff_contDiffAt.2 fun x => ?_
    by_cases hx : x=0
    · subst x
      have he : f =ᶠ[nhds 0] fun _ : Pos => c 0 := by
        filter_upwards [isOpen_ball.mem_nhds (mem_ball_self ha : (0:Pos)∈ball 0 a)] with x hx
        exact hbase _ (le_of_lt (by simpa [mem_ball,dist_zero_right] using hx))
      exact contDiffAt_const.congr_of_eventuallyEq he
    · exact hc.contDiffAt.comp x (contDiffAt_norm ℝ hx)
  have jcont {j : ℕ} (hj : j ≤ 2) : Continuous (iteratedFDeriv ℝ j f) :=
    hf.continuous_iteratedFDeriv (by exact_mod_cast hj)
  obtain ⟨C₁,hC₁⟩ := (isCompact_closedBall (0:Pos) b).exists_bound_of_continuousOn
    ((jcont (by norm_num : (1:ℕ) ≤ 2)).continuousOn)
  obtain ⟨C₂,hC₂⟩ := (isCompact_closedBall (0:Pos) b).exists_bound_of_continuousOn
    ((jcont (by norm_num : (2:ℕ) ≤ 2)).continuousOn)
  let C := max 0 (max C₁ C₂)
  have hC : 0≤C := le_max_left _ _
  have hF (x : Pos) (j : ℕ) (hj : 1≤j) (hj₂ : j≤2) :
      ‖iteratedFDeriv ℝ j f x‖ ≤ C := by
    by_cases hx : x∈closedBall (0:Pos) b
    · interval_cases j
      · exact (hC₁ x hx).trans ((le_max_left _ _).trans (le_max_right _ _))
      · exact (hC₂ x hx).trans ((le_max_right _ _).trans (le_max_right _ _))
    · have ho : IsOpen {y : Pos | b < ‖y‖} := isOpen_lt continuous_const continuous_norm
      have hx' : x ∈ {y : Pos | b < ‖y‖} := by simpa [mem_closedBall,dist_zero_right] using hx
      have he : f =ᶠ[nhds x] fun _ : Pos => c b := by
        filter_upwards [ho.mem_nhds hx'] with y hy
        exact htail _ (le_of_lt hy)
      rw [he.iteratedFDeriv ℝ j |>.eq_of_nhds]
      obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j≠0)
      simpa [iteratedFDeriv_succ_const] using hC
  refine ⟨C,hC,?_⟩
  intro r hr
  have he : (fun x : Pos => c (‖x‖/r)) = fun x => f (r⁻¹ • x) := by
    funext x
    simp only [f,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hr.le)]
    rw [div_eq_mul_inv,mul_comm]
  dsimp only
  rw [he]
  refine ⟨hf.comp (contDiff_const_smul _),?_⟩
  intro x j hj hj₂
  rw [iteratedFDeriv_comp_const_smul _ (hf.of_le (by exact_mod_cast hj₂)),norm_smul,
    Real.norm_of_nonneg (pow_nonneg (inv_nonneg.mpr hr.le) _),mul_comm]
  exact mul_le_mul_of_nonneg_right (hF _ _ hj hj₂) (pow_nonneg (inv_nonneg.mpr hr.le) _)

end ChaosF.S7
