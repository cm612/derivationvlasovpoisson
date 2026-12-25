module
public import RepulsiveChaos.Fast.Metric.Admissible

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [RepulsiveChaos.ProfileFamily]
namespace RepulsiveChaos
set_option maxHeartbeats 800000
open MeasureTheory Set

/-- Zero radius has the same support costs on unit slopes as a unit ball with
the cone of slope one based at the center. -/
theorem softmax_zero_radius_eq {d : ℕ} {φ : Space d → ℝ} (hφ : ConvexLip φ)
    (center : Space d) (u : ℝ) :
    softmaxTest φ center 0 u =
      softmaxTest (fun z => dist z center + φ center) center 1 u := by
  let ψ : Space d → ℝ := fun z => dist z center + φ center
  have hψ : ConvexLip ψ := by
    refine ⟨?_,?_⟩
    · exact (convexOn_dist center convex_univ).add (convexOn_const _ convex_univ)
    · apply LipschitzWith.of_dist_le_mul
      intro x y
      simpa [ψ, Real.dist_eq, add_sub_add_right_eq_sub] using abs_dist_sub_le x y center
  have he (ξ : Space d) (hξ : ξ ∈ Metric.closedBall (0 : Space d) 1) :
      supportingCost φ center ξ 0 = supportingCost ψ center ξ 1 := by
    obtain ⟨⟨z,hz,hzval⟩,_⟩ := supportingCost_spec hφ center ξ (by norm_num : (0:ℝ) ≤ 0)
    have hz' : z = center := by simpa [Metric.closedBall_zero] using hz
    subst z
    obtain ⟨⟨y,hy,hyval⟩,hmax⟩ := supportingCost_spec hψ center ξ (by norm_num : (0:ℝ) ≤ 1)
    have hnorm : ‖ξ‖ ≤ 1 := by simpa [Metric.mem_closedBall,dist_zero_right] using hξ
    have hinner := (real_inner_le_norm ξ (y-center)).trans
      (mul_le_of_le_one_left (norm_nonneg _) hnorm)
    rw [inner_sub_right] at hinner
    rw [hzval,hyval]
    have hlow := hmax center (Metric.mem_closedBall_self (by norm_num))
    rw [hyval] at hlow
    dsimp [ψ] at hlow ⊢
    rw [dist_self,zero_add] at hlow
    rw [dist_eq_norm]
    rw [dist_eq_norm] at hlow
    linarith
  funext z
  unfold softmaxTest
  congr 2
  apply setIntegral_congr_fun measurableSet_closedBall
  intro ξ hξ
  dsimp only
  rw [he ξ hξ]

theorem softmax_admissible_nonneg {d : ℕ} (hd : 1 ≤ d) {φ : Space d → ℝ} (hφ : ConvexLip φ)
    (center : Space d) {R u : ℝ} (hR : 0 ≤ R) (hu : 0 ≤ u) :
    AdmissibleTest (softmaxTest φ center R u) := by
  by_cases hu0 : u = 0
  · subst u
    have he : softmaxTest φ center R 0 = fun _ => 0 := by funext z; simp [softmaxTest]
    rw [he]
    have hg : gradient (fun _ : Space d => (0:ℝ)) = fun _ => 0 := by funext z; simp [gradient]
    refine ⟨⟨convexOn_const _ convex_univ, (LipschitzWith.const (0:ℝ)).weaken (by norm_num)⟩,contDiff_const,0,le_rfl,?_⟩
    intro z
    rw [hg]
    simp
  · have hp : 0 < u := lt_of_le_of_ne hu (Ne.symm hu0)
    by_cases hR0 : R = 0
    · subst R
      rw [softmax_zero_radius_eq hφ center u]
      have hψ : ConvexLip (fun z => dist z center + φ center) := by
        refine ⟨(convexOn_dist center convex_univ).add (convexOn_const _ convex_univ),
          ?_⟩
        apply LipschitzWith.of_dist_le_mul
        intro x y
        simpa [Real.dist_eq, add_sub_add_right_eq_sub] using abs_dist_sub_le x y center
      obtain ⟨hc,hh⟩ := softmax_convexLip_hessian hd hψ center (by norm_num : (0:ℝ) < 1) hp
      exact ⟨hc,softmax_contDiff hd hψ center (by norm_num) hp,u⁻¹,inv_nonneg.mpr hu,hh⟩
    · have hrp : 0 < R := lt_of_le_of_ne hR (Ne.symm hR0)
      obtain ⟨hc,hh⟩ := softmax_convexLip_hessian hd hφ center hrp hp
      exact ⟨hc,softmax_contDiff hd hφ center hrp hp,u⁻¹,inv_nonneg.mpr hu,hh⟩

end RepulsiveChaos
