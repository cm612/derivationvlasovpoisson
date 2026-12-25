module
public import ChaosF.Section5.Proofs.CentralTrapLocal
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric

@[expose] public section
namespace ChaosF.Proofs
open Set

/-- Cubic cancellation, including the quadratic bound on its
derivative, without any global bound on the original function. -/
theorem central_raw_trap_deriv_bound {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (F : V→ℝ) (hF : ContDiff ℝ 3 F) {D R : ℝ} (hD : 0≤D) (hR : 0≤R)
    (h3 : ∀ x,‖x‖≤R→‖iteratedFDeriv ℝ 3 F x‖≤D) (x : V) (hx : ‖x‖≤R) :
    ‖fderiv ℝ (centralRawTrap F) x‖≤D*‖x‖^2/2 := by
  have hh := (central_raw_trap_deriv F hF x).fderiv
  have hs : IsSymmSndFDerivAt ℝ F x := hF.contDiffAt.isSymmSndFDerivAt (by norm_num)
  have he : (ContinuousLinearMap.apply ℝ ℝ x).comp (fderiv ℝ (fderiv ℝ F) x)=fderiv ℝ (fderiv ℝ F) x x := by
    ext y
    exact hs.eq y x
  rw [hh,he,norm_smul,Real.norm_of_nonneg (by norm_num : 0≤(1/2:ℝ))]
  have hb := central_deriv_remainder F hF hD hR h3 x hx
  linarith

theorem central_raw_trap_lip {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (F : V→ℝ) (hF : ContDiff ℝ 3 F) {D R : ℝ} (hD : 0≤D) (hR : 0≤R)
    (h3 : ∀ x,‖x‖≤R→‖iteratedFDeriv ℝ 3 F x‖≤D) (x y : V) (hx : ‖x‖≤R) (hy : ‖y‖≤R) :
    |centralRawTrap F x-centralRawTrap F y|≤(D*R^2/2)*‖x-y‖ := by
  have hdiff (z : V) : DifferentiableAt ℝ (centralRawTrap F) z := (central_raw_trap_deriv F hF z).differentiableAt
  let S := Metric.closedBall (0:V) R
  have hS (z : V) (hz : z∈S) : ‖z‖≤R := by simpa [S,Metric.mem_closedBall,dist_eq_norm] using hz
  have hbd (z : V) (hz : z∈S) : ‖fderiv ℝ (centralRawTrap F) z‖≤D*R^2/2 := by
    apply (central_raw_trap_deriv_bound F hF hD hR h3 z (hS z hz)).trans
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg z) (hS z hz) 2) hD) (by norm_num)
  have hxS : x∈S := by simpa [S,Metric.mem_closedBall,dist_eq_norm] using hx
  have hyS : y∈S := by simpa [S,Metric.mem_closedBall,dist_eq_norm] using hy
  exact Convex.norm_image_sub_le_of_norm_fderiv_le (fun z _=>hdiff z) hbd (convex_closedBall _ _) hyS hxS

theorem central_raw_trap_cubic {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (F : V→ℝ) (hF : ContDiff ℝ 3 F) {D R : ℝ} (hD : 0≤D)
    (h3 : ∀ x,‖x‖≤R→‖iteratedFDeriv ℝ 3 F x‖≤D) (x : V) (hx : ‖x‖≤R) :
    |centralRawTrap F x|≤D*‖x‖^3/2 := by
  have hb := central_raw_trap_lip F hF hD (norm_nonneg x)
    (fun z hz=>h3 z (hz.trans hx)) x 0 le_rfl (by simp)
  have hz : centralRawTrap F (0:V)=0 := by simp [centralRawTrap]
  rw [hz,sub_zero,sub_zero] at hb
  calc _ ≤ (D*‖x‖^2/2)*‖x‖ := hb
       _ = _ := by ring

end ChaosF.Proofs
