module

public import RieszChaos.ProofsB.InfoData.PerturbPhaseHolderWeight

/-! # Inverse-map errors control weighted transported density differences -/

@[expose] public section
namespace RieszChaos.ProofsB
open Set Metric

theorem variant_weighted_transport_difference {g : Phase→ℝ} (hg : Differentiable ℝ g)
    {B B₁ : ℝ} (hB : 0≤B) (hB₁ : 0≤B₁)
    (h₀ : ∀ z,‖g z‖≤B*w1PhaseWeight z)
    (h₁ : ∀ z,‖fderiv ℝ g z‖≤B₁*w1PhaseWeight z)
    (φ ψ : Phase→Phase) {A d : ℝ} (hA : 0≤A) (hd : 0≤d)
    (hφ : ∀ z,w1PhaseWeight (φ z)≤A*w1PhaseWeight z)
    (hψ : ∀ z,w1PhaseWeight (ψ z)≤A*w1PhaseWeight z)
    (hclose : ∀ z,‖φ z-ψ z‖≤d) :
    ∀ z,‖g (φ z)-g (ψ z)‖≤(2*B+B₁*3^10)*A*(d*w1PhaseWeight z) := by
  obtain ⟨hn,_,hSlow⟩ := w1_phase_weight_slow
  have hSlow' (x y : Phase) (h : ‖x-y‖≤1) : w1PhaseWeight y≤3^10*w1PhaseWeight x := by
    have hd := convex_univ.norm_image_sub_le_of_norm_fderiv_le
      (fun x _=>w1_jb_smooth.differentiable (by simp) x)
      (fun x _=>w1_jb_fderiv_bound x) (mem_univ x) (mem_univ y)
    rw [Real.norm_eq_abs,norm_sub_rev y x] at hd
    have hy : 1 ≤ japaneseBracket y := (le_max_left _ _).trans (w1_jb_norm_comparison y).1
    have hxy : japaneseBracket x≤3*japaneseBracket y := by
      linarith [neg_le_abs (japaneseBracket y-japaneseBracket x)]
    have hp := pow_le_pow_left₀ (japaneseBracket_pos x).le hxy 10
    unfold w1PhaseWeight
    rw [←div_eq_mul_inv,inv_eq_one_div,div_le_div_iff₀
      (pow_pos (japaneseBracket_pos y) _) (pow_pos (japaneseBracket_pos x) _),one_mul]
    simpa only [mul_pow] using hp
  intro z
  by_cases h : d≤1
  · have hBall : ψ z∈closedBall (φ z) 1 := by
      rw [mem_closedBall,dist_eq_norm,norm_sub_rev]
      exact (hclose z).trans h
    have hbd (w : Phase) (hw : w∈closedBall (φ z) 1) :
        ‖fderiv ℝ g w‖≤B₁*(3^10*w1PhaseWeight (φ z)) := by
      refine (h₁ w).trans (mul_le_mul_of_nonneg_left (hSlow' _ _ ?_) hB₁)
      rw [mem_closedBall,dist_eq_norm] at hw
      rwa [norm_sub_rev]
    have hG := (convex_closedBall (φ z) (1:ℝ)).norm_image_sub_le_of_norm_fderiv_le
      (fun w _=>hg w) hbd hBall (mem_closedBall_self (by norm_num))
    calc
      _ ≤ B₁*(3^10*w1PhaseWeight (φ z))*‖φ z-ψ z‖ := hG
      _ ≤ B₁*(3^10*(A*w1PhaseWeight z))*d :=
        mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hφ z) (by positivity)) hB₁)
          (hclose z) (norm_nonneg _) (by positivity [hn z])
      _ = (B₁*3^10)*A*(d*w1PhaseWeight z) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) hA)
        (mul_nonneg hd (hn z))
  · have h₁d : 1≤d := (lt_of_not_ge h).le
    calc
      _ ≤ ‖g (φ z)‖+‖g (ψ z)‖ := norm_sub_le _ _
      _ ≤ B*(A*w1PhaseWeight z)+B*(A*w1PhaseWeight z) := by
        exact add_le_add ((h₀ _).trans (mul_le_mul_of_nonneg_left (hφ z) hB))
          ((h₀ _).trans (mul_le_mul_of_nonneg_left (hψ z) hB))
      _ = (2*B)*A*(1*w1PhaseWeight z) := by ring
      _ ≤ _ := mul_le_mul
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hA)
        (mul_le_mul_of_nonneg_right h₁d (hn z)) (by positivity [hn z]) (by positivity)

end RieszChaos.ProofsB
