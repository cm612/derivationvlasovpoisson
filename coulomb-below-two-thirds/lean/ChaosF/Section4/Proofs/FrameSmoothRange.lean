module
public import ChaosF.Section4.Proofs.FrameSmoothMoments

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Classical Filter Topology

/-- The cutoff that removes a neighbourhood of zero has values in [0,1]. -/
theorem frame_smooth_weight (x : Pos) : trW x∈Icc (0:ℝ) 1 := by
  unfold trW
  exact ⟨sub_nonneg.mpr (Real.smoothTransition.le_one _),
    sub_le_self _ (Real.smoothTransition.nonneg _)⟩

theorem frame_smooth_weight_contDiff : ContDiff ℝ (⊤ : ℕ∞) trW := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases h : x=0
  · subst x
    apply contDiffAt_const.congr_of_eventuallyEq
    filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds
      (show ‖(0:Pos)‖<(1/2:ℝ) by simp)] with y hy
    exact trW_of_le hy.le
  · exact contDiffAt_const.sub (Real.smoothTransition.contDiff.contDiffAt.comp x
      (contDiffAt_const.sub (contDiffAt_const.mul (contDiffAt_norm ℝ h))))

/-- Approximation by smooth radial corrections: remove a shrinking
neighbourhood of the only possible nonsmooth point. -/
noncomputable def frameSmoothApprox (D : Pos→Pos) (n : ℕ) : Pos→Pos :=
  fun x=>trW (((n:ℝ)+1) • x) • D x

set_option maxHeartbeats 650000 in
theorem frame_smooth_approx_mem (D : Pos→Pos)
    (hD : ∀ x≠0,ContDiffAt ℝ (⊤ : ℕ∞) D x)
    (hR : ∃ g : ℝ→ℝ,∀ x,D x=g ‖x‖ • x)
    (hS : ∀ x,1≤‖x‖→D x=0) (n : ℕ) : frameSmoothApprox D n∈frameRadialCorrections := by
  have hn : 0<(n:ℝ)+1 := by positivity
  obtain ⟨g,hg⟩ := hR
  refine ⟨?_,⟨fun r=>(1-Real.smoothTransition (2-2*(((n:ℝ)+1)*r)))*g r,fun x=>?_⟩,fun x hx=>?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro x
    by_cases h : x=0
    · subst x
      apply (contDiffAt_const (c:=(0:Pos))).congr_of_eventuallyEq
      have hc : Continuous (fun y : Pos=>‖((n:ℝ)+1) • y‖) := (continuous_id.const_smul ((n:ℝ)+1)).norm
      have he : ∀ᶠ y : Pos in 𝓝 0,‖((n:ℝ)+1) • y‖<(1/2:ℝ) :=
        hc.continuousAt.eventually_lt continuousAt_const (by simp)
      filter_upwards [he] with y hy
      simp [frameSmoothApprox,trW_of_le hy.le]
    · exact (frame_smooth_weight_contDiff.contDiffAt.comp x (contDiffAt_id.const_smul _)).smul (hD x h)
  · rw [frameSmoothApprox,hg,trW,norm_smul,Real.norm_of_nonneg hn.le,smul_smul]
  · rw [frameSmoothApprox,hS x hx,smul_zero]

/-- For a continuous radial field smooth away from zero, the exact
moment vector belongs to the range of the smooth corrections. This
uses closedness of a finite-dimensional linear subspace, rather than
any polar-coordinate tensor identity. -/
theorem frame_moments_in_range (D : Pos→Pos) (hD : Continuous D)
    (hDs : ∀ x≠0,ContDiffAt ℝ (⊤ : ℕ∞) D x)
    (hR : ∃ g : ℝ→ℝ,∀ x,D x=g ‖x‖ • x)
    (hS : ∀ x,1≤‖x‖→D x=0) :
    frameMoments D∈LinearMap.range frameMomentMap := by
  have hclosed := (LinearMap.range frameMomentMap).isClosed_of_finiteDimensional
  apply hclosed.mem_of_tendsto (b:=atTop) (f:=fun n : ℕ=>frameMoments (frameSmoothApprox D n))
  · apply tendsto_pi_nhds.mpr
    intro i
    apply tendsto_integral_of_dominated_convergence (fun x=>‖frameMomentPoly i x • D x‖)
    · intro n
      have h := frame_smooth_approx_mem D hDs hR hS n
      exact ((frame_moment_poly_cont i).smul h.1.continuous).aestronglyMeasurable
    · exact (frame_moment_integrable D hD hS i).norm
    · intro n
      exact ae_of_all _ fun x=>by
        rw [frameSmoothApprox,smul_comm (frameMomentPoly i x),norm_smul,Real.norm_of_nonneg (frame_smooth_weight _).1]
        exact mul_le_of_le_one_left (norm_nonneg _) (frame_smooth_weight _).2
    · exact ae_of_all _ fun x=>by
        by_cases hx : x=0
        · subst x
          obtain ⟨g,hg⟩ := hR
          have h0 := hg (0:Pos)
          simp only [smul_zero] at h0
          simp [frameSmoothApprox,h0]
        · have hx' := norm_pos_iff.mpr hx
          obtain ⟨n,hn⟩ := exists_nat_ge (‖x‖⁻¹)
          have he : ∀ᶠ m : ℕ in atTop,frameMomentPoly i x • frameSmoothApprox D m x=frameMomentPoly i x • D x := by
            filter_upwards [eventually_ge_atTop n] with m hm
            have hm' : (n:ℝ)≤(m:ℝ) := by exact_mod_cast hm
            have hnorm : 1≤‖((m:ℝ)+1) • x‖ := by
              rw [norm_smul,Real.norm_of_nonneg (by positivity)]
              have hh : ‖x‖⁻¹≤(m:ℝ)+1 := by linarith
              calc 1 = ‖x‖⁻¹*‖x‖ := (inv_mul_cancel₀ hx'.ne').symm
                _ ≤ _ := mul_le_mul_of_nonneg_right hh hx'.le
            rw [frameSmoothApprox,trW_of_ge hnorm,one_smul]
          exact tendsto_const_nhds.congr' (he.mono fun m hm=>hm.symm)
  · exact Eventually.of_forall fun n=>⟨⟨frameSmoothApprox D n,frame_smooth_approx_mem D hDs hR hS n⟩,rfl⟩

end ChaosF.Proofs
