module

public import RieszChaos.ProofsB.Cut.MovingFactors

@[expose] public section
namespace RieszChaos.ProofsB

open Set Filter

/-- A smooth factor that is constant outside a fixed ball has a bounded
value and first derivative. -/
theorem cut_path_constant_outside_jet {E Y : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [ProperSpace E] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (F : E → Y) (hF : ContDiff ℝ 1 F) {r : ℝ} {y : Y}
    (h : ∀ x, r < ‖x‖ → F x = y) :
    ∃ C ≥ 0, ∀ x, ‖F x‖ ≤ C ∧ ‖fderiv ℝ F x‖ ≤ C := by
  obtain ⟨A,HA⟩ := (isCompact_closedBall (0:E) r).exists_bound_of_continuousOn hF.continuous.continuousOn
  obtain ⟨B,HB⟩ := (isCompact_closedBall (0:E) r).exists_bound_of_continuousOn
    (hF.continuous_fderiv (by norm_num)).continuousOn
  let C := max A (max B ‖y‖)
  have hy : ‖y‖ ≤ C := (le_max_right B ‖y‖).trans (le_max_right ..)
  have hC : 0 ≤ C := (norm_nonneg y).trans hy
  refine ⟨C,hC,fun x => ?_⟩
  by_cases hx : ‖x‖ ≤ r
  · have hx' : x ∈ Metric.closedBall (0:E) r := by simpa [Metric.mem_closedBall,dist_zero_right]
    exact ⟨(HA x hx').trans (le_max_left ..),
      (HB x hx').trans ((le_max_left ..).trans (le_max_right ..))⟩
  · have hloc : F =ᶠ[nhds x] fun _ => y := by
      filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds (lt_of_not_ge hx)]
        with z hz
      exact h z hz
    have hj : fderiv ℝ F x = 0 := by
      rw [hloc.fderiv_eq]
      exact (hasFDerivAt_const y x).fderiv
    exact ⟨by simpa only [h x (lt_of_not_ge hx)] using hy,by rw [hj,norm_zero]; exact hC⟩

/-- Fixed-scale prediction force and relative velocity gate have bounded
first jets, with no dependence on the phase point. -/
theorem cut_path_cutoff_jet (D : CutTrial) {N : ℕ} (hN : 1 ≤ N) :
    let K := predictionForce D.α D.χ D.row N
    let V := fun y : Pos => 1-D.χ (‖y‖/signW D.row N)
    (∃ C ≥ 0, ∀ y, ‖K y‖ ≤ C ∧ ‖fderiv ℝ K y‖ ≤ C) ∧
    (∃ C ≥ 0, ∀ y, ‖V y‖ ≤ C ∧ ‖fderiv ℝ V y‖ ≤ C) := by
  intro K V
  have hr := signRstar_pos D.row hN
  have ha := signA_pos D.row hN
  have hw := signW_pos D.row hN
  refine ⟨cut_path_constant_outside_jet K (cut_moving_kernel D hN) (r := 2*max (signRstar D.row N) (signA D.row N))
    (y := 0) (fun x hx => ?_),cut_path_constant_outside_jet V (cut_moving_velocity D hN)
    (r := 2*signW D.row N) (y := 1) (fun x hx => ?_)⟩
  · have h₁ : 2 ≤ ‖x‖/signRstar D.row N := (le_div_iff₀ hr).2 (by linarith [le_max_left (signRstar D.row N) (signA D.row N)])
    have h₂ : 2 ≤ ‖x‖/signA D.row N := (le_div_iff₀ ha).2 (by
      linarith [le_max_right (signRstar D.row N) (signA D.row N)])
    simp [K,predictionForce,D.hχ.eq_zero _ h₁,D.hχ.eq_zero _ h₂]
  · have h₁ : 2 ≤ ‖x‖/signW D.row N := (le_div_iff₀ hw).2 (by linarith)
    simp [V,D.hχ.eq_zero _ h₁]

end RieszChaos.ProofsB
