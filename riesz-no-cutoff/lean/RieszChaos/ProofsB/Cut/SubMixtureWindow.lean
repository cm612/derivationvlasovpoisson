module

public import RieszChaos.ProofsB.Cut.MovingWindow

@[expose] public section
namespace RieszChaos.ProofsB

open MeasureTheory Set

variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]

/-- The moving absolute-time integral for a vector-valued impulse
requires only continuity in absolute time. -/
theorem cut_sub_vector_window {f : ℝ → X → Y} (hf : CutParam f)
    {a b : X → ℝ} (ha : ContDiff ℝ 1 a) (hb : ContDiff ℝ 1 b) :
    ContDiff ℝ 1 (fun x => ∫ t in a x..b x, f t x) := by
  let F := fun p : ℝ × X => ∫ t in (0:ℝ)..p.1, f t p.2
  have hF : ContDiff ℝ 1 F := by
    obtain ⟨h,h'⟩ := cut_moving_vector f hf.cont hf.diff hf.der
    exact contDiff_one_iff_hasFDerivAt.mpr ⟨_,h,h'⟩
  have heq : (fun x => ∫ t in a x..b x, f t x) = fun x => F (b x,x) - F (a x,x) := by
    funext x
    have hc : Continuous (fun t => f t x) := hf.cont.comp (continuous_id.prodMk continuous_const)
    exact (eq_sub_iff_add_eq.mpr (by
      rw [add_comm]
      exact intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable _ _)
        (hc.intervalIntegrable _ _)))
  rw [heq]
  exact (hF.comp (hb.prodMk contDiff_id)).sub (hF.comp (ha.prodMk contDiff_id))

theorem cut_sub_vector_offset {f : ℝ → ℝ × X → Y} (hf : CutParam f) (h : ℝ) :
    ContDiff ℝ 1 (fun x : ℝ × X => ∫ u in (0:ℝ)..h, f (x.1 + u) x) := by
  have he (x : ℝ × X) : (∫ u in (0:ℝ)..h, f (x.1 + u) x) =
      ∫ t in x.1..x.1 + h, f t x := by
    simpa only [add_zero] using
      (intervalIntegral.integral_comp_add_left (a := 0) (b := h) (fun t => f t x) x.1)
  simp_rw [he]
  exact cut_sub_vector_window hf contDiff_fst (contDiff_fst.add contDiff_const)

end RieszChaos.ProofsB
