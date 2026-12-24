module
public import ChaosF.Section4.Proofs.SquareDevPrefix

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory

/-- Uniform norm estimate for a physical or reference impulse on any
oriented prefix of a step, expressed using the full-step absolute integral. -/
theorem square_impulse_prefix_norm {N : ℕ} {T : ℝ} (I : Step N) (ht : I.InTime T)
    (hh : 0<I.h) (back : Bool) (t : ℝ) (hmem : t∈Icc I.a I.b)
    (F : ℝ → Pos) (hF : ContinuousOn F (Icc I.a I.b)) :
    ‖impulseVec I.h (I.from' back) t F‖≤∫ u in I.a..I.b,‖F u‖ := by
  have hI : IntervalIntegrable (fun u => ‖F u‖) volume I.a I.b := hF.norm.intervalIntegrable_of_Icc ht.order
  cases back
  · have hf := pointwise_impulse_norm I.a t I.h hmem.1 hh (by linarith [ht.length,hmem.2]) false F
      (hF.mono (Icc_subset_Icc_right hmem.2))
    change ‖impulseVec I.h I.a t F‖≤_ at hf
    exact hf.trans (intervalIntegral.integral_mono_interval le_rfl hmem.1 hmem.2 (by filter_upwards with u; positivity) hI)
  · have hf := pointwise_impulse_norm t I.b I.h hmem.2 hh (by linarith [ht.length,hmem.1]) true F
      (hF.mono (Icc_subset_Icc_left hmem.1))
    change ‖impulseVec I.h I.b t F‖≤_ at hf
    exact hf.trans (intervalIntegral.integral_mono_interval hmem.1 hmem.2 le_rfl (by filter_upwards with u; positivity) hI)
end ChaosF.Proofs
