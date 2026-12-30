module

public import RieszChaos.ProofsB.Dense.UniformShortFrame
public import RieszChaos.ProofsB.Dense.FrameConvolution

/-! # The tail used in the radial upper bound is an auxiliary clamped flow -/

@[expose] public section
namespace RieszChaos.ProofsB
open Set MeasureTheory
open scoped ENNReal

/-- Only the earlier time carries the physical density measure.
For the larger rectangle used to upper-bound the lag integral,
the globally defined clamped auxiliary flow suffices. No
assumption is made about the physical solution past T. -/
theorem dense_short_frame_clamped_convolution {T τ : ℝ} {f : ℝ→Phase→ℝ}
    {Φ : ℝ→ℝ→Phase→Phase} (hT : 0 < T) (hτ : 0 < τ) (L : NNReal)
    (hL : ∀ s∈softTimeInterval T,LipschitzWith L (rieszField 2 f s))
    (hShort : τ ≤ 1/(16*max 1 (2*(L:ℝ))))
    (hΦ : CoulombCutoff.IsTimeDepFlow (softFrameVF T f) Φ) :
    ∀ s∈Icc 0 τ,∀ t∈Icc 0 τ,∀ (y v w : Pos) (d : ℝ),0 < d →
      (∫⁻ z : Pos,ENNReal.ofReal (((d+‖z‖)^2 *
        (d+‖(Φ t s (y+z,v)).1-(Φ t s (y,w)).1‖)^2)⁻¹)) ≤
        ENNReal.ofReal (648*Real.pi/(d+|t-s| *‖v-w‖)) := by
  let g (s : ℝ) := f (softTimeClamp T s)
  have hId : ∀ s∈Icc (0:ℝ) τ,∀ z : Phase,Φ s s z=z := fun s _ z=>hΦ.self s z
  have hDer (t : ℝ) (ht : t∈Icc (0:ℝ) τ) (s : ℝ) (hs : s∈Icc (0:ℝ) τ) (z : Phase) :
      HasDerivWithinAt (fun r=>Φ r s z) (vlasovField 2 g t (Φ t s z)) (Icc 0 τ) t :=
    (hΦ.deriv s z t).hasDerivWithinAt
  have hLip (s : ℝ) (hs : s∈Icc (0:ℝ) τ) (z z' : Phase) :
      ‖rieszField 2 g s z.1-rieszField 2 g s z'.1‖ ≤ (L:ℝ)*phaseDist z z' := by
    have H := ((hL (softTimeClamp T s) (softTimeClamp_mem hT s)).dist_le_mul z.1 z'.1)
    rw [dist_eq_norm,dist_eq_norm] at H
    have hdist : ‖z.1-z'.1‖ ≤ phaseDist z z' := by
      change ‖(z-z').1‖ ≤ phaseDist z z'
      unfold phaseDist phaseNorm phaseNormSq
      exact (Real.le_sqrt (norm_nonneg _) (by positivity)).mpr (by linarith [sq_nonneg ‖(z-z').2‖])
    exact H.trans (mul_le_mul_of_nonneg_left hdist L.coe_nonneg)
  have h := dense_frame_relative_position_error_on hτ hId hDer (L:ℝ) L.coe_nonneg hLip
  have hEq : denseFrameHorizon τ (L:ℝ)=τ := min_eq_left hShort
  obtain ⟨_,_,h₁,hRel⟩ := h
  rw [hEq] at h₁ hRel
  exact dense_frame_convolution_of_error h₁ hRel

end RieszChaos.ProofsB
