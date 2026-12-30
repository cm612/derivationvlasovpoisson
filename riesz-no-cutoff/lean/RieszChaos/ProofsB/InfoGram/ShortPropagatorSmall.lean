module

public import RieszChaos.ProofsB.InfoGram.ShortPropagatorNorm

/-! # The true short propagator is uniformly close to identity -/

@[expose] public section
namespace RieszChaos.ProofsB
open MeasureTheory Set

/-- Integrate the bounded generator action on the exact observation
interval, keeping the elapsed time factor. -/
theorem infoGram_short_propagator_small {α T : ℝ} {f : ℝ→Phase→ℝ}
    (D : LinearisedPropagatorData α T f) {M : ℝ} (hM : 0≤M)
    (hGen : ∀ s∈profileTimeInterval T,‖D.Tfam s‖≤M)
    {t : ℝ} (ht : t∈profileTimeInterval T) :
    ‖D.Ufam t 0-1‖≤M*Real.exp (M*(T+1))*t := by
  have hT : 0≤T+1 := ht.1.trans ht.2
  have h0 : (0:ℝ)∈profileTimeInterval T := ⟨le_rfl,hT⟩
  have hU := infoGram_short_propagator_norm hM hT D hGen
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity [ht.1])
  intro x
  change ‖D.Ufam t 0 x-x‖≤_
  rw [D.propagator.integral_eq 0 h0 t ht x,sub_sub_cancel_left,norm_neg]
  have hi := D.propagator.integrable 0 h0 t ht x
  have hBound (s : ℝ) (hs : s∈uIoc (0:ℝ) t) :
      ‖D.Tfam s (D.Ufam s 0 x)‖≤M*Real.exp (M*(T+1))*‖x‖ := by
    rw [uIoc_of_le ht.1] at hs
    have hst : s∈profileTimeInterval T := ⟨hs.1.le,hs.2.trans ht.2⟩
    have H := ((D.Ufam s 0).le_opNorm x).trans
      (mul_le_mul_of_nonneg_right (hU s hst) (norm_nonneg x))
    calc
      _ ≤ ‖D.Tfam s‖*‖D.Ufam s 0 x‖ := (D.Tfam s).le_opNorm _
      _ ≤ M*(Real.exp (M*(T+1))*‖x‖) := mul_le_mul (hGen s hst) H (norm_nonneg _) hM
      _ = _ := by ring
  have H := intervalIntegral.norm_integral_le_of_norm_le_const hBound
  rw [sub_zero,abs_of_nonneg ht.1] at H
  exact H.trans_eq (by ring)

end RieszChaos.ProofsB
