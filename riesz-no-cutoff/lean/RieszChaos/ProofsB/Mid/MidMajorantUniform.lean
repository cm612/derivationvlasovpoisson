module
public import RieszChaos.ProofsB.Mid.MidPhysicalCommonMajorant
@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos RieszChaos.N2 MeasureTheory Set Finset
open scoped Interval
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 350000
/-- Fixed-cutoff crude uniform bound for the enlarged physical
majorant, used solely for integrability in the ik projection. -/
theorem mid_majorant_uniform {α s L B c d C₀ : ℝ} {Φ : ℝ→ℝ→Phase→Phase}
    (hL : 0≤L) (hB : 0<B) (hC₀ : 0≤C₀) (i k : Phase) :
    |midCenteredMajorant α Φ s L B c d C₀ i k|≤
      (4:ℝ)^α*∑ j∈Finset.range (shellJ B c),(2*shellA B j)^(-α)*L+
        C₀*L*(shellJ B c:ℝ)*B^(1+d) := by
  have hball (a : ℝ) (ha : 0<a) : |midBallImpulse α Φ s L a i k|≤a^(-α)*L := by
    rw [←Real.norm_eq_abs,midBallImpulse]
    have H := intervalIntegral.norm_integral_le_of_norm_le_const (E:=ℝ) (C:=a^(-α))
      (a:=0) (b:=L) (f:=fun u=>({w : Phase | ‖relPos Φ (s+u) s w i‖≤a}).indicator (fun _=>a^(-α)) k)
      (fun u _=>by
        rw [Real.norm_eq_abs]
        by_cases hk : k∈{w : Phase | ‖relPos Φ (s+u) s w i‖≤a}
        · rw [indicator_of_mem hk,abs_of_nonneg (by positivity)]
        · rw [indicator_of_notMem hk,abs_zero]; positivity)
    simpa [abs_of_nonneg hL] using H
  have hA : |midEnlargedImpulse α Φ s L B c i k|≤(4:ℝ)^α*∑ j∈Finset.range (shellJ B c),(2*shellA B j)^(-α)*L := by
    unfold midEnlargedImpulse
    rw [abs_mul,abs_of_nonneg (by positivity : 0≤(4:ℝ)^α)]
    exact mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans
      (sum_le_sum (fun j _=>hball _ (by positivity [shellA_pos hB j])))) (by positivity)
  unfold midCenteredMajorant
  refine (abs_add_le _ _).trans (add_le_add hA ?_)
  rw [abs_of_nonneg (by positivity : 0≤C₀*L*(shellJ B c:ℝ)*B^(1+d))]
end RieszChaos.ProofsB
