module
public import ChaosF.Section7.Proofs.CurShiftExterior
public import ChaosF.Section6.Proofs.GuardKernel
public import ChaosF.Section7.Proofs.CurReceiverForceMass

@[expose] public section
namespace ChaosF.Proofs
open MeasureTheory Set S6

/-- The difference between the coarse truncation and the current
exterior force is supported at distances at most r. Its inverse-square
bound uses the actual coarse radius R, including at zero. -/
theorem cur_shift_near_kernel {χ ζ : ℝ→ℝ} (hχ : RadialCutoff χ) (hζ : Cutoff ζ)
    {Bs : ℕ→ℝ} {KR : Pos→Pos} {ε r R : ℝ} (hKR : IsTrunc Bs R KR)
    (hε : 0<ε) (hR : 0<R) (hr : 0<r) (hRr : R≤r/16) (hεr : ε≤r/16) :
    let K := fun x=>KR x-outForce χ ζ ε r x
    (∀ x,‖K x‖≤(max 0 (Bs 0)+4)/(R+‖x‖)^2) ∧
    (∀ x,r<‖x‖→K x=0) ∧ (∀ x,‖K x‖≤(max 0 (Bs 0)+4)*(‖x‖^2)⁻¹) := by
  intro K
  have hcap (x : Pos) : ‖K x‖≤(max 0 (Bs 0)+4)/(R+‖x‖)^2 := by
    have h₁ := guard_KR_norm hKR hR x
    have h₂ : ‖outForce χ ζ ε r x‖≤4/(R+‖x‖)^2 := by
      by_cases hx : ‖x‖≤r/4
      · rw [xt_out_zero hχ hr hx,norm_zero]; positivity
      · have hx' : r/4<‖x‖ := lt_of_not_ge hx
        have hp : 0<‖x‖ := lt_trans (by positivity) hx'
        have h := (xt_out_le hχ hζ hε hr x).1
        refine h.trans ?_
        rw [←one_div]
        have hden : (R+‖x‖)^2≤4*‖x‖^2 := by nlinarith [pow_le_pow_left₀ (show 0≤R+‖x‖ by positivity) (show R+‖x‖≤2*‖x‖ by linarith) 2]
        apply (div_le_div_iff₀ (sq_pos_of_pos hp) (sq_pos_of_pos (by positivity))).mpr
        linarith
    exact (norm_sub_le _ _).trans ((add_le_add h₁ h₂).trans_eq (by ring))
  refine ⟨hcap,?_,?_⟩
  · intro x hx
    have hRx : R≤‖x‖ := by linarith
    change KR x-outForce χ ζ ε r x=0
    rw [hKR.outside x hRx,xt_out_eq hχ hζ hε hεr hr (by linarith : r/2≤‖x‖)]
    rw [xt_K_eq,sub_self]
  · intro x
    by_cases hx : x=0
    · subst x
      obtain ⟨g,hg⟩ := hKR.radial
      change ‖KR 0-outForce χ ζ ε r 0‖≤_
      rw [hg,smul_zero,xt_out_zero hχ hr (by rw [norm_zero]; positivity),sub_zero,norm_zero]
      positivity
    · have hn : 0<‖x‖ := norm_pos_iff.mpr hx
      refine (hcap x).trans ?_
      rw [←div_eq_mul_inv]
      exact div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hn) (pow_le_pow_left₀ hn.le (by linarith) 2)

/-- The near force remainder has absolute conditional mass of order r
for every centre and every reference time. -/
theorem cur_shift_near_instant_mass {χ ζ : ℝ→ℝ} (hχ : RadialCutoff χ) (hζ : Cutoff ζ)
    {Bs : ℕ→ℝ} {KR : Pos→Pos} {ε r R : ℝ} (hKR : IsTrunc Bs R KR)
    (hε : 0<ε) (hR : 0<R) (hr : 0<r) (hRr : R≤r/16) (hεr : ε≤r/16)
    {T pad Cf cf : ℝ} {f : ℝ→Phase→ℝ} (hf : RepulsiveChaos.RepulsiveData T pad Cf cf f)
    {t : ℝ} (ht : t∈paddedWindow T pad) (z : Pos) :
    (∫ w : Phase,‖KR (z-w.1)-outForce χ ζ ε r (z-w.1)‖ ∂markLaw f t)≤
      (max 0 (Bs 0)+4)*RepulsiveChaos.rhoBound Cf cf*(3*RepulsiveChaos.ballVol)*r := by
  obtain ⟨hcap,hzero,hpoint⟩ := cur_shift_near_kernel hχ hζ hKR hε hR hr hRr hεr
  exact cur_receiver_near_mass hf ht (fun x=>KR x-outForce χ ζ ε r x)
    (hKR.smooth.continuous.measurable.sub (xt_out_meas hχ hζ hε r)) r (max 0 (Bs 0)+4)
    ((max 0 (Bs 0)+4)/R^2) hr.le (by positivity)
    (fun x=>(hcap x).trans (div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hR)
      (pow_le_pow_left₀ hR.le (by linarith [norm_nonneg x]) 2))) hpoint hzero z

end ChaosF.Proofs
