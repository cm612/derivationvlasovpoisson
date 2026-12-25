module
public import ChaosF.Section5.Proofs.LightPairBudget

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Finset Classical ChaosF.S5

/-- Both exterior pieces use the same receiving map and same
conditional law, with no omissions from the source list. -/
theorem light_receive_far {χ : ℝ→ℝ} (hχ : RadialCutoff χ) {E : Env} {pad Cf cf CM : ℝ}
    (hE : E.Good pad Cf cf) {N : ℕ} (hN : 2≤N) (I : Step N) (ht : I.InTime E.T)
    (hh : 0<I.h) (hpad : I.h<pad) (hε : 0<E.ε N)
    (back : Bool) (M : Phase→Phase→Phase) (hM : IsRecv CM M) (w : Config N) (i : Fin N) :
    let μ := RepulsiveChaos.markLaw E.f I.b
    let U := lightKernelImpulse (lightCompactKernel χ (E.K N) I.h) E I back (w i)
    let V := lightKernelImpulse (outForce χ E.ζ (E.ε N) 4) E I back (w i)
    let F := fun z=>M (w i) (lightKernelImpulse (outForce χ E.ζ (E.ε N) (4*I.h)) E I back (w i) z)
    ‖∑ j∈univ.erase i,(F (w j)-∫ z,F z ∂μ)‖≤
      max 1 CM*(‖∑ j∈univ.erase i,(U (w j)-∫ z,U z ∂μ)‖+
                ‖∑ j∈univ.erase i,(V (w j)-∫ z,V z ∂μ)‖) := by
  intro μ U V F
  let L := lightRecvMap hM (w i)
  let Kc := lightCompactKernel χ (E.K N) I.h
  let Kt := outForce χ E.ζ (E.ε N) 4
  let Kf := outForce χ E.ζ (E.ε N) (4*I.h)
  have hK0 := pointwise_core_cont hE.cut hε
  have hrad (r : ℝ) : Continuous (radialForce χ (E.K N) r) :=
    (hχ.smooth.continuous.comp (continuous_norm.div_const _)).smul hK0
  have hKc : Continuous Kc := (hrad 1).sub (hrad I.h)
  have hKt : Continuous Kt := hK0.sub ((hχ.smooth.continuous.comp (continuous_norm.div_const _)).smul hK0)
  have hKtcap (x : Pos) : ‖Kt x‖≤1 := (xt_out_le hχ hE.cut hε (by norm_num : 0<(4:ℝ)) x).2.trans_eq (by norm_num)
  have hKcap (x : Pos) : ‖Kc x‖≤4/(E.ε N)^2 := by
    have hm : 0<max (E.ε N) ‖x‖ := hε.trans_le (le_max_left _ _)
    have h : ‖E.K N x‖≤2/(E.ε N)^2 := (cap_core_bound hE.cut hε x).trans
      ((div_le_div_iff_of_pos_left (by norm_num : (0:ℝ)<2) (pow_pos hm 2) (pow_pos hε 2)).2
        (pow_le_pow_left₀ hε.le (le_max_left _ _) 2))
    have hr (r : ℝ) : ‖radialForce χ (E.K N) r x‖≤2/(E.ε N)^2 := by
      unfold radialForce
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (hχ.range _).1]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hχ.range _).2).trans h
    unfold Kc lightCompactKernel
    exact ((norm_sub_le _ _).trans (add_le_add (hr 1) (hr I.h))).trans_eq (by ring)
  have hiU : Integrable U μ := light_kernel_impulse_integrable hE I ht hh hpad Kc hKc _ (by positivity) hKcap back (w i)
  have hiV : Integrable V μ := light_kernel_impulse_integrable hE I ht hh hpad Kt hKt 1 zero_le_one hKtcap back (w i)
  have hF : lightKernelImpulse Kf E I back (w i)=fun z=>U z+V z := funext (light_far_pair_split hχ hE I ht hε back (w i))
  exact light_received_centered_sum μ (univ.erase i) w (lightKernelImpulse Kf E I back (w i)) U V hF hiU hiV L (max 1 CM)
    (fun z=>(hM.bound _ _).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))) (le_max_of_le_left zero_le_one)

end ChaosF.Proofs
