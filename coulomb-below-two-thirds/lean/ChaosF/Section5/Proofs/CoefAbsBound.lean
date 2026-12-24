module
public import ChaosF.Section5.Proofs.CoefAbsImpulse

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory

theorem coef_abs_bound {E : Env} {pad Cf cf : ℝ} (hE : E.Good pad Cf cf)
    {N : ℕ} (hε : 0<E.ε N) {h b : ℝ} (hh : 0<h)
    (hb : b∈paddedWindow E.T pad) (hc : b-h∈paddedWindow E.T pad) :
    ∀ z z',0≤coefAbsImpulse E N Cf h b z z' ∧
      coefAbsImpulse E N Cf h b z z'≤charge N*(2/(E.ε N)^2*h)+2*Cf*charge N*h := by
  have hq : 0≤charge N := by unfold charge; positivity
  intro z z'
  unfold coefAbsImpulse
  refine ⟨add_nonneg (mul_nonneg hq (intervalIntegral.integral_nonneg (by linarith) (fun _ _=>norm_nonneg _))) (by positivity [hE.data.C_pos.le]),?_⟩
  have hC (z : Phase) : ContinuousOn (fun u=>E.φ u b z) (Icc (b-h) b) :=
    fun u hu=>(hE.flow.deriv b hb u ((ordConnected_Ioo).out hc hb hu) z).continuousAt.continuousWithinAt
  have hF := ((pointwise_core_cont hE.cut hε).comp_continuousOn ((hC z).fst.sub (hC z').fst)).norm
  have hI : (∫ u in (b-h)..b,‖E.K N ((E.φ u b z).1-(E.φ u b z').1)‖)≤2/(E.ε N)^2*h := by
    calc
      _ ≤ ∫ _ in (b-h)..b,2/(E.ε N)^2 := intervalIntegral.integral_mono_on (by linarith)
        (hF.intervalIntegrable_of_Icc (by linarith)) intervalIntegrable_const
        (fun u _=>by
          let x := (E.φ u b z).1-(E.φ u b z').1
          have hm : 0 < max (E.ε N) ‖x‖ := hε.trans_le (le_max_left _ _)
          exact (cap_core_bound hE.cut hε x).trans
            ((div_le_div_iff_of_pos_left (by norm_num : (0:ℝ)<2) (pow_pos hm 2) (pow_pos hε 2)).2
             (pow_le_pow_left₀ hε.le (le_max_left _ _) 2)))
      _ = _ := by rw [intervalIntegral.integral_const,smul_eq_mul]; ring
  exact add_le_add_left (mul_le_mul_of_nonneg_left hI hq) _

end ChaosF.Proofs
