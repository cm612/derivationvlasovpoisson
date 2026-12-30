module
public import RieszChaos.ProofsB.InfoData.VariantCommonSeries
public import RieszChaos.ProofsB.InfoData.PerturbPhaseDecay

@[expose] public section
namespace RieszChaos.ProofsB
open MeasureTheory

/-- The normalized initial density depends Lipschitz-continuously in
logarithmic sup distance on the bounded background perturbation. -/
theorem w1_variant_initial_log_continuity (L : ℝ)
    (u v : BoundedContinuousFunction Phase ℝ) :
    let P (w : BoundedContinuousFunction Phase ℝ) (z : Phase) :=
      Real.exp (-japaneseBracket z+Real.sin (L*(velocity z) 0)+w z)
    let F (w : BoundedContinuousFunction Phase ℝ) (z : Phase) := P w z/(∫ q,P w q)
    ∀ z,|Real.log (F u z)-Real.log (F v z)|≤2*‖u-v‖ := by
  intro P F z
  let d := ‖u-v‖
  have hd : 0≤d := norm_nonneg _
  have huv (q : Phase) : |u q-v q|≤d := by
    change ‖(u-v) q‖≤‖u-v‖
    exact BoundedContinuousFunction.norm_coe_le_norm _ _
  have hP (w : BoundedContinuousFunction Phase ℝ) : Integrable (P w) := by
    have hc : Continuous (P w) := by
      unfold P
      have hv : Continuous (fun z : Phase=>(velocity z) 0) := by unfold velocity; fun_prop
      exact Real.continuous_exp.comp ((japaneseBracket_continuous.neg.add
        (Real.continuous_sin.comp (continuous_const.mul hv))).add w.continuous)
    refine (w1_perturb_exp_integrable.const_mul (Real.exp (1+‖w‖))).mono' hc.aestronglyMeasurable (ae_of_all _ fun q=>?_)
    rw [Real.norm_eq_abs,abs_of_pos (show 0<P w q by unfold P; positivity),←Real.exp_add]
    apply Real.exp_le_exp.mpr
    have h := BoundedContinuousFunction.norm_coe_le_norm w q
    rw [Real.norm_eq_abs] at h
    linarith [Real.sin_le_one (L*(velocity q) 0),le_abs_self (w q)]
  have hPos (w : BoundedContinuousFunction Phase ℝ) : 0<∫ q,P w q :=
    MeasureTheory.integral_exp_pos (hP w)
  have h₁ : (∫ q,P u q)≤Real.exp d*(∫ q,P v q) := by
    rw [←integral_const_mul]
    apply integral_mono (hP u) ((hP v).const_mul _)
    intro q
    unfold P
    dsimp only
    rw [←Real.exp_add]
    apply Real.exp_le_exp.mpr
    linarith [(abs_le.mp (huv q)).2]
  have h₂ : (∫ q,P v q)≤Real.exp d*(∫ q,P u q) := by
    rw [←integral_const_mul]
    apply integral_mono (hP v) ((hP u).const_mul _)
    intro q
    unfold P
    dsimp only
    rw [←Real.exp_add]
    apply Real.exp_le_exp.mpr
    linarith [(abs_le.mp (huv q)).1]
  have hl₁ := Real.log_le_log (hPos u) h₁
  have hl₂ := Real.log_le_log (hPos v) h₂
  rw [Real.log_mul (Real.exp_pos _).ne' (hPos v).ne',Real.log_exp] at hl₁
  rw [Real.log_mul (Real.exp_pos _).ne' (hPos u).ne',Real.log_exp] at hl₂
  unfold F
  rw [Real.log_div (by unfold P; positivity) (hPos u).ne',Real.log_div (by unfold P; positivity) (hPos v).ne']
  unfold P
  rw [Real.log_exp,Real.log_exp]
  exact abs_le.mpr ⟨by linarith [(abs_le.mp (huv z)).1],by linarith [(abs_le.mp (huv z)).2]⟩

end RieszChaos.ProofsB
