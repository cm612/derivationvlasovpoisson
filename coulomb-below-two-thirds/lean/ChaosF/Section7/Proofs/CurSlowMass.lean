module
public import ChaosF.Gen.KernelBasic
public import ChaosF.Gen.Defs
public import ChaosF.Setting.Basic
public import RepulsiveChaos.Likelihood.Identity
public import RepulsiveChaos.Step.Exterior.Kernel

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Metric
open RepulsiveChaos (markLaw)
open scoped ENNReal

/-- At one time, the spatial and velocity integrations separate
after bounding the density pointwise. No bound on the centre
velocity is needed. -/
theorem cur_slow_instant_mass {T pad C c : ℝ} {f : ℝ→Phase→ℝ}
    (hf : BaseData T pad C c f) {t : ℝ} (ht : t∈paddedWindow T pad)
    (K : Pos→Pos) (hK : Continuous K) (hKi : Integrable K) (b : ℝ) (hb : 0<b) (z : Phase) :
    (∫ z',‖K (z.1-z'.1)‖*(ball z.2 (4*b)).indicator (fun _=>1) z'.2 ∂markLaw f t) ≤
      C*(∫ x,‖K x‖)*(4*b)^3*RepulsiveChaos.ballVol := by
  classical
  let A := fun x : Pos=>‖K (z.1-x)‖
  let B := (ball z.2 (4*b)).indicator (fun _ : Pos=>(1:ℝ))
  let G := fun w : Phase=>A w.1*B w.2
  have hA : Integrable A := by
    unfold A
    exact hKi.norm.comp_sub_left z.1
  have hB : Integrable B := by
    apply (integrable_indicator_iff measurableSet_ball).mpr
    exact integrableOn_const (measure_ball_lt_top : (volume : Measure Pos) (ball z.2 (4*b)) < ∞).ne
  have hG : Integrable G (volume : Measure Phase) := by
    rw [Measure.volume_eq_prod]
    exact hA.mul_prod hB
  have hG0 (w : Phase) : 0≤G w := mul_nonneg (norm_nonneg _) (by dsimp [B]; rw [Set.indicator_apply]; split <;> norm_num)
  have hfc (w : Phase) : 0≤f t w ∧ f t w≤C := by
    have hp := (hf.positive t ht w).le
    have H := hf.density_derivatives t ht w 0 (by omega)
    rw [norm_iteratedFDeriv_zero,Real.norm_of_nonneg hp] at H
    refine ⟨hp,H.trans ?_⟩
    exact mul_le_of_le_one_right hf.C_pos.le (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hf.c_pos.le) (add_nonneg (norm_nonneg _) (norm_nonneg _))))
  have hGI : Integrable (fun w=>C*G w) := hG.const_mul _
  change (∫ z',G z' ∂markLaw f t)≤_
  rw [gen_markLaw_integral_eq hf.toDensData ht]
  calc
    _ ≤ ∫ w,C*G w := integral_mono_of_nonneg (ae_of_all _ fun w=>mul_nonneg (hfc w).1 (hG0 w))
      hGI (ae_of_all _ fun w=>mul_le_mul_of_nonneg_right (hfc w).2 (hG0 w))
    _ = _ := by
      rw [integral_const_mul]
      unfold G
      rw [Measure.volume_eq_prod,integral_prod_mul]
      have hAi : (∫ x,A x)=∫ x,‖K x‖ := integral_sub_left_eq_self (μ:=volume) (fun x : Pos=>‖K x‖) z.1
      have hBi : (∫ x,B x)=(4*b)^3*RepulsiveChaos.ballVol := by
        unfold B
        rw [integral_indicator measurableSet_ball,integral_const,smul_eq_mul,mul_one]
        unfold RepulsiveChaos.ballVol
        rw [measureReal_def, Measure.restrict_apply_univ, Measure.addHaar_ball volume z.2 (show 0≤4*b by positivity), RepulsiveChaos.finrank_pos, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
        rfl
      rw [hAi,hBi]
      ring

/-- A symmetric, nonnegative instantaneous envelope for the slow
part of the fine work. -/
noncomputable def curSlowInstant (K : Pos→Pos) (b : ℝ) (z z' : Phase) : ℝ :=
  ‖K (z.1-z'.1)‖ * (ball z.2 (4*b)).indicator (fun _=>1) z'.2

theorem cur_slow_instant_meas (K : Pos→Pos) (hK : Continuous K) (b : ℝ) :
    Measurable (Function.uncurry (curSlowInstant K b)) := by
  have hm : Measurable (fun p : Phase×Phase=>dist p.2.2 p.1.2) :=
    (measurable_snd.comp measurable_snd).dist (measurable_snd.comp measurable_fst)
  unfold curSlowInstant Function.uncurry
  have he : (fun p : Phase×Phase=>(ball p.1.2 (4*b)).indicator (fun _ : Pos=>(1:ℝ)) p.2.2) =
      fun p=>if dist p.2.2 p.1.2<4*b then 1 else 0 := by funext p; rfl
  rw [show (fun p : Phase×Phase=>‖K (p.1.1-p.2.1)‖ * (ball p.1.2 (4*b)).indicator (fun _=>1) p.2.2)=
      fun p=>‖K (p.1.1-p.2.1)‖ * (if dist p.2.2 p.1.2<4*b then 1 else 0) by funext p; rfl]
  exact (hK.measurable.comp ((measurable_fst.comp measurable_fst).sub (measurable_fst.comp measurable_snd))).norm.mul
    (measurable_const.piecewise (measurableSet_lt hm measurable_const) measurable_const)

end ChaosF.Proofs
