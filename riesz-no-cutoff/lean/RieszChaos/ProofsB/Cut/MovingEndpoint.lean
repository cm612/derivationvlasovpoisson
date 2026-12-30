module

public import RieszChaos.ProofsB.Cut.MovingWindow

@[expose] public section
namespace RieszChaos.ProofsB
open MeasureTheory Set Filter

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]

theorem cut_param_endpoint {f : ℝ → X → ℝ} (hf : CutParam f)
    {γ : ℝ → X} {s : ℝ} {v : X} (hγ : HasDerivAt γ v s) (a : ℝ) :
    HasDerivAt (fun r => ∫ t in (0:ℝ)..r+a, f t (γ r))
      (f (s+a) (γ s) + ∫ t in (0:ℝ)..s+a, fderiv ℝ (f t) (γ s) v) s := by
  obtain ⟨_,h⟩ := cut_moving_primitive f hf.cont hf.diff hf.der
  have hc : HasDerivAt (fun r => (r+a,γ r)) (1,v) s :=
    ((hasDerivAt_id s).add_const a).prodMk hγ
  have hh := (h (s+a,γ s)).comp_hasDerivAt s hc
  have hj : Continuous (fun t => fderiv ℝ (f t) (γ s)) :=
    hf.der.comp (continuous_id.prodMk continuous_const)
  have hi := hj.intervalIntegrable (μ := volume) 0 (s+a)
  rw [← ContinuousLinearMap.intervalIntegral_apply hi v]
  simpa only [ContinuousLinearMap.coprod_apply,ContinuousLinearMap.toSpanSingleton_apply,
    one_smul,Function.comp_def] using hh

theorem cut_param_window_derivative {f : ℝ → X → ℝ} (hf : CutParam f)
    {γ : ℝ → X} {s : ℝ} {v : X} (hγ : HasDerivAt γ v s) (h : ℝ) :
    HasDerivAt (fun r => ∫ u in (0:ℝ)..h, f (r+u) (γ r))
      (f (s+h) (γ s) - f s (γ s) +
        ∫ u in (0:ℝ)..h, fderiv ℝ (f (s+u)) (γ s) v) s := by
  have hj : Continuous (fun t => fderiv ℝ (f t) (γ s) v) :=
    (hf.der.comp (continuous_id.prodMk continuous_const)).clm_apply continuous_const
  have he (g : ℝ → ℝ) (hg : Continuous g) (r : ℝ) :
      (∫ u in (0:ℝ)..h, g (r+u)) =
      (∫ t in (0:ℝ)..r+h, g t) - ∫ t in (0:ℝ)..r+0, g t := by
    rw [intervalIntegral.integral_comp_add_left,eq_sub_iff_add_eq,add_comm (∫ _ in _.._, _)]
    exact intervalIntegral.integral_add_adjacent_intervals (hg.intervalIntegrable _ _)
      (hg.intervalIntegrable _ _)
  have heq : (fun r => ∫ u in (0:ℝ)..h, f (r+u) (γ r)) = fun r =>
      (∫ t in (0:ℝ)..r+h, f t (γ r)) - ∫ t in (0:ℝ)..r+0, f t (γ r) :=
    funext fun r => he (fun t => f t (γ r)) (hf.cont.comp (continuous_id.prodMk continuous_const)) r
  rw [heq,he _ hj s]
  have hd := (cut_param_endpoint hf hγ h).sub (cut_param_endpoint hf hγ 0)
  convert hd using 1
  simp only [add_zero]
  ring

end RieszChaos.ProofsB
