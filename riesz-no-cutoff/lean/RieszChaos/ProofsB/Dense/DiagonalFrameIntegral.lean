module

public import RieszChaos.ProofsB.Dense.DiagonalVolumeIntegral
public import RieszChaos.Proofs.TbVol

/-! # The logarithmic diagonal budget on a common Vlasov frame -/

@[expose] public section
namespace RieszChaos.ProofsB
open MeasureTheory Metric Set Filter
open scoped ENNReal

/-- The time/relative-position/relative-velocity integral is O(t ξ² log m)
at each anchor phase point. Multiplying by the anchor velocity volume
and two short-distance score differences yields the diagonal ξ⁷ factor. -/
theorem dense_diagonal_anchor_integral_of_convolution {τ : ℝ}
    {Φ : ℝ → ℝ → Phase → Phase}
    (hp : ∀ s ∈ Icc 0 τ, ∀ t ∈ Icc 0 τ, ∀ (y v w : Pos) (d : ℝ), 0 < d →
      (∫⁻ z : Pos, ENNReal.ofReal (((d+‖z‖)^2 *
        (d+‖(Φ t s (y+z,v)).1-(Φ t s (y,w)).1‖)^2)⁻¹)) ≤
        ENNReal.ofReal (648*Real.pi/(d+|t-s| *‖v-w‖))) 
    (m ξ t : ℝ) (hm : 2≤m) (hξ : 0<ξ) (hξ1 : ξ≤1) (ht : 0≤t)
    (ht1 : t≤1) (htτ : 2*t≤τ) (y v : Pos) :
    let d := (m^4)⁻¹
    (∫⁻ s in Ioc (0:ℝ) t, ∫⁻ w in ball (0:Pos) (4*ξ), ∫⁻ h in Ioc (0:ℝ) t,
      ∫⁻ z : Pos, ENNReal.ofReal (((d+‖z‖)^2 *
        (d+‖(Φ (s+h) s (y+z,v+w)).1-(Φ (s+h) s (y,v)).1‖)^2)⁻¹)) ≤
      ENNReal.ofReal ((648*224)*Real.pi^2*t*ξ^2*Real.log m) := by
  let d := (m^4)⁻¹
  let μ := volume.restrict (Ioc (0:ℝ) t)
  let ν := volume.restrict (ball (0:Pos) (4*ξ))
  let K : ℝ := 648*Real.pi
  have hK : 0≤K := by dsimp [K]; positivity
  have hlog : 0≤Real.log m := Real.log_nonneg (by linarith)
  have hd : 0<d := by
    dsimp [d]
    have : 0<m := by linarith
    positivity
  have hpoint (s h : ℝ) (hs : s∈Ioc (0:ℝ) t) (hh : h∈Ioc (0:ℝ) t) (w : Pos) :
      (∫⁻ z : Pos, ENNReal.ofReal (((d+‖z‖)^2 *
        (d+‖(Φ (s+h) s (y+z,v+w)).1-(Φ (s+h) s (y,v)).1‖)^2)⁻¹)) ≤
        ENNReal.ofReal K * ENNReal.ofReal ((d+h*‖w‖)⁻¹) := by
    have hS : s∈Icc (0:ℝ) (τ) := ⟨hs.1.le,by linarith [hs.2]⟩
    have hH : s+h∈Icc (0:ℝ) (τ) := ⟨by linarith [hs.1,hh.1],
      by linarith [hs.2,hh.2]⟩
    have H := hp s hS (s+h) hH y (v+w) v d hd
    rw [show s+h-s=h by ring,show v+w-v=w by abel,abs_of_pos hh.1] at H
    rw [← ENNReal.ofReal_mul hK]
    exact H.trans_eq (congrArg ENNReal.ofReal (div_eq_mul_inv _ _))
  have hmuh : Measurable (fun p : Pos × ℝ => ENNReal.ofReal ((d+p.2*‖p.1‖)⁻¹)) := by
    fun_prop
  let F (w : Pos) (h : ℝ) := ENNReal.ofReal ((d+h*‖w‖)⁻¹)
  have hFm (w : Pos) : Measurable (F w) := hmuh.comp (measurable_const.prodMk measurable_id)
  have hIntm : Measurable (fun w => ∫⁻ h,F w h ∂μ) := hmuh.lintegral_prod_right'
  change _ ≤ ENNReal.ofReal ((648*224)*Real.pi^2*t*ξ^2*Real.log m)
  calc
    _ ≤ ∫⁻ _s, ∫⁻ w, ∫⁻ h, ENNReal.ofReal K * F w h ∂μ ∂ν ∂μ := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      apply lintegral_mono
      intro w
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with h hh
      exact hpoint s h hs hh w
    _ = ENNReal.ofReal K * (∫⁻ w, ∫⁻ h,F w h ∂μ ∂ν) * μ univ := by
      simp_rw [lintegral_const_mul _ (hFm _),lintegral_const_mul _ hIntm,lintegral_const]
    _ ≤ ENNReal.ofReal K * ENNReal.ofReal (224*Real.pi*ξ^2*Real.log m) * ENNReal.ofReal t := by
      have hμ : μ univ = ENNReal.ofReal t := by
        simp [μ,Measure.restrict_apply,measurableSet_Ioc,Real.volume_Ioc]
      rw [hμ]
      exact mul_le_mul' (mul_le_mul' le_rfl (dense_diagonal_velocity_lintegral m ξ t hm hξ hξ1 ht ht1)) le_rfl
    _ = _ := by
      rw [← ENNReal.ofReal_mul hK,← ENNReal.ofReal_mul (by positivity)]
      congr 1
      dsimp [K]
      ring

theorem dense_frame_diagonal_anchor_integral {α T L : ℝ} {f : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} (hT : 0<T) (hΦ : IsVlasovFrame α T f Φ)
    (hL : 0≤L)
    (hlip : ∀ s ∈ profileTimeInterval T, ∀ z z' : Phase,
      ‖rieszField α f s z.1-rieszField α f s z'.1‖≤L*phaseDist z z')
    (m ξ t : ℝ) (hm : 2≤m) (hξ : 0<ξ) (hξ1 : ξ≤1) (ht : 0≤t)
    (ht1 : t≤1) (htτ : 2*t≤denseFrameHorizon T L) (y v : Pos) :
    let d := (m^4)⁻¹
    (∫⁻ s in Ioc (0:ℝ) t, ∫⁻ w in ball (0:Pos) (4*ξ), ∫⁻ h in Ioc (0:ℝ) t,
      ∫⁻ z : Pos, ENNReal.ofReal (((d+‖z‖)^2 *
        (d+‖(Φ (s+h) s (y+z,v+w)).1-(Φ (s+h) s (y,v)).1‖)^2)⁻¹)) ≤
      ENNReal.ofReal ((648*224)*Real.pi^2*t*ξ^2*Real.log m) := by
  exact dense_diagonal_anchor_integral_of_convolution
    (dense_frame_two_time_convolution_uniform hT hΦ L hL hlip)
    m ξ t hm hξ hξ1 ht ht1 htτ y v

end RieszChaos.ProofsB
