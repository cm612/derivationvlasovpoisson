module

public import RieszChaos.Setting.Prelude
public import RieszChaos.ProofsB.RadialMoment

/-! # Uniform integration in velocity for the supercritical Riesz kernel -/

@[expose] public section
namespace RieszChaos.ProofsB
open MeasureTheory Set Filter
open scoped ENNReal Topology

/-- A fixed velocity center controls every preimage radius, even if the
target is only in the closure of the image. -/
private theorem varSup_velocity_center (h : ℝ) (hh : 0 < h) (Y : Pos → Pos)
    (hY : ∀ v w, h/2 * ‖v-w‖ ≤ ‖Y v - Y w‖) (x : Pos) :
    ∃ w : Pos, ∀ v, h/6 * ‖v-w‖ ≤ ‖x-Y v‖ := by
  let d := Metric.infDist x (range Y)
  have hne : (range Y).Nonempty := range_nonempty Y
  by_cases hd : d = 0
  · obtain ⟨s,hmem,hs⟩ := mem_closure_iff_seq_limit.mp
      ((Metric.mem_closure_iff_infDist_zero hne).mpr hd)
    choose u hu using hmem
    have ht : Tendsto (fun n => Y (u n)) atTop (𝓝 x) := by simpa only [hu] using hs
    have hdist : Tendsto (fun n => dist (Y (u n)) x) atTop (𝓝 0) := by
      simpa only [dist_self] using ht.dist (tendsto_const_nhds (x:=x))
    have hcu : CauchySeq u := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      obtain ⟨n,hn⟩ := eventually_atTop.mp ((tendsto_order.mp hdist).2 _ (show 0 < h*ε/4 by positivity))
      refine ⟨n, fun m hm k hk => ?_⟩
      have hmk := (hY (u m) (u k)).trans (by
        simpa only [dist_eq_norm] using dist_triangle (Y (u m)) x (Y (u k)))
      have hlt : h/2 * dist (u m) (u k) < h/2 * ε := by
        rw [dist_eq_norm]
        have hk' : ‖x - Y (u k)‖ < h*ε/4 := by simpa only [dist_eq_norm, norm_sub_rev] using hn k hk
        have hm' : ‖Y (u m) - x‖ < h*ε/4 := by simpa only [dist_eq_norm] using hn m hm
        linarith
      exact lt_of_mul_lt_mul_left hlt (by positivity)
    obtain ⟨w,hw⟩ := cauchySeq_tendsto_of_complete hcu
    refine ⟨w, fun v => ?_⟩
    have hbound : h/2 * ‖v-w‖ ≤ ‖Y v-x‖ := le_of_tendsto_of_tendsto'
      (tendsto_const_nhds.mul ((tendsto_const_nhds.sub hw).norm))
      ((tendsto_const_nhds.sub ht).norm) (fun n => hY v (u n))
    rw [norm_sub_rev x (Y v)]
    exact (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)).trans hbound
  · have hd' : 0 < d := lt_of_le_of_ne Metric.infDist_nonneg (Ne.symm hd)
    obtain ⟨_,⟨w,rfl⟩,hw⟩ := (Metric.infDist_lt_iff hne).mp (show d < 2*d by linarith)
    refine ⟨w, fun v => ?_⟩
    have hv : d ≤ dist x (Y v) := Metric.infDist_le_dist_of_mem (mem_range_self v)
    have htri := dist_triangle (Y v) x (Y w)
    have hscaled : h/2 * ‖v-w‖ ≤ 3 * ‖x-Y v‖ := by
      rw [dist_eq_norm] at hv hw
      rw [dist_comm (Y v) x] at htri
      simp only [dist_eq_norm] at htri
      linarith [hY v w]
    linarith

private theorem varSup_velocity_radial (α : ℝ) (hα : α < 3) :
    (∫⁻ v in Metric.ball (0 : Pos) 1, ENNReal.ofReal (‖v‖ ^ (-α))) < ⊤ := by
  have hi : IntegrableOn (fun v : Pos => ‖v‖ ^ (-α)) (Metric.ball (0 : Pos) 1) := by
    refine (M15.radial_integrable_riesz_ball (p := α/2) (by linarith)).congr ?_
    exact ae_of_all _ fun v => by
      change (‖v‖ ^ (-(2:ℝ))) ^ (α/2) = ‖v‖ ^ (-α)
      rw [← Real.rpow_mul (norm_nonneg _), show -(2:ℝ) * (α/2) = -α by ring]
  rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => Real.rpow_nonneg (norm_nonneg _) _)]
  exact ENNReal.ofReal_lt_top

/-- An inverse Lipschitz bound on the velocity map gives the uniform
time-separation bound for a bounded, subprobability velocity density. -/
theorem varSup_velocity (α : ℝ) (hα : 2 < α ∧ α < 3) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ (h : ℝ), 0 < h → h ≤ 1 →
      ∀ (Y : Pos → Pos), Measurable Y → (∀ v w, h/2 * ‖v-w‖ ≤ ‖Y v - Y w‖) →
      ∀ (x : Pos) (g : Pos → ℝ≥0∞), Measurable g → (∀ v, g v ≤ 1) →
      (∫⁻ v, g v) ≤ 1 →
      (∫⁻ v, g v * (1 + ENNReal.ofReal (‖x - Y v‖ ^ (-α)))) ≤
        C * (ENNReal.ofReal h) ^ (-α) := by
  let K := ∫⁻ v in Metric.ball (0 : Pos) 1, ENNReal.ofReal (‖v‖ ^ (-α))
  let B := ENNReal.ofReal ((1/6 : ℝ) ^ (-α))
  refine ⟨1+B*(K+1),ENNReal.add_lt_top.mpr ⟨ENNReal.one_lt_top,ENNReal.mul_lt_top
    ENNReal.ofReal_lt_top (ENNReal.add_lt_top.mpr ⟨varSup_velocity_radial α hα.2,ENNReal.one_lt_top⟩)⟩,?_⟩
  intro h hh hh₁ Y hYm hY x g hg hcap hmass
  obtain ⟨w,hw⟩ := varSup_velocity_center h hh Y hY x
  let H := (ENNReal.ofReal h) ^ (-α)
  let k (v : Pos) := ENNReal.ofReal (‖v-w‖ ^ (-α))
  have hk : Measurable k := (((continuous_id.sub continuous_const).norm.measurable).pow_const _).ennreal_ofReal
  have hα₀ : -α ≤ 0 := by linarith [hα.1]
  have hH : 1 ≤ H := by
    change 1 ≤ (ENNReal.ofReal h) ^ (-α)
    rw [ENNReal.ofReal_rpow_of_pos hh, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by
      simpa using Real.rpow_le_rpow_of_nonpos hh hh₁ hα₀)
  have hradial :
      (∫⁻ v in Metric.ball w 1, k v) = K := by
    let f : Pos → ℝ≥0∞ := (Metric.ball (0 : Pos) 1).indicator
      (fun v => ENNReal.ofReal (‖v‖ ^ (-α)))
    dsimp only [K]
    rw [← lintegral_indicator measurableSet_ball, ← lintegral_indicator measurableSet_ball]
    calc
      _ = ∫⁻ v, f (v-w) := by
        apply lintegral_congr
        intro v
        have he : v ∈ Metric.ball w 1 ↔ v-w ∈ Metric.ball (0 : Pos) 1 := by
          simp only [Metric.mem_ball, dist_eq_norm, sub_zero]
        by_cases hv : v ∈ Metric.ball w 1
        · simp only [f, k, indicator_of_mem hv, indicator_of_mem (he.mp hv)]
        · simp only [f, indicator_of_notMem hv, indicator_of_notMem (mt he.mpr hv)]
      _ = _ := lintegral_sub_right_eq_self f w
  have hrow : (∫⁻ v, g v*k v) ≤ K+1 := by
    rw [← lintegral_add_compl (μ:=volume) (fun v => g v*k v) (s := Metric.ball w 1) measurableSet_ball]
    apply add_le_add
    · rw [← hradial]
      exact lintegral_mono (fun v => mul_le_of_le_one_left' (hcap v))
    · refine (setLIntegral_mono' measurableSet_ball.compl ?_).trans ((setLIntegral_le_lintegral _ _).trans hmass)
      intro v hv
      have hr : 1 ≤ ‖v-w‖ := by simpa [Metric.mem_ball,dist_eq_norm] using hv
      refine mul_le_of_le_one_right' ?_
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (by simpa using Real.rpow_le_rpow_of_nonpos zero_lt_one hr hα₀)
  have hpoint : ∀ᵐ v : Pos, ENNReal.ofReal (‖x-Y v‖ ^ (-α)) ≤ (B*H)*k v := by
    have hae : ∀ᵐ v : Pos, v ≠ w := by
      apply ae_iff.mpr
      simpa only [not_ne_iff, ofPred_eq_eq_singleton] using (measure_singleton w : volume {w} = 0)
    filter_upwards [hae] with v hv
    have hp : 0 < ‖v-w‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hv)
    have hc := Real.rpow_le_rpow_of_nonpos (mul_pos (by positivity : 0 < h/6) hp)
      (hw v) hα₀
    apply (ENNReal.ofReal_le_ofReal hc).trans_eq
    have hfactor : ENNReal.ofReal ((h/6) ^ (-α)) = B * H := by
      dsimp only [B, H]
      rw [ENNReal.ofReal_rpow_of_pos hh, show h/6 = (1/6:ℝ)*h by ring,
        Real.mul_rpow (by norm_num : (0:ℝ) ≤ 1/6) hh.le,
        ENNReal.ofReal_mul (Real.rpow_nonneg (by norm_num : (0:ℝ) ≤ 1/6) _)]
    rw [Real.mul_rpow (by positivity) hp.le,
      ENNReal.ofReal_mul (Real.rpow_nonneg (by positivity : 0 ≤ h/6) _), hfactor]
  calc
    _ ≤ ∫⁻ v, (g v + (B*H)*(g v*k v)) := by
      apply lintegral_mono_ae
      filter_upwards [hpoint] with v hv
      rw [mul_add, mul_one]
      exact add_le_add le_rfl ((mul_le_mul_right hv _).trans_eq (by ac_rfl))
    _ = (∫⁻ v, g v) + (B*H)*(∫⁻ v, g v*k v) := by
      rw [lintegral_add_left hg, lintegral_const_mul _ (f := fun v => g v*k v) (hg.mul hk)]
    _ ≤ H + (B*H)*(K+1) := add_le_add (hmass.trans hH) (mul_le_mul_right hrow _)
    _ = (1+B*(K+1))*H := by rw [add_mul, one_mul]; ac_rfl

end RieszChaos.ProofsB
