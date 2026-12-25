module
public import RepulsiveChaos.Fast.Metric.VarianceLower
public import RepulsiveChaos.Stress.Pressure.Dyadic

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [RepulsiveChaos.ProfileFamily]
namespace RepulsiveChaos
open MeasureTheory Set Filter
open scoped ENNReal NNReal Classical Topology

theorem dyadic_scale_exists {R κ D : ℝ} (hκ : 0 < κ) (hκR : κ ≤ R) (hD0 : 0 ≤ D) (hD : D ≤ 4*R) :
    ∃ j : ℕ, j < metricScaleCount R κ ∧ κ+D ≤ (2:ℝ)^j*κ ∧ (2:ℝ)^j*κ ≤ 2*(κ+D) := by
  let x := (κ+D)/κ
  let y := 5*R/κ
  let m : ℕ := ⌈Real.log y/Real.log 2⌉₊
  have hx : 1 ≤ x := (le_div_iff₀ hκ).2 (by linarith)
  have hxy : x ≤ y := (div_le_div_iff_of_pos_right hκ).2 (by linarith)
  have hy : 0 < y := zero_lt_one.trans_le (hx.trans hxy)
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hm : Real.log y/Real.log 2 ≤ (m:ℝ) := Nat.le_ceil _
  have hcap : y ≤ (2:ℝ)^m := by
    apply (Real.log_le_log_iff hy (by positivity)).1
    rw [Real.log_pow]
    exact (div_le_iff₀ hlog).mp hm
  have he : metricScaleCount R κ = m+2 := rfl
  by_cases h : x=1
  · refine ⟨0,by rw [he]; omega,?_,?_⟩
    · have hh := (div_le_iff₀ hκ).mp h.le
      simpa using hh
    · norm_num
      linarith
  · obtain ⟨j,hj,hj₁,hj₂⟩ := pressure_dyadic_select m x (lt_of_le_of_ne hx (Ne.symm h)) (hxy.trans hcap)
    refine ⟨j+1,by rw [he]; omega,(div_le_iff₀ hκ).mp hj₂,?_⟩
    have hh := (lt_div_iff₀ hκ).mp hj₁
    rw [pow_succ]
    linarith

theorem energy_ge_slope_gap {d : ℕ} (hd : 1 ≤ d) :
    ∃ c : ℝ, 0 < c ∧ ∀ {φ : Space d → ℝ}, ConvexLip φ → ∀ (center : Space d) {R κ : ℝ}, 0 < κ → κ ≤ R →
      ∀ {z : Space d}, z ∈ Metric.closedBall center R → ∀ (h : Space d),
        ∀ ξ ∈ Metric.closedBall (0:Space d) 1, ∀ ζ ∈ supportSlopes φ z,
          c*(inner ℝ (ξ-ζ) h)^2 ≤ (κ+supportGap φ center ξ z R)*metricEnergy φ center R κ z h := by
  obtain ⟨c₀,hc₀,hvar⟩ := softmax_variance_lower hd
  refine ⟨c₀/2,by positivity,?_⟩
  intro φ hφ center R κ hκ hκR z hz h ξ hξ ζ hζ
  have hR := hκ.trans_le hκR
  let D := supportGap φ center ξ z R
  have hD := (supportGap_facts hφ center hR.le hz).1 ξ hξ
  obtain ⟨j,hj,hu₁,hu₂⟩ := dyadic_scale_exists hκ hκR hD.1 hD.2
  let u := (2:ℝ)^j*κ
  have hu : 0 < u := by unfold u; positivity
  have hξU : ξ ∈ levelSet φ center z R u := ⟨hξ,by change D ≤ u; linarith⟩
  have hζU := metric_slopes_levelSet hφ center hR.le hz u hu.le hζ
  have hh := hvar hφ center hR hu hz h ξ ζ hξU hζU
  have hderiv := (softmax_derivs hd hφ center hR hu z h).2
  have hnon (k : ℕ) : 0 ≤ quad (softmaxTest φ center R ((2:ℝ)^k*κ)) z h := by
    have hk : 0 < (2:ℝ)^k*κ := by positivity
    rw [(softmax_derivs hd hφ center hR hk z h).2]
    exact mul_nonneg (inv_nonneg.mpr hk.le) (softmax_var_bounds hd hφ center hR hk z h).1
  have hsum : quad (softmaxTest φ center R u) z h ≤ metricEnergy φ center R κ z h := by
    unfold metricEnergy u
    exact Finset.single_le_sum (fun k _ => hnon k) (Finset.mem_range.mpr hj)
  have hE : 0 ≤ metricEnergy φ center R κ z h := Finset.sum_nonneg (fun k _ => hnon k)
  have hV : softmaxVar φ center R u z h ≤ u*metricEnergy φ center R κ z h := by
    rw [hderiv] at hsum
    have h' := mul_le_mul_of_nonneg_left hsum hu.le
    rw [← mul_assoc,mul_inv_cancel₀ hu.ne',one_mul] at h'
    exact h'
  have hmain := hh.trans (hV.trans (mul_le_mul_of_nonneg_right hu₂ hE))
  change c₀/2*(inner ℝ (ξ-ζ) h)^2 ≤ (κ+D)*metricEnergy φ center R κ z h
  linarith only [hmain]

end RepulsiveChaos
