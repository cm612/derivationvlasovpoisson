module

public import RieszChaos.ProofsB.InfoGram.ShortFiniteMesh

/-! # A positive logarithmic scale provides the physical mesh and a vanishing error -/

@[expose] public section
namespace RieszChaos.ProofsB
open Set Filter
open scoped Topology

theorem fixed_short_full_mesh_thresholds (m : ℕ→ℕ) (hM : Tendsto m atTop atTop)
    (τ : ℕ→ℝ) (hτ : Tendsto τ atTop (𝓝 0))
    {d ξ E c : ℝ} (hd : 0<d) (hξ : 0<ξ) (hE : 0≤E) (hc : 0<c)
    (hGap : ∀ j,d≤τ j*Real.log (m j:ℝ)) (n : ℕ) :
    ∀ᶠ j in atTop,(n≤m j ∧ 1/(2*(m j:ℝ))≤ξ/4 ∧ (m j:ℝ)^(-(1/2:ℝ))≤τ j) ∧
      c*d/4≤c*(τ j*Real.log (m j:ℝ))/2-E*(τ j)^4 := by
  have hR : Tendsto (fun j=>(m j:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hM
  have hLog : Tendsto (fun j=>Real.log (m j:ℝ)) atTop atTop := Real.tendsto_log_atTop.comp hR
  have hErr : Tendsto (fun j=>E*(τ j)^4) atTop (𝓝 0) := by
    simpa only [zero_pow (by norm_num : (4:ℕ)≠0),mul_zero] using (hτ.pow 4).const_mul E
  have hcd : 0<c*d/4 := by positivity
  filter_upwards [hM.eventually_ge_atTop (max n 2),hR.eventually_ge_atTop (2/ξ),
    hLog.eventually_ge_atTop (max 1 (8/d)),hErr.eventually (eventually_lt_nhds hcd)]
    with j hn hξj hL hj
  let x := Real.log (m j:ℝ)
  have hx : 0<x := zero_lt_one.trans_le ((le_max_left _ _).trans hL)
  have hmp : 0<(m j:ℝ) := by exact_mod_cast (show 0<m j from zero_lt_two.trans_le ((le_max_right _ _).trans hn))
  have hr : x/d≤Real.exp (x/2) := by
    have hh := Real.pow_div_factorial_le_exp (x/2) (by positivity) 2
    have hxd := (div_le_iff₀ hd).mp ((le_max_right _ _).trans hL)
    have hp := mul_le_mul_of_nonneg_right hxd hx.le
    norm_num [Nat.factorial] at hh
    apply (div_le_iff₀ hd).mpr
    nlinarith [mul_le_mul_of_nonneg_right hh hd.le]
  have ht : d/x≤τ j := (div_le_iff₀ hx).mpr (hGap j)
  refine ⟨⟨(le_max_left _ _).trans hn,?_,?_⟩,?_⟩
  · exact (div_le_iff₀ (by positivity)).mpr (by nlinarith only [(div_le_iff₀ hξ).mp hξj])
  · rw [Real.rpow_def_of_pos hmp,show Real.log (m j:ℝ)*(-(1/2:ℝ))= -(x/2) by dsimp [x]; ring,Real.exp_neg]
    exact ((inv_anti₀ (div_pos hx hd) hr).trans_eq (inv_div _ _)).trans ht
  · have h := mul_le_mul_of_nonneg_left (hGap j) hc.le
    linarith

end RieszChaos.ProofsB
