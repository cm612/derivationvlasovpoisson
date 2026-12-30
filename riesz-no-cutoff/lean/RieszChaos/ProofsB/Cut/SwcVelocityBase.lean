module

public import RieszChaos.ProofsB.Cut.ChartIndependent

@[expose] public section
namespace RieszChaos.ProofsB

open Set Filter
open scoped Topology

set_option maxHeartbeats 500000 in
/-- Independent characteristics have a scaled Lipschitz bound when only
the initial velocity changes. The position remainder keeps the offset. -/
theorem cut_swc_independent_velocity {α T : ℝ} {f : ℝ → Phase → ℝ}
    (flow : IndependentVlasovFlow α T f) (hf : BaseProfile α T f)
    (row : ScalesRow) (hrow : IsSignScaleRow row) :
    ∀ᶠ N : ℕ in atTop, ∀ s ∈ Icc 0 T, ∀ u ∈ Icc 0 (signH row N),
      ∀ z w : Phase, position z = position w →
      let b := signBPrime row N
      let h := signH row N
      let V := velocity z - velocity w
      let Y := independentPath flow.Φ s u z - independentPath flow.Φ s u w
      ‖scalePhase b h Y‖ ≤ 2 * ((h/b) * ‖V‖) ∧
        ‖position Y - u • V‖ ≤ (u/2) * ‖V‖ := by
  obtain ⟨K,hK,hL⟩ := exists_vlasovField_lipschitz_base hf
  obtain ⟨A,hA,hrem⟩ := cut_tri_independent_remainder hf flow.characteristic hf.hT.le
  have hK₀ : 0 ≤ K := zero_le_one.trans hK
  have hh : (0 : ℝ) < row.h := by
    rcases hrow with rfl | rfl <;> norm_num [scalesRowSubcritical, scalesRowCoulomb]
  have hlim : Tendsto (fun N : ℕ => signH row N) atTop (𝓝 0) := by
    simpa only [signH, lengthScale, Function.comp_def] using
      (tendsto_rpow_neg_atTop hh).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hlim' : Tendsto (fun N : ℕ => Real.exp (K * signH row N)) atTop (𝓝 1) := by
    simpa using (hlim.const_mul K).rexp
  have hlimA : Tendsto (fun N : ℕ => A * signH row N ^ 2) atTop (𝓝 0) := by
    simpa using (hlim.pow 2).const_mul A
  filter_upwards [hlim'.eventually (Iic_mem_nhds (by norm_num : (1 : ℝ) < 2)),
    hlimA.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1/2)),
    eventually_ge_atTop (1 : ℕ)] with N he hsmall hN
  intro s hs u hu z w hx b h V Y
  have hb : 0 < b := lengthScale_pos _ hN
  have hh : 0 < h := lengthScale_pos _ hN
  have hh1 : h ≤ 1 := signH_le_one'' row hrow hN
  have hE : Real.exp (K * u) ≤ 2 :=
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hu.2 hK₀)).trans he
  have hzw : ‖z - w‖ = ‖V‖ := by
    change max ‖position z - position w‖ ‖V‖ = ‖V‖
    rw [hx, sub_self, norm_zero, max_eq_right (norm_nonneg _)]
  have hY : ‖Y‖ ≤ 2 * ‖V‖ := by
    have h₀ := S5TwoPreimage.norm_independentPath_sub_le_exp flow.characteristic hs hf.hT.le
      hh.le hh1 hK₀ hL z w u hu
    rw [hzw] at h₀
    exact h₀.trans (mul_le_mul_of_nonneg_right hE (norm_nonneg _))
  have hrem₀ := hrem s hs u ⟨hu.1, hu.2.trans hh1⟩ z w
  rw [hx, sub_self, zero_add, norm_zero, mul_zero, zero_add] at hrem₀
  have hsmallu : A * u ^ 2 ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu.1 hu.2 2) hA).trans hsmall
  have herror : ‖position Y - u • V‖ ≤ u / 2 * ‖V‖ := by
    refine hrem₀.trans ?_
    have h₁ := mul_le_mul_of_nonneg_left hsmallu (mul_nonneg hu.1 (norm_nonneg V))
    dsimp only [V] at *
    nlinarith only [h₁]
  refine ⟨?_, herror⟩
  rw [norm_scalePhase_eq hb hh]
  have hpos : ‖position Y‖ ≤ 2 * (h * ‖V‖) := by
    refine (norm_le_norm_sub_add (position Y) (u • V)).trans ?_
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hu.1]
    have hv := mul_le_mul_of_nonneg_right hu.2 (norm_nonneg V)
    linarith only [herror,hv,show 0 ≤ h * ‖V‖ from by positivity]
  have hvel : ‖velocity Y‖ ≤ 2 * ‖V‖ := (le_max_right _ _).trans hY
  apply max_le
  · exact (div_le_div_of_nonneg_right hpos hb.le).trans_eq (by ring)
  · rw [div_mul_eq_mul_div]
    exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hvel hh.le) hb.le).trans_eq (by ring)

end RieszChaos.ProofsB
