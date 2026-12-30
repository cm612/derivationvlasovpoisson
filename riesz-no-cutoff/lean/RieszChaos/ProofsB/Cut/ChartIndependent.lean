module

public import RieszChaos.ProofsB.Cut.TreePreimage
public import RieszChaos.ProofsB.S5.TwoPreimage.S5TwoPreimageLipschitz

@[expose] public section
namespace RieszChaos.ProofsB
open Set Filter
open scoped Topology

theorem cut_chart_independent_lip {α T : ℝ} {f : ℝ → Phase → ℝ}
    (flow : IndependentVlasovFlow α T f) (hf : BaseProfile α T f)
    (row : ScalesRow) (hrow : IsSignScaleRow row) :
    ∀ᶠ N : ℕ in atTop, ∀ s ∈ Icc 0 T, ∀ u ∈ Icc 0 (signH row N),
      ∀ z z' : Phase, velocity z = velocity z' →
      ‖scalePhase (signBPrime row N) (signH row N)
        (independentPath flow.Φ s u z - independentPath flow.Φ s u z')‖ ≤
        2 * (‖position z - position z'‖ / signBPrime row N) := by
  obtain ⟨K,hK,hL⟩ := exists_vlasovField_lipschitz_base hf
  have hK₀ : 0 ≤ K := zero_le_one.trans hK
  have hh : (0 : ℝ) < row.h := by
    rcases hrow with rfl | rfl <;> norm_num [scalesRowSubcritical, scalesRowCoulomb]
  have hlim : Tendsto (fun N : ℕ => signH row N) atTop (𝓝 0) := by
    simpa only [signH, lengthScale, Function.comp_def] using
      (tendsto_rpow_neg_atTop hh).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hlim' : Tendsto (fun N : ℕ => Real.exp (K * signH row N)) atTop (𝓝 1) := by
    simpa using (hlim.const_mul K).rexp
  filter_upwards [hlim'.eventually (Iic_mem_nhds (by norm_num : (1:ℝ) < 2)),
    eventually_ge_atTop (1:ℕ)] with N he hn
  intro s hs u hu z z' hv
  let a := independentPath flow.Φ s u z - independentPath flow.Φ s u z'
  have hb : 0 < signBPrime row N := lengthScale_pos _ hn
  have hH : 0 < signH row N := lengthScale_pos _ hn
  have hH1 := signH_le_one'' row hrow hn
  have ha : ‖a‖ ≤ 2 * ‖position z - position z'‖ := by
    have h := S5TwoPreimage.norm_independentPath_sub_le_exp flow.characteristic hs hf.hT.le
      hH.le hH1 hK₀ hL z z' u hu
    have he' := (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hu.2 hK₀)).trans
      (show Real.exp (K * signH row N) ≤ 2 from he)
    rw [show ‖z - z'‖ = ‖position z - position z'‖ by
      change max ‖position z - position z'‖ ‖velocity z - velocity z'‖ = _
      rw [hv,sub_self,norm_zero,max_eq_left (norm_nonneg _)]] at h
    exact h.trans (mul_le_mul_of_nonneg_right he' (norm_nonneg _))
  have hp : ‖position a‖ ≤ ‖a‖ := le_max_left _ _
  have hv' : ‖velocity a‖ ≤ ‖a‖ := le_max_right _ _
  rw [norm_scalePhase_eq hb hH, ← mul_div_assoc]
  apply max_le
  · exact div_le_div_of_nonneg_right (hp.trans ha) hb.le
  · rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right
      ((mul_le_of_le_one_left (norm_nonneg _) hH1).trans (hv'.trans ha)) hb.le

end RieszChaos.ProofsB
