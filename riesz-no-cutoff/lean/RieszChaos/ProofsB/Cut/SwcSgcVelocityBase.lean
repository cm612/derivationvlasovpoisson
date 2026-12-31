module

public import RieszChaos.ProofsB.Cut.ChartIndependent
public import RieszChaos.ProofsB.Cut.SwcVelocityIntegral
public import RieszChaos.ProofsB.SignCore.SglPath

@[expose] public section
namespace RieszChaos.ProofsB

open Set Filter
open scoped Topology

set_option maxHeartbeats 500000 in
/-- Independent characteristics have a scaled Lipschitz bound when only
the initial velocity changes. The position remainder keeps the offset. -/
theorem cut_swc_sgc_independent_velocity {α T : ℝ} {f : ℝ → Phase → ℝ}
    (flow : IndependentVlasovFlow α T f) (hf : SgcPath α T f)
    (row : ScalesRow) (hrow : IsSignScaleRow row) :
    ∀ᶠ N : ℕ in atTop, ∀ s ∈ Icc 0 T, ∀ u ∈ Icc 0 (signH row N),
      ∀ z w : Phase, position z = position w →
      let b := signBPrime row N
      let h := signH row N
      let V := velocity z - velocity w
      let Y := independentPath flow.Φ s u z - independentPath flow.Φ s u w
      ‖scalePhase b h Y‖ ≤ 2 * ((h/b) * ‖V‖) ∧
        ‖position Y - u • V‖ ≤ (u/2) * ‖V‖ := by
  obtain ⟨L,hL₀,hL⟩ := hf.field_boundedLipschitz.lipschitz
  let K := max 1 (2*L)
  have hK₀ : 0 ≤ K := zero_le_one.trans (le_max_left _ _)
  have hK (t : ℝ) (ht : t ∈ profileTimeInterval T) (z w : Phase) :
      ‖vlasovField α f t z-vlasovField α f t w‖ ≤ K*‖z-w‖ :=
    Proofs.rk_vlasovField_lipschitz hL₀ (fun a b => hL t ht a b) z w
  have hh : (0 : ℝ) < row.h := by
    rcases hrow with rfl | rfl <;> norm_num [scalesRowSubcritical, scalesRowCoulomb]
  have hlim : Tendsto (fun N : ℕ => signH row N) atTop (𝓝 0) := by
    simpa only [signH, lengthScale, Function.comp_def] using
      (tendsto_rpow_neg_atTop hh).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hlim' : Tendsto (fun N : ℕ => Real.exp (K * signH row N)) atTop (𝓝 1) := by
    simpa using (hlim.const_mul K).rexp
  have hlimA : Tendsto (fun N : ℕ => (2*K) * signH row N) atTop (𝓝 0) := by
    simpa using hlim.const_mul (2*K)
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
      hh.le hh1 hK₀ hK z w u hu
    rw [hzw] at h₀
    exact h₀.trans (mul_le_mul_of_nonneg_right hE (norm_nonneg _))
  let P (r : ℝ) := independentPath flow.Φ s r z
  let Q (r : ℝ) := independentPath flow.Φ s r w
  let U (r : ℝ) := velocity (P r - Q r)
  let D₁ (r : ℝ) := velocity (vlasovField α f (s+r) (P r) - vlasovField α f (s+r) (Q r))
  have hP : ContinuousOn P (Icc 0 u) :=
    continuousOn_independentPath flow.characteristic hs hf.hT.le (hu.2.trans hh1) z
  have hQ : ContinuousOn Q (Icc 0 u) :=
    continuousOn_independentPath flow.characteristic hs hf.hT.le (hu.2.trans hh1) w
  have hU : ContinuousOn U (Icc 0 u) := continuous_snd.comp_continuousOn (hP.sub hQ)
  have hD (r : ℝ) (hr : r ∈ Ico 0 u) : HasDerivWithinAt U (D₁ r) (Ici r) r :=
    (ContinuousLinearMap.snd ℝ Pos Pos).hasFDerivAt.comp_hasDerivWithinAt r
      ((hasDerivWithinAt_independentPath_right flow.characteristic hs hf.hT.le hu.1
        (hu.2.trans hh1) z r hr).sub
       (hasDerivWithinAt_independentPath_right flow.characteristic hs hf.hT.le hu.1
         (hu.2.trans hh1) w r hr))
  have hD₁ (r : ℝ) (hr : r ∈ Ico 0 u) : ‖D₁ r‖ ≤ (2*K)*‖V‖ := by
    have ht : s+r ∈ profileTimeInterval T :=
      ⟨by linarith [hs.1,hr.1],by linarith [hs.2,hr.2,hu.2,hh1]⟩
    have H := S5TwoPreimage.norm_independentPath_sub_le_exp flow.characteristic hs hf.hT.le
      hh.le hh1 hK₀ hK z w r ⟨hr.1,hr.2.le.trans hu.2⟩
    rw [hzw] at H
    have hEr : Real.exp (K*r) ≤ 2 :=
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hr.2.le.trans hu.2) hK₀)).trans he
    exact (show ‖D₁ r‖ ≤ ‖vlasovField α f (s+r) (P r) - vlasovField α f (s+r) (Q r)‖ from le_max_right _ _).trans ((hK _ ht _ _).trans
      ((mul_le_mul_of_nonneg_left (H.trans
        (mul_le_mul_of_nonneg_right hEr (norm_nonneg _))) hK₀).trans_eq (by ring)))
  have hU₀ : U 0 = V := by
    have ht : s ∈ profileTimeInterval T := ⟨hs.1,by linarith [hs.2]⟩
    simp [U,P,Q,V,velocity,independentPath,flow.characteristic.identity _ ht]
  have hV (r : ℝ) (hr : r ∈ Icc 0 u) : ‖velocity (P r - Q r) - V‖ ≤ (1/2:ℝ)*‖V‖ := by
    have H := norm_image_sub_le_of_norm_deriv_right_le_segment hU hD hD₁ r hr
    rw [hU₀,sub_zero] at H
    refine H.trans ?_
    have H₁ := mul_le_mul_of_nonneg_left (hr.2.trans hu.2) (show 0 ≤ 2*K by positivity)
    have H₂ := mul_le_mul_of_nonneg_right (H₁.trans hsmall) (norm_nonneg V)
    nlinarith only [H₂]
  have hrep := cut_swc_position_integral_sub hu.1 hP hQ
    (independentPath_position_eq_integral flow.characteristic hs hf.hT.le hu.1 (hu.2.trans hh1) z)
    (hx.symm ▸ independentPath_position_eq_integral flow.characteristic hs hf.hT.le hu.1 (hu.2.trans hh1) w)
  have herror : ‖position Y-u • V‖ ≤ (u/2)*‖V‖ :=
    (cut_swc_position_integral_error hu.1 (by positivity) hP hQ hrep hV).trans_eq (by ring)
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
