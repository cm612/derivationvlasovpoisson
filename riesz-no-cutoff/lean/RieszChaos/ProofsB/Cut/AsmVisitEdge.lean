module

public import RieszChaos.ProofsB.SwiFree
public import RieszChaos.ProofsB.SwiGradC

@[expose] public section
namespace RieszChaos.ProofsB

private theorem cut_asm_visit_scales (row : ScalesRow) (hr : IsSignScaleRow row)
    {N : ℕ} (hN : 1 ≤ N) (W : Pos) :
    let m := signm row N
    let B := predictionRadius row N (signB row N) W
    let ρ := predictionRho row N (signB row N) W
    0 < B ∧ 0 < ρ ∧ 0 < m ∧ m ≤ 1 ∧ m^3 ≤ B ∧ B ≤ m ∧ m^2 ≤ ρ := by
  intro m B ρ
  let θ := predictionTheta row N (signB row N)
  have hm := swi_m_pos row hN
  have hb := swi_signB_pos row hN
  have hp := swi_predictionP_nonneg row hr
  have hθ0 : 0 < θ := predictionTheta_pos row hN hb
  have hθ1 : θ ≤ 1 := swi_theta_le_one row hr hN
  have hρ0 : 0 < ρ := predictionRho_pos row N (signB row N) W hθ0
  have hθρ : θ ≤ ρ := by
    change θ ≤ Real.sqrt ((θ^2+‖W‖^2)/(1+‖W‖^2))
    rw [Real.le_sqrt hθ0.le (by positivity), le_div_iff₀ (by positivity)]
    have ha : θ^2 ≤ 1 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right ha (sq_nonneg ‖W‖)]
  have hbase : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hbase0 : (0:ℝ) < N := by positivity
  have hm1 : m ≤ 1 := by
    change (N:ℝ)^(-(row.m:ℝ)) ≤ 1
    apply Real.rpow_le_one_of_one_le_of_nonpos hbase
    rcases hr with rfl | rfl <;> norm_num [scalesRowSubcritical, scalesRowCoulomb]
  have hcube : m^3 ≤ B := by
    obtain ⟨c,hc,h⟩ := swi_scale_m_cube_le_b row hr
    have hpow := Real.rpow_le_one_of_one_le_of_nonpos hbase (neg_nonpos.mpr hc.le)
    exact (h N hN).trans ((mul_le_of_le_one_left hb.le hpow).trans
      (swi_radius_ge row hN hb hθ1 hp W))
  have hm2 : m^2 ≤ θ := by
    dsimp [m,θ]
    rw [swi_theta_eq_rpow row hN]
    change ((N:ℝ)^(-(row.m:ℝ)))^2 ≤ _
    have hh : ((N:ℝ)^(-(row.m:ℝ)))^2 = (N:ℝ)^(-(row.m:ℝ)*(2:ℝ)) := by
      rw [Real.rpow_mul hbase0.le,Real.rpow_two]
    rw [hh]
    apply Real.rpow_le_rpow_of_exponent_le hbase
    rcases hr with rfl | rfl <;>
      norm_num [predictionP,scalesRowSubcritical,scalesRowCoulomb]
  have hBm : B ≤ m := by
    obtain ⟨c,hc,h⟩ := swi_scale_b_le_m_theta_p row hr
    have hpow := Real.rpow_le_one_of_one_le_of_nonpos hbase (neg_nonpos.mpr hc.le)
    have hb' : signB row N ≤ m * θ ^ predictionP row := (h N hN).trans (by
      calc
        _ ≤ 1 * m * θ ^ predictionP row := by gcongr
        _ = _ := by ring)
    have hθp : θ ^ predictionP row ≤ ρ ^ predictionP row :=
      Real.rpow_le_rpow hθ0.le hθρ hp
    have hb'' := hb'.trans (mul_le_mul_of_nonneg_left hθp hm.le)
    have hp0 : 0 < ρ ^ predictionP row := Real.rpow_pos_of_pos hρ0 _
    change signB row N * ρ ^ (-predictionP row) ≤ m
    rw [Real.rpow_neg hρ0.le, ← div_eq_mul_inv, div_le_iff₀ hp0]
    exact hb''
  exact ⟨predictionRadius_pos row hN hb W,hρ0,hm,hm1,hcube,hBm,hm2.trans hθρ⟩

set_option maxHeartbeats 500000 in
/-- The normalized characteristic edge derivative is bounded by the switch
support and a first relative-velocity moment for Lipschitz reference forces. -/
theorem cut_asm_ref_edge_rel {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    (row : ScalesRow) (hr : IsSignScaleRow row) (K : ℝ) (hK : 0 ≤ K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 1 ≤ N → ∀ Y W g : Pos, ‖g‖ ≤ K*‖Y‖ →
      ∃ D : ℝ,
        HasDerivAt (fun t : ℝ => smoothExtend χ ((1/4:ℝ) *
          switchMinimum row N (Y+t • W) (W+t • g))) D 0 ∧
        signm row N * |D| ≤ C*(if switchMinimum row N Y W ≤ 8 then 1 else 0)*(1+‖W‖) := by
  obtain ⟨M,hM,hbd⟩ := swi_se_deriv_bound hχ
  refine ⟨(M/4)*(6+18*(3*K)+18*|predictionP row| *(3*K)),by positivity,?_⟩
  intro N hN Y W g hg
  let m := signm row N
  let B := predictionRadius row N (signB row N) W
  let ρ := predictionRho row N (signB row N) W
  let τ := switchMinimizer row N Y W
  let E := Y+τ • W
  obtain ⟨hB,hρ,hm,hm1,hcube,hBm,hm2⟩ := cut_asm_visit_scales row hr hN W
  change 0 < B at hB
  change 0 < ρ at hρ
  change 0 < m at hm
  obtain ⟨DF,hDF,hDFb⟩ := swi_minimum_char_deriv row hN
    (swi_theta_le_one row hr hN) Y W g
  have harg := hDF.const_mul (1/4:ℝ)
  have hse : HasDerivAt (smoothExtend χ) (deriv (smoothExtend χ)
      ((1/4:ℝ)*switchMinimum row N (Y+(0:ℝ) • W) (W+(0:ℝ) • g)))
      ((1/4:ℝ)*switchMinimum row N (Y+(0:ℝ) • W) (W+(0:ℝ) • g)) :=
    ((contDiff_smoothExtend hχ).differentiable (by simp)).differentiableAt.hasDerivAt
  have hd := hse.comp 0 harg
  refine ⟨_,hd,?_⟩
  simp only [zero_smul,add_zero] at hd ⊢
  by_cases hs : switchMinimum row N Y W ≤ 8
  · rw [ite_eq_left hs,mul_one]
    have hτ : |τ| ≤ 3*m := swi_minimizer_le_on_support row hN Y W hs
    have hE2 : ‖E‖^2 ≤ 8*B^2 := swi_e_sq_le_of_le row hN Y W hs
    have hE : ‖E‖ ≤ 3*B := by nlinarith [norm_nonneg E]
    have hY : ‖Y‖ ≤ 3*B+3*m*‖W‖ := by
      have heq : Y = E+(-τ) • W := by dsimp [E]; rw [neg_smul]; abel
      calc
        ‖Y‖ = ‖E+(-τ) • W‖ := congrArg norm heq
        _ ≤ ‖E‖+‖(-τ) • W‖ := norm_add_le _ _
        _ ≤ _ := by rw [norm_smul,Real.norm_eq_abs,abs_neg]; gcongr
    have hg' : ‖g‖ ≤ K*(3*B+3*m*‖W‖) :=
      hg.trans (mul_le_mul_of_nonneg_left hY hK)
    have hv : m^2 * ‖g‖ / B ≤ 3*K*(1+‖W‖) := by
      rw [div_le_iff₀ hB]
      calc
        _ ≤ m^2*(K*(3*B+3*m*‖W‖)) := by gcongr
        _ = 3*K*(m^2*B+m^3*‖W‖) := by ring
        _ ≤ 3*K*(1*B+B*‖W‖) := by gcongr <;> nlinarith [sq_nonneg m]
        _ = _ := by ring
    have hρv : m * ‖g‖ / ρ ≤ 3*K*(1+‖W‖) := by
      rw [div_le_iff₀ hρ]
      calc
        _ ≤ m*(K*(3*B+3*m*‖W‖)) := by gcongr
        _ = 3*K*(m*B+m^2*‖W‖) := by ring
        _ ≤ 3*K*(ρ+ρ*‖W‖) := by
          gcongr
          exact (mul_le_mul_of_nonneg_left hBm hm.le).trans (by simpa [pow_two] using hm2)
        _ = _ := by ring
    change |DF+2*τ/m^2| ≤
      2*|τ| *‖E‖*‖g‖/B^2+2*|predictionP row| *‖E‖^2*‖g‖/(ρ*B^2) at hDFb
    have he1 : 2*|τ| *‖E‖*‖g‖/B^2 ≤ 18*m*‖g‖/B := by
      calc
        _ ≤ 2*(3*m)*(3*B)*‖g‖/B^2 := by gcongr
        _ = _ := by field_simp [hB.ne']; ring
    have he2 : 2*|predictionP row| *‖E‖^2*‖g‖/(ρ*B^2) ≤ 18*|predictionP row| *‖g‖/ρ := by
      calc
        _ ≤ 2*|predictionP row| *(3*B)^2*‖g‖/(ρ*B^2) := by gcongr
        _ = _ := by field_simp [hB.ne',hρ.ne']; ring
    have htd : |2*τ/m^2| ≤ 6/m := by
      rw [abs_div,abs_mul,abs_of_nonneg (show (0:ℝ) ≤ 2 by norm_num),abs_of_nonneg (sq_nonneg m)]
      calc
        _ ≤ 2*(3*m)/m^2 := by gcongr
        _ = _ := by field_simp [hm.ne'] <;> ring
    have hsum : |DF| ≤ 6/m + 18*m*‖g‖/B + 18*|predictionP row| *‖g‖/ρ := by
      calc
        |DF| = |(DF+2*τ/m^2)-(2*τ/m^2)| := by ring_nf
        _ ≤ |DF+2*τ/m^2|+|2*τ/m^2| := by
          rw [sub_eq_add_neg, ← abs_neg (2*τ/m^2)]
          exact abs_add_le _ _
        _ ≤ _ := by linarith
    have hD' : m*|DF| ≤ 6+18*(m^2*‖g‖/B)+18*|predictionP row| *(m*‖g‖/ρ) := by
      calc
        _ ≤ m*(6/m+18*m*‖g‖/B+18*|predictionP row| *‖g‖/ρ) := by gcongr
        _ = _ := by field_simp [hm.ne'] <;> ring
    rw [abs_mul,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/4)]
    calc
      _ ≤ M/4*(m*|DF|) := by
        have hh := mul_le_mul_of_nonneg_right (hbd ((1/4:ℝ)*switchMinimum row N Y W))
          (show 0 ≤ m*((1/4:ℝ)*|DF|) by positivity)
        nlinarith
      _ ≤ (M/4)*(6+18*(3*K*(1+‖W‖))+18*|predictionP row| *(3*K*(1+‖W‖))) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        have hb₁ := mul_le_mul_of_nonneg_left hv (show (0:ℝ) ≤ 18 by norm_num)
        have hb₂ := mul_le_mul_of_nonneg_left hρv (show 0 ≤ 18*|predictionP row| by positivity)
        linarith only [hD',hb₁,hb₂]
      _ ≤ (M/4)*(6*(1+‖W‖)+18*(3*K*(1+‖W‖))+
          18*|predictionP row| *(3*K*(1+‖W‖))) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        have hh : (6:ℝ) ≤ 6*(1+‖W‖) := by linarith [norm_nonneg W]
        linarith only [hh]
      _ = _ := by ring
  · rw [ite_eq_right hs,swi_se_deriv_of_two_le hχ (show (2:ℝ) ≤
      (1/4:ℝ)*switchMinimum row N Y W by linarith [lt_of_not_ge hs])]
    simp

end RieszChaos.ProofsB
