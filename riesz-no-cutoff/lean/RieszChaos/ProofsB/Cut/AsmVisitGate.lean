module

public import RieszChaos.ProofsB.Cut.AsmTaperJet
public import RieszChaos.ProofsB.SwiGradC

@[expose] public section
namespace RieszChaos.ProofsB

/-- The normalized gate derivative is uniformly bounded and confined to the
late-offset transition, so it supplies the coefficient of the reference visit. -/
theorem cut_asm_gate_deriv_support (D : CutTrial) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 1 ≤ N → ∀ u : ℝ,
      |signm D.row N * deriv (cut_asm_eta_smooth D N) u| ≤
        C*(if 20*signm D.row N < u ∧ u < 40*signm D.row N then 1 else 0) := by
  obtain ⟨M,hM,hb⟩ := swi_se_deriv_bound D.hχ
  refine ⟨M/20,by positivity,?_⟩
  intro N hN u
  let m := signm D.row N
  have hm : 0 < m := swi_m_pos D.row hN
  have harg : HasDerivAt (fun v : ℝ => v/(20*m)) (1/(20*m)) u := by
    simpa only [id_eq] using (hasDerivAt_id u).div_const (20*m)
  have hc : HasDerivAt (smoothExtend D.χ) (deriv (smoothExtend D.χ) (u/(20*m)))
      (u/(20*m)) :=
    ((contDiff_smoothExtend D.hχ).differentiable (by simp)).differentiableAt.hasDerivAt
  have hd := (hc.comp u harg).const_sub 1
  change HasDerivAt (cut_asm_eta_smooth D N) _ u at hd
  rw [hd.deriv]
  change |m*(-(deriv (smoothExtend D.χ) (u/(20*m))*(1/(20*m))))| ≤ _
  have heq : m*(-(deriv (smoothExtend D.χ) (u/(20*m))*(1/(20*m)))) =
      -(deriv (smoothExtend D.χ) (u/(20*m)))/20 := by
    field_simp [hm.ne']
  rw [heq,abs_div,abs_neg,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 20)]
  by_cases hl : 20*m < u
  · by_cases hr : u < 40*m
    · rw [if_pos ⟨hl,hr⟩,mul_one]
      exact div_le_div_of_nonneg_right (hb _) (by norm_num)
    · have h2 : 2 ≤ u/(20*m) := by
        rw [le_div_iff₀ (by positivity)]
        linarith [le_of_not_gt hr]
      rw [if_neg (fun h => hr h.2),swi_se_deriv_of_two_le D.hχ h2,abs_zero,zero_div,mul_zero]
  · have h1 : u/(20*m) ≤ 1 := by
      rw [div_le_iff₀ (by positivity)]
      linarith [le_of_not_gt hl]
    rw [if_neg (fun h => hl h.1),swi_se_deriv_of_le_one D.hχ h1,abs_zero,zero_div,mul_zero]

end RieszChaos.ProofsB
