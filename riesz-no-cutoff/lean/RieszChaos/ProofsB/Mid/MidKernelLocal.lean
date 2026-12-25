module

public import RieszChaos.ProofsB.Mid.MidKernelDeriv

@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos RieszChaos.Proofs Set Filter
open scoped Topology
set_option backward.isDefEq.respectTransparency false

/-- Actual cutoff gradient has the original singularity order outside its inner
ball, uniformly in cutoff radius. Inside, the derivative vanishes. -/
theorem mid_regKernel_deriv_local {α : ℝ} (hα : 1<α) {χ : ℝ→ℝ} (hχ : SmoothCutoff χ) :
    ∃ D : ℝ,0≤D ∧ ∀ r : ℝ,0<r→∀ x : Pos,
      ‖fderiv ℝ (regularisedKernel α χ r) x‖≤
        if r≤‖x‖ then D*‖x‖^(-(1+α)) else 0 := by
  obtain ⟨D,hD,H⟩ := mid_regKernel_deriv_scaled hα hχ
  refine ⟨max (D*2^(1+α)) (2+α),by positivity,?_⟩
  intro r hr x
  split_ifs with hx
  · have hx0 : 0<‖x‖ := hr.trans_le hx
    by_cases h2 : ‖x‖≤2*r
    · refine (H r hr x).trans ?_
      -- comparison uses r≥|x|/2
      have hpow' := Real.rpow_le_rpow_of_nonpos (show 0<‖x‖/2 by positivity)
        (show ‖x‖/2≤r by linarith) (show -(1+α)≤0 by linarith)
      rw [Real.div_rpow hx0.le (by norm_num : 0≤(2:ℝ)), Real.rpow_neg (by norm_num : 0≤(2:ℝ))] at hpow'
      have hh := mul_le_mul_of_nonneg_left hpow' hD
      refine hh.trans ?_
      rw [div_inv_eq_mul, show D*(‖x‖^(-(1+α))*2^(1+α))=D*2^(1+α)*‖x‖^(-(1+α)) by ring]
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    · have hev : regularisedKernel α χ r =ᶠ[𝓝 x] rieszKernel α := by
        filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds (lt_of_not_ge h2)] with y hy
        exact rk_regKernel_eq_riesz_of_two_mul_le hχ hr hy.le
      rw [hev.fderiv_eq]
      exact (norm_fderiv_rieszKernel_le hα (norm_pos_iff.mp hx0)).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
  · have hev : regularisedKernel α χ r =ᶠ[𝓝 x] fun _ => (0 : Pos) := by
      filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds (lt_of_not_ge hx)] with y hy
      exact rk_regKernel_eq_zero_of_norm_le hχ hr hy.le
    rw [hev.fderiv_eq]; simp

end RieszChaos.ProofsB
