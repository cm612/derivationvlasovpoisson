module

public import RieszChaos.ProofsB.Cut.OuterStep

@[expose] public section
namespace RieszChaos.ProofsB
open Set Filter

theorem cut_outer_rate {N : ℕ} (hN : 1 ≤ N) {r C : ℝ}
    (hr : (N:ℝ)^(-((17:ℝ)/100)) ≤ r) (hr1 : r ≤ 1) (hC : 0 ≤ C) :
    2 * r ^ ((1/10:ℝ) / 2) +
      C * (r ^ (73/1000 - midSubXi/2) + (N:ℝ)^(-(1/1000:ℝ)) + r) ≤
      (2+3*C)*r^cut_outer_power := by
  have hn : 1 ≤ (N:ℝ) := by exact_mod_cast hN
  have hp : 0 < r := lt_of_lt_of_le (by positivity) hr
  have h (a : ℝ) (ha : cut_outer_power ≤ a) :=
    Real.rpow_le_rpow_of_exponent_ge hp hr1 ha
  have hNpow : (N:ℝ)^(-(1/1000:ℝ)) ≤ r^cut_outer_power := by
    refine le_trans ?_ (Real.rpow_le_rpow (by positivity) hr (by unfold cut_outer_power; norm_num))
    rw [← Real.rpow_mul (by positivity : (0:ℝ) ≤ N)]
    exact Real.rpow_le_rpow_of_exponent_le hn (by unfold cut_outer_power; norm_num)
  have h₁ := h (1/10/2) (by unfold cut_outer_power; norm_num)
  have h₂ := h (73/1000-midSubXi/2) (by unfold midSubXi cut_outer_power; norm_num)
  have h₃ := h 1 (by unfold cut_outer_power; norm_num)
  rw [Real.rpow_one] at h₃
  have hh := mul_le_mul_of_nonneg_left (add_le_add (add_le_add h₂ hNpow) h₃) hC
  linarith only [hh,h₁]

theorem cut_outer_split (z : ℝ) (hz : z ∈ Icc (0:ℝ) (17/100)) :
    let d := (73:ℝ)/1000
    let ξ := midSubXi
    let y := cut_sub_independent_split z
    0 < y ∧ 1 - (2 * ξ + d) * z - (1 + d) * y ≤ -(1/1000) ∧
      -1/2 + (1-d-3*ξ/2)*z + (1/2-d)*y ≤ -(1/1000) := by
  obtain ⟨h₁,h₂⟩ := cut_sub_independent_affine z hz
  exact ⟨by unfold cut_sub_independent_split; linarith [hz.2],by linarith,by linarith⟩

end RieszChaos.ProofsB
