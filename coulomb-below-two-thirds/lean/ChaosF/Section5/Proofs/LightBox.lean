module
public import ChaosF.Section5.Proofs.LightScales

@[expose] public section
namespace ChaosF.Proofs
open Set Filter
open scoped Topology

theorem light_box_eventual (Cf : ℝ) (hCf : 0 < Cf) :
    ∃ N₀ : ℕ,∀ N ≥ N₀,2 ≤ N→logScale N^2+(logScale N^2+Cf+3)*scH N ≤ (N:ℝ)^2 := by
  obtain ⟨Ns,hNs⟩ := eventually_atTop.mp (RepulsiveChaos.StepRest.logPow_rpow_small (Cf+5) 2 1 2 (by norm_num) one_pos)
  refine ⟨Ns,?_⟩
  intro N hN h2
  obtain ⟨hh,_,_,_,_,_,_,hh1,_,_,_,_,_⟩ := future_step_scales N h2
  have hn : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hL : 1 ≤ logScale N := mid_logScale_one_le N h2
  have hL2 : 1 ≤ logScale N^2 := one_le_pow₀ hL
  have he := hNs N hN
  change (Cf+5)*logScale N^2*(N:ℝ)^(-2:ℝ) ≤ 1 at he
  rw [Real.rpow_neg hn.le,show (N:ℝ)^(2:ℝ)=(N:ℝ)^2 by norm_num,←div_eq_mul_inv] at he
  have h := (div_le_one (by positivity : 0 < (N:ℝ)^2)).1 he
  have h1 := mul_le_of_le_one_right (show 0 ≤ logScale N^2+Cf+3 by positivity) hh1
  nlinarith only [h,h1,mul_nonneg (show 0 ≤ Cf+3 by positivity) (sub_nonneg.mpr hL2)]

theorem light_grid_box_eventual (C : ℝ) (hC : 0≤C) :
    ∃ N₀ : ℕ,∀ N≥N₀,2≤N→logScale N^2+C*logScale N^2*scH N≤(N:ℝ)^2 := by
  obtain ⟨Ns,hNs⟩ := eventually_atTop.mp (RepulsiveChaos.StepRest.logPow_rpow_small (1+C) 2 1 2 (by norm_num) one_pos)
  refine ⟨Ns,?_⟩
  intro N hN h2
  obtain ⟨hh,_,_,_,_,_,_,hh1,_,_,_,_,_⟩ := future_step_scales N h2
  have hn : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have he := hNs N hN
  change (1+C)*logScale N^2*(N:ℝ)^(-2:ℝ)≤1 at he
  rw [Real.rpow_neg hn.le,show (N:ℝ)^(2:ℝ)=(N:ℝ)^2 by norm_num,←div_eq_mul_inv] at he
  have h := (div_le_one (by positivity : 0<(N:ℝ)^2)).1 he
  have h1 := mul_le_of_le_one_right (show 0≤C*logScale N^2 by positivity) hh1
  nlinarith only [h,h1]

end ChaosF.Proofs
