module

public import RieszChaos.ProofsB.Cut.OuterChain

@[expose] public section
namespace RieszChaos.ProofsB
open Set Filter MeasureTheory
open scoped Topology

theorem cut_outer_inner {N : ℕ} (hn : 1 ≤ N) :
    0 < cut_sub_middle_radius N ∧ cut_sub_middle_radius N ≤ (N:ℝ)^(-((17:ℝ)/100)) ∧
      (N:ℝ)^(-((17:ℝ)/100)) < 2*cut_sub_middle_radius N := by
  unfold cut_sub_middle_radius
  rw [neg_div]
  apply cut_shell_top_bounds (signRstar_pos scalesRowSubcritical hn)
  have hR : signRstar scalesRowSubcritical N = (N:ℝ)^(-((5612:ℝ)/10000)) := by
    unfold signRstar lengthScale
    congr 1
    norm_num [scalesRowSubcritical]
  rw [hR]
  exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) (by norm_num)

theorem cut_outer_finish (D : CutTrial) (hd : cut_outer_dyadic_at D) (hl : cut_outer_last_at D) :
    cut_sub_independent_input D := by
  classical
  obtain ⟨R₀,hR₀,C,hC,H⟩ := hd
  obtain ⟨B,hB,Hlast⟩ := hl
  have hp : 0 < cut_outer_power := by unfold cut_outer_power; norm_num
  obtain ⟨K,h⟩ := cut_outer_increment (C := C) hp
  obtain ⟨hK,hinc⟩ := h hC
  let E := fun R => B R + K*R^cut_outer_power
  have hE : Tendsto E (𝓝[>] 0) (𝓝 0) := by
    have ht : Tendsto (fun R : ℝ => R^cut_outer_power) (𝓝[>] 0) (𝓝 0) := by
      have hc := (Real.continuous_rpow_const hp.le).continuousWithinAt
        (x := (0:ℝ)) (s := Ioi 0)
      simpa only [ContinuousWithinAt,Real.zero_rpow hp.ne'] using hc
    simpa [E] using hB.add (ht.const_mul K)
  let P := fun (N : ℕ) (R : ℝ) =>
    if hh : cut_outer_step D N (cut_sub_middle_radius N) R (E R) then
      Classical.choose hh else (0 : ConfigObservable N)
  refine ⟨P,E,hE,?_⟩
  filter_upwards [Hlast,self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hR₀)] with R hl hr hR
  have hr' : 0 < R := hr
  have hlim : Tendsto (fun N : ℕ => (N:ℝ)^(-((17:ℝ)/100))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 17/100)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [hl,H,eventually_ge_atTop (1:ℕ),hlim.eventually (gt_mem_nhds hr')]
    with N hl H hn hsmall
  obtain ⟨ha,hb,hc⟩ := cut_outer_inner hn
  have har : cut_sub_middle_radius N ≤ R := hb.trans (le_of_lt hsmall)
  obtain ⟨_,_,hk⟩ := cut_shell_top_bounds ha har
  have hh : cut_outer_step D N (cut_sub_middle_radius N) R (E R) := by
    refine cut_outer_mono (cut_outer_chain D hn hp hK hinc ?_ hl
      (cut_shell_count (cut_sub_middle_radius N) R) ha hc.le har hk) ?_
    · intro a _ hna hra
      have hu := H (2*a) hna (hra.trans (le_of_lt hR))
      rwa [mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)] at hu
    · exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
        (sub_le_self _ (Real.rpow_nonneg ha.le _)) hK)
  dsimp only [P]
  rw [dif_pos hh]
  exact Classical.choose_spec hh

end RieszChaos.ProofsB
