module

public import RieszChaos.ProofsB.Cut.MovingTransport
public import RieszChaos.ProofsB.Cut.MixEnvelope

@[expose] public section
namespace RieszChaos.ProofsB
open Set Filter

/-- Two bounded higher spatial derivatives suffice to pass to the moving score. -/
theorem cut_path_moving_symbol (D : CutTrial) (hm : CutMixture D.α D.T D.g D.flow.Φ D.F)
    {N : ℕ} (hN : 1 ≤ N) (ha : D.a N = velocityScore (D.F N))
    (hd : ∀ t ∈ profileTimeInterval D.T, ContDiff ℝ (⊤ : ℕ∞) (D.F N t))
    (hb : ∀ n : ℕ, 0 < n → ∃ C ≥ 0, ∀ t ∈ profileTimeInterval D.T, ∀ z,
      ‖iteratedFDeriv ℝ n (D.F N t) z‖ ≤ C * D.F N t z) :
    cut_moving_symbol D N := by
  obtain ⟨M,hM,H⟩ := cut_mix_density_decay D hm 0
  let F := fun t => D.F N (flowClamp D.T t)
  have hF (t : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (F t) := hd _ (flowClamp_mem D.hT t)
  have hbound (n : ℕ) (hn : 0 < n) : ∃ C ≥ 0, ∀ t z, ‖iteratedFDeriv ℝ n (F t) z‖ ≤ C := by
    obtain ⟨C,hC,hc⟩ := hb n hn
    refine ⟨C*M,by positivity,?_⟩
    intro t z
    have ht := flowClamp_mem D.hT t
    exact (hc _ ht z).trans (mul_le_mul_of_nonneg_left (by simpa using (H N _ ht z).2) hC)
  obtain ⟨G,hG,hGdiff,_,_,_,_,_,he⟩ := hm.mixture
  have hp (t : ℝ) (z : Phase) : 0 < F t z := by
    have ht := flowClamp_mem D.hT t
    unfold F
    rw [he N _ _ ht]
    exact add_pos_of_nonneg_of_pos
      (mul_nonneg (sub_nonneg.mpr ((cut_mix_rate_mem hN).2.trans (by norm_num))) (hm.nonnegative _ ht z))
      (mul_pos (cut_mix_rate_pos hN) (hG _))
  have hc : Continuous (Function.uncurry F) := by
    let P := profileTimeInterval D.T ×ˢ (univ : Set Phase)
    have hback : ContDiffOn ℝ 1 (fun p : ℝ × Phase => D.flow.Φ 0 p.1 p.2) P :=
      D.flow.characteristic.contDiffOn_backward
    have hg : ContDiffOn ℝ 1 (fun p : ℝ × Phase => G (D.flow.Φ 0 p.1 p.2)) P :=
      (hGdiff.of_le (by norm_num)).comp_contDiffOn hback
    have hcont : ContinuousOn (Function.uncurry (D.F N)) P := by
      apply ((continuousOn_const.mul hm.classical.contDiffOn.continuousOn).add
        (continuousOn_const.mul hg.continuousOn)).congr
      intro q hq
      exact he N q.1 q.2 hq.1
    exact hcont.comp_continuous (((continuous_flowClamp D.T).comp continuous_fst).prodMk continuous_snd)
      (fun p => ⟨flowClamp_mem D.hT _,mem_univ _⟩)
  obtain ⟨B,hB,hb₂⟩ := hbound 2 (by norm_num)
  obtain ⟨C,hC,hb₃⟩ := hbound 3 (by norm_num)
  have h0 := cut_param_bounded_second hc hF hB hb₂
  have h1 : CutParam (fun t => fderiv ℝ (F t)) := by
    refine cut_param_bounded_second h0.der (fun t => (hF t).fderiv_right ?_) hC ?_
    · simp
    intro t z
    rw [norm_iteratedFDeriv_fderiv]
    exact hb₃ t z
  have hi := cut_param_inverse h0 hp
  have hv := cut_param_map h1 cut_velocity_dual_smooth
  unfold cut_moving_symbol
  rw [ha]
  have hscore : (fun t => velocityScore (D.F N) (flowClamp D.T t)) =
      fun t z => (F t z)⁻¹ • cut_velocity_dual (fderiv ℝ (F t) z) := by
    funext t z
    exact cut_moving_score_eq _ _ (hp t z) (h0.diff t)
  rw [hscore]
  exact cut_param_map₂ hi hv (fun p => p.1 • p.2) (contDiff_fst.smul contDiff_snd)

end RieszChaos.ProofsB
