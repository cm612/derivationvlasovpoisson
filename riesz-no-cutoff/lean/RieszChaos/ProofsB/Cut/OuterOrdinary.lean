module

public import RieszChaos.ProofsB.Cut.OuterPower
public import RieszChaos.ProofsB.Cut.OuterShell
public import RieszChaos.ProofsB.Cut.TrialTransfer
public import RieszChaos.ProofsB.IndGClos
public import RieszChaos.ProofsB.MshKernel
public import RieszChaos.ProofsB.MicTruncLambda

@[expose] public section
namespace RieszChaos.ProofsB
open Set Filter MeasureTheory

set_option maxHeartbeats 650000 in
theorem cut_outer_ordinary (D : CutTrial) (hD : cut_is_score D) (ha : D.α ≤ maxSubcriticalAlpha)
    (hT : IndTarget D.α D.T (73/1000) D.χ D.g D.flow.Φ) :
    cut_outer_dyadic_at D := by
  have hf := hD.1.toBaseProfile
  unfold maxSubcriticalAlpha at ha
  obtain ⟨R,hR,hR1,C,hC,H⟩ := cut_outer_shell
    (ξ := midSubXi) (γ := 17/100) (η := 1/10) (c := 1/1000) (l := 30)
    D.hα.one_lt (by linarith) (by norm_num) (by linarith) (by norm_num)
    D.hχ hf D.frame hT (by unfold midSubXi; norm_num) (by unfold midSubXi; norm_num)
    (by norm_num) (by norm_num) cut_sub_independent_split cut_outer_split
    (Λ := micLambda) (micLambda_contDiff.of_le (by simp))
    (fun x hx => by rw [micLambda_deriv]; exact micPhi_eq_one hx) micLambda_abs_le_two
    (fun x => by rw [micLambda_deriv]; exact ⟨micPhi_nonneg x,micPhi_le_one x⟩)
    (by norm_num) (by unfold midSubXi; norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨R,hR,2+3*C,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (2:ℕ)] with N hN
  intro r hr hrR
  have hn : 1 ≤ N := by omega
  have hpos : 0 < r := lt_of_lt_of_le (by positivity) hr
  have h := H N hN (D.S N) (D.hS N) r hpos hrR hr
  let P := micTruncObs micLambda (r ^ ((1/10:ℝ)/2))
    (mshPClamp (N := N) D.T (r ^ midSubXi) (shellSymmetrisedKernel D.α D.χ r D.g) D.flow.Φ)
  refine ⟨P,(h 0 ⟨le_rfl,D.hT.le⟩).2.1,?_⟩
  intro s hs
  obtain ⟨hbound,_,hM,hE⟩ := h s hs
  have hQ : shellSymmetrisedKernel D.α D.χ r D.g s = cut_outer_kernel D N (r/2) r s := by
    funext z w
    unfold cut_outer_kernel cut_sub_regular_kernel
    rw [hD.2.1 N]
    exact msh_shellSymmetrisedKernel_eq_sub hf.toC2 D.hα D.hχ hpos (profileTimeInterval_subset hs) z w
  refine ⟨?_,?_⟩
  · rw [hD.2.1 N]
    exact indg_microIntegrable_congr (fun z w => congrFun (congrFun hQ z) w) hM
  · unfold cut_sub_stage_error
    rw [hD.2.1 N,← hQ]
    have hP : configSupNorm (P s) ≤ 2*r^((1/10:ℝ)/2) :=
      csSup_le (Set.range_nonempty _) (by rintro _ ⟨Z,rfl⟩; exact hbound Z)
    exact (add_le_add hP hE).trans (cut_outer_rate hn hr (hrR.trans hR1) hC)

end RieszChaos.ProofsB
