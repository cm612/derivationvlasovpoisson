module

public import RieszChaos.ProofsB.Cut.OuterMixScoreLag

@[expose] public section
namespace RieszChaos.ProofsB

open Set MeasureTheory

set_option maxHeartbeats 740000 in
set_option backward.isDefEq.respectTransparency false in
theorem cut_outer_kernel_ssc (D : CutTrial) {N : ℕ} {q : ℝ → Phase → Phase → ℝ} {h C : ℝ}
    (hh : 0 < h) (hC : 0 ≤ C)
    (hB : ∀ t ∈ profileTimeInterval D.T, ∀ z w, |q t z w| ≤ C)
    (hQc : ContinuousOn (fun z : ℝ × Phase × Phase => q z.1 z.2.1 z.2.2)
      (profileTimeInterval D.T ×ˢ univ))
    (hSym : ∀ t z w, q t z w = q t w z)
    (hp : ContDiff ℝ 1 (fun w : ℝ × Phase × Phase => micTriKernel D.T h q D.flow.Φ w.1 w.2.1 w.2.2))
    (hTr : TransportDifferentiable D.T (D.S N) (fun t W =>
      pairKernelAverage (micTriKernel D.T h q D.flow.Φ t) W)) :
    SmoothSymmetricCorrection D.T (D.S N) (mshPClamp D.T h q D.flow.Φ) := by
  let p := micTriKernel D.T h q D.flow.Φ
  let P : ConfigObservable N := mshPClamp D.T h q D.flow.Φ
  have hp' : ContDiffOn ℝ 1 (fun w : ℝ × Phase × Phase => p (micClamp D.T w.1) w.2.1 w.2.2)
      (profileTimeInterval D.T ×ˢ univ) :=
    hp.contDiffOn.congr (fun w hw => by rw [micClamp_of_mem hw.1])
  have hPs : ContDiffOn ℝ 1 (Function.uncurry P) (profileTimeInterval D.T ×ˢ univ) := by
    change ContDiffOn ℝ 1 (fun w : ℝ × Config N => pairKernelAverage (p (micClamp D.T w.1)) w.2) _
    exact cut_sub_pair_average_smooth (p := fun t => p (micClamp D.T t)) hp'
  have hm : Measurable (Function.uncurry P) :=
    msh_mshPClamp_measurable (h := h) (β := q) D.hT D.frame hQc
  have hb : ∃ B ≥ 0, ∀ t ∈ profileTimeInterval D.T, ∀ X, |P t X| ≤ B :=
    msh_mshPClamp_bounded (h := h) (β := q) D.hT D.frame hh hC hB
  have ht : TransportDifferentiable D.T (D.S N) P :=
    msh_mshPClamp_transport (α := D.α) (f := D.g) (h := h) (β := q) D.hT hTr
  refine ⟨⟨hm,hb,ht⟩,hPs,?_⟩
  intro t τ X
  exact msh_pairAvg_perm (p (micClamp D.T t)) (mic_tri_symmetric hSym _) X τ

set_option maxHeartbeats 720000 in
theorem cut_outer_mix_soft_ssc (D : CutTrial)
    (hm : CutMixture D.α D.T D.g D.flow.Φ D.F)
    (ha : ∀ N, D.a N = velocityScore (D.F N)) {N : ℕ} (hN : 1 ≤ N)
    {a r h C : ℝ} (hA : 0 < a) (hAR : a ≤ r) (hh : 0 < h) (hC : 0 ≤ C)
    (hB : ∀ t ∈ profileTimeInterval D.T, ∀ z w,
      |bKernel (cut_outer_soft_pair D N a r) t z w| ≤ C) :
    SmoothSymmetricCorrection D.T (D.S N)
      (mshPClamp D.T h (bKernel (cut_outer_soft_pair D N a r)) D.flow.Φ) := by
  let q := bKernel (cut_outer_soft_pair D N a r)
  have hQc := (cut_outer_mix_soft_kernel_regular D hm ha hN hA hAR).1
  have hQ := cut_outer_mix_soft_kernel_param D hm ha hN hA hAR
  have hp := cut_outer_mix_soft_primitive_smooth D (cut_path_flow_all D) (h := h) hQ
  have hTr := (cut_outer_mix_soft_lag D hm ha hN hA hAR hh).1
  have hSym (t z w) : q t z w = q t w z :=
    add_comm (cut_outer_soft_pair D N a r t z w) (cut_outer_soft_pair D N a r t w z)
  exact cut_outer_kernel_ssc D (q := q) hh hC hB hQc hSym hp hTr

end RieszChaos.ProofsB
