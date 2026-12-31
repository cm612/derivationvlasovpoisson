module
public import RieszChaos.ProofsB.Cut.SymRegCenter
public import RieszChaos.ProofsB.Cut.SubMixtureIntegral
public import RieszChaos.ProofsB.Cut.PathFlat

@[expose] public section
namespace RieszChaos.ProofsB
open Set MeasureTheory
open scoped Interval

set_option maxHeartbeats 620000 in
theorem cut_sym_p_smooth (D : CutTrial) (R : ℕ → ℝ) (h : cut_sym_data D R)
    (N : ℕ) {r : ℝ} (hr : 0 < r) (l : ℝ) :
    ContDiff ℝ 1 (fun q : ℝ×Phase×Phase => cut_sym_p D R N r l q.1 q.2.1 q.2.2) := by
  let β (t : ℝ) (q : Phase×Phase) := cut_sym_Q D R N r (micClamp D.T t) q.1 q.2
  have hβ : CutParam β := cut_sym_Q_param D R h N hr
  have H := cut_sub_triangular_smooth D (cut_path_flow_all D) β hβ l
  have he (q : ℝ×Phase×Phase) :
      (∫ u in (0:ℝ)..l,(1-u/l) • β (micClamp D.T (q.1+u))
        (D.flow.Φ (micClamp D.T (q.1+u)) q.1 q.2.1,
         D.flow.Φ (micClamp D.T (q.1+u)) q.1 q.2.2)) =
        cut_sym_p D R N r l q.1 q.2.1 q.2.2 := by
    unfold β cut_sym_p micTriKernel
    apply intervalIntegral.integral_congr
    intro u _
    dsimp only
    rw [micClamp_of_mem (micClamp_mem D.hT _),smul_eq_mul]
  simpa only [he] using H

theorem cut_sym_Q_continuousOn (D : CutTrial) (R : ℕ → ℝ) (h : cut_sym_data D R)
    (N : ℕ) {r : ℝ} (hr : 0 < r) :
    ContinuousOn (fun q : ℝ×Phase×Phase => cut_sym_Q D R N r q.1 q.2.1 q.2.2)
      (profileTimeInterval D.T ×ˢ (univ : Set (Phase×Phase))) := by
  apply (cut_sym_Q_param D R h N hr).cont.continuousOn.congr
  intro q hq
  change cut_sym_Q D R N r q.1 q.2.1 q.2.2 =
    cut_sym_Q D R N r (micClamp D.T q.1) q.2.1 q.2.2
  rw [micClamp_of_mem hq.1]

end RieszChaos.ProofsB
