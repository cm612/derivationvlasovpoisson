module

public import RieszChaos.ProofsB.Cut.SymMidMomentsBSecond
public import RieszChaos.ProofsB.Cut.SymMidMomentsPFirst
public import RieszChaos.ProofsB.Cut.SymMidMomentsWSecond
public import RieszChaos.ProofsB.Cut.SymRegSeparate

@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos Set

set_option maxHeartbeats 630000 in
theorem cut_sym_n9_moments (D : CutTrial) (R : ℕ→ℝ) (h : cut_sym_data D R)
    {K : Set ℝ} {sc : ℝ→MidScales} (hsc : ShellMidScaleData K sc)
    (hd : ∀ z∈K,(sc z).d=0) :
    UniformShellTimeStarBound K D.T
      (fun z N s=>midRawL2 D.g s
        (pairKernelAverage (N:=N) (cut_sym_Q D R N ((sc z).r N) s)))
      (fun z N=>midSourceB (sc z) N) ∧
    UniformShellTimeStarBound K D.T
      (fun z N s=>midRawL2 D.g s (cut_sym_raw_W D R (N:=N) (sc z) s))
      (fun z N=>midTNormScale (sc z) N) ∧
    UniformShellTimeStarBound K D.T
      (fun z N s=>configL1Norm D.g s (cut_sym_raw_P D R (N:=N) (sc z) s))
      (fun z N=>Real.sqrt ((sc z).h N)*((sc z).r N)^(sc z).d) := by
  have hdα : ∀ z∈K,(sc z).d≤2-(2:ℝ) := by intro z hz; rw [hd z hz]; norm_num
  exact ⟨cut_sym_B_second D R h hsc hdα (fun N {r t} hr ht=>cut_sym_Q_center D R h N hr ht),
    cut_sym_W_second D R h hsc hd (cut_sym_p_center D R h),
    cut_sym_P_first D R h hsc hdα (cut_sym_p_center D R h)⟩

end RieszChaos.ProofsB
