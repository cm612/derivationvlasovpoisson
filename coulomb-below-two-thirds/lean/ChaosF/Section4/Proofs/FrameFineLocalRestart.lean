module
public import ChaosF.Section4.Proofs.FrameFineMarkerTests
public import ChaosF.Section4.Proofs.FrameFineRestartAlgebra

@[expose] public section
namespace ChaosF.Proofs
open Set Finset Classical ChaosF.S6

/-- Combine the outer marker removal/change and the same-marker restart. -/
theorem frame_fine_outer_local {N : ℕ} (F : Pred) (P : Prof) (A : ℝ) (m : ℕ)
    (a b : ℝ) (Za Zb : Config N) (err budget : ℝ)
    (hSplit : frameFinePi F A m a Za (outMark P N a) (Icc a F.θ)=
      frameFinePi F A m a Za (outMark P N a) (Icc a b)+frameFinePi F A m a Za (outMark P N a) (Icc b F.θ))
    (hCur : |frameFinePi F A m a Za (outMark P N a) (Icc a b)-frameFinePi F A m a Za (fun _=>0) (Icc a b)|≤err)
    (hMark : |frameFinePi F A m a Za (outMark P N a) (Icc b F.θ)-frameFinePi F A m a Za (outMark P N b) (Icc b F.θ)|≤err)
    (hRestart : |frameFinePi F A m a Za (outMark P N b) (Icc b F.θ)-frameFinePi F A m b Zb (outMark P N b) (Icc b F.θ)|≤budget+err) :
    |frameFinePi F A m a Za (outMark P N a) (Icc a F.θ)-frameFinePi F A m a Za (fun _=>0) (Icc a b)-
      frameFinePi F A m b Zb (outMark P N b) (Icc b F.θ)|≤budget+3*err := by
  exact (frame_fine_restart_algebra _ _ _ _ _ _ _ err err 0 (budget+err) hSplit hCur hMark
    (by simp) hRestart).trans_eq (by ring)

/-- Combine the preceding inner marker, the current-step comparison
and the same-marker suffix restart; their omission charges add. -/
theorem frame_fine_inner_local {N : ℕ} (F : Pred) (A : ℝ) (m : ℕ)
    (a b T' : ℝ) (Za Zb : Config N) (Em : ℝ→ℝ) (W err budgetCur budgetSuf : ℝ)
    (hSplit : frameFinePi F A m a Za Em (Icc a T')=
      frameFinePi F A m a Za Em (Icc a b)+frameFinePi F A m a Za Em (Icc b T'))
    (hCurMark : |frameFinePi F A m a Za Em (Icc a b)-frameFinePi F A m a Za (fun _=>0) (Icc a b)|≤err)
    (hSufMark : |frameFinePi F A m a Za Em (Icc b T')-frameFinePi F A m a Za (inMark a b) (Icc b T')|≤err)
    (hCur : |frameFinePi F A m a Za (fun _=>0) (Icc a b)-W|≤budgetCur+err)
    (hSuf : |frameFinePi F A m a Za (inMark a b) (Icc b T')-frameFinePi F A m b Zb (inMark a b) (Icc b T')|≤budgetSuf+err) :
    |frameFinePi F A m a Za Em (Icc a T')-W-frameFinePi F A m b Zb (inMark a b) (Icc b T')|≤
      budgetCur+budgetSuf+4*err := by
  exact (frame_fine_restart_algebra _ _ _ _ _ _ _ err err (budgetCur+err) (budgetSuf+err) hSplit
    hCurMark hSufMark hCur hSuf).trans_eq (by ring)

end ChaosF.Proofs
