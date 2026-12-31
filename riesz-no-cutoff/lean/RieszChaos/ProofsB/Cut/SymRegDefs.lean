module

public import RieszChaos.ProofsB.Cut.SymMidTrial
public import RieszChaos.ProofsB.Mid.MidPhysicalData

@[expose] public section
namespace RieszChaos.ProofsB

open RieszChaos.N2
open scoped Interval

noncomputable def cut_sym_raw_P (D : CutTrial) (R : ℕ → ℝ) {N : ℕ} (sc : MidScales) : ConfigObservable N :=
  mshPClamp D.T (sc.h N) (cut_sym_Q D R N (sc.r N)) D.flow.Φ

noncomputable def cut_sym_raw_Z (D : CutTrial) (R : ℕ → ℝ) {N : ℕ} (sc : MidScales) : ConfigObservable N :=
  midRawCorrection (fun t => cut_sym_p D R N (sc.r N) (sc.h N) (micClamp D.T t))
    (midAClamped 2 D.T D.χ (sc.c N) (sc.B N) (sc.nu N) (sc.L N) D.g D.flow.Φ)

noncomputable def cut_sym_raw_W (D : CutTrial) (R : ℕ → ℝ) {N : ℕ} (sc : MidScales) :
    ℝ → Config N → ℝ :=
  fun s X => -midRetainedTerm (cut_sym_p D R N (sc.r N) (sc.h N) s)
    (centredKernel 2 D.g D.χ (sc.B N) (sc.c N) (sc.nu N) D.flow.Φ s s) X

noncomputable def cut_sym_hint (D : CutTrial) (R : ℕ → ℝ) (N : ℕ) (r l s : ℝ) (z w : Phase) : ℝ :=
  ∫ u in (0:ℝ)..l, cut_sym_Q D R N r (micClamp D.T (s+u))
    (D.flow.Φ (micClamp D.T (s+u)) s z) (D.flow.Φ (micClamp D.T (s+u)) s w)

noncomputable def cut_sym_e1_raw (D : CutTrial) (R : ℕ → ℝ) (sc : MidScales) {N : ℕ}
    (s : ℝ) (X : Config N) : ℝ :=
  particleTransportDerivative D.T (D.S N) (cut_sym_raw_P D R sc) s X +
  pairKernelAverage (cut_sym_Q D R N (sc.r N) s) X +
  cut_sym_raw_W D R sc s X

noncomputable def cut_sym_e2_raw (D : CutTrial) (R : ℕ → ℝ) (sc : MidScales) {N : ℕ}
    (s : ℝ) (X : Config N) : ℝ :=
  particleTransportDerivative D.T (D.S N) (cut_sym_raw_Z D R sc) s X -
  cut_sym_raw_W D R sc s X

end RieszChaos.ProofsB
