module

public import VPFPChaos.Tracking.H2.Close.AsmDefs
public import VPFPChaos.Tracking.H2.Close.AsmTime
public import VPFPChaos.Tracking.H2.Close.StopSys
public import VPFPChaos.Tracking.H2.Identity

/-!
# H2 closing, FinB: pointwise identity for the Dynkin bracket

The bracket `genK ν Ψ_q z b + Ψ'_q z - c Ψ_q z` of the time-dependent Dynkin inequality, with
`b` the regularised force (equal to `trkH2_forceN` on separated configurations) and `c` the
rate, equals `exp(α extPhi)` times the projected flux and source expression.
-/

@[expose] public section

namespace VPFPChaos.Tracking.H2.Close

open CoulombCutoff MeasureTheory Set Filter Classical
open scoped NNReal ENNReal
open VPFPChaos.Tracking.Interface
open VPFPChaos.Tracking.X2
open VPFPChaos.Dynkin
open VPFPChaos.Tracking.H2

/-- On a separated configuration the regularised Dynkin force is the H2 force `trkH2_forceN`. -/
theorem trkH2f_force_eq {N n : ℕ} (hN0 : 0 < N) (hn : 0 < n) {ν : ℝ} (hν : 0 < ν)
    {z : Config n} (hsep : IsSep (trkH2c_I N n hN0 hn ν hν) ((N : ℝ) ^ (-4 : ℝ)) z) (i : Fin n) :
    forceKt (regKernel (trkH2c_I N n hN0 hn ν hν) ((N : ℝ) ^ (-4 : ℝ))) n z i
      = trkH2_forceN N z i := by
  have hρ : (0 : ℝ) < (N : ℝ) ^ (-4 : ℝ) := Real.rpow_pos_of_pos (by exact_mod_cast hN0) _
  rw [forceKt_regKernel, forceReg_eq_force _ hρ ((isSep_iff_perDist _ _ _).1 hsep) i,
    VPFPChaos.Tracking.F1.trkF1_scaledI_force N n hN0 hn ν hν z i]
  rfl

/-- The Dynkin bracket as the weighted flux and source expression (pointwise identity). -/
theorem trkH2f_bracket {φ : Pos → ℝ} (hφ : trkH2_Mollifier φ) {N n k : ℕ} (hN : 1 ≤ N)
    (hk : k ≤ n) {ν t : ℝ} {E : ℝ → Pos → Pos} {u : ℝ → Phase → ℝ} {Gfun : ℝ → Phase → Pos}
    (hB : trkH2_Backward ν t E u Gfun)
    {ψ : (Fin k → Phase) → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (mfun : ℝ → ℝ) (α : ℝ) {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) t) (z : Fin n → Phase)
    (hd : HasDerivAt (fun r : ℝ => trkH2_weightedTest (n := n) hk ψ u mfun t α r z)
      (trkH2a_dPsi hk ψ ν E u mfun t α s z) s) :
    genK ν (trkH2_weightedTest (n := n) hk ψ u mfun t α s) z (fun i : Fin n => trkH2_forceN N z i)
      + trkH2a_dPsi hk ψ ν E u mfun t α s z
      - trkH2_rate φ N E Gfun α s z * trkH2_weightedTest (n := n) hk ψ u mfun t α s z
    = Real.exp (α * trkH2_extPhi k u mfun t s z) *
        (genK ν ψ (trkH2_sub hk z) (trkH2_drift φ (trkH2_a N) N E k s (trkH2_sub hk z))
          + trkH2_fluxAt φ (trkH2_a N) N E hk s ψ z
          + trkH2_psiPre hk ψ z * trkH2_sourceAt φ N ν E k hk α Gfun s z) := by
  have hid := trkH2_weighted_genK_identity hφ hN hk hB hψ mfun α hs z
  have hf : fderiv ℝ (fun r : ℝ => trkH2_weightedTest (n := n) hk ψ u mfun t α r z) s 1
      = trkH2a_dPsi hk ψ ν E u mfun t α s z := by
    rw [hd.hasFDerivAt.fderiv]
    simp
  rw [hf] at hid
  linarith [hid]

end VPFPChaos.Tracking.H2.Close
