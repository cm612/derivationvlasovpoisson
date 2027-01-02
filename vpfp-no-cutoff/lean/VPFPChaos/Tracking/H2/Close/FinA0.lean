module

public import VPFPChaos.Tracking.H2.Close.AsmDefs
public import VPFPChaos.Tracking.H2.Close.AsmTime
public import VPFPChaos.Tracking.H2.Close.AsmGen
public import VPFPChaos.Tracking.H2.Close.AsmC3
public import VPFPChaos.Tracking.H2.Close.AsmTransfer

/-!
# H2 closing, FinA0: calculus facts for the time-dependent Dynkin application

Fundamental theorem of calculus in the time variable for the weighted test, and the
continuity statements in the `ℝ≥0`-indexed form required by `trkH2c_dynkin_surv_time`.
-/

@[expose] public section

namespace VPFPChaos.Tracking.H2.Close

open CoulombCutoff MeasureTheory Set Filter Classical
open scoped NNReal ENNReal
open VPFPChaos.Tracking.Interface
open VPFPChaos.Dynkin
open VPFPChaos.Tracking.H2

/-- Fundamental theorem of calculus for the weighted test in the time variable. -/
theorem trkH2f_ftc {n k : ℕ} {hk : k ≤ n} {ψ : (Fin k → Phase) → ℝ} {ν t : ℝ}
    {E : ℝ → Pos → Pos} {u : ℝ → Phase → ℝ} (mfun : ℝ → ℝ) (α : ℝ)
    (hd : ∀ z : Fin n → Phase, ∀ s ∈ Ioo (0 : ℝ) t,
      HasDerivAt (fun r => trkH2_weightedTest (n := n) hk ψ u mfun t α r z)
        (trkH2a_dPsi hk ψ ν E u mfun t α s z) s)
    (hcont : ContinuousOn (fun p : ℝ × (Fin n → Phase) =>
      trkH2_weightedTest (n := n) hk ψ u mfun t α p.1 p.2) (Icc (0 : ℝ) t ×ˢ univ))
    (hdc : ContinuousOn (fun p : ℝ × (Fin n → Phase) => trkH2a_dPsi hk ψ ν E u mfun t α p.1 p.2)
      (Icc (0 : ℝ) t ×ˢ univ))
    {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hyt : y ≤ t) (z : Fin n → Phase) :
    trkH2_weightedTest (n := n) hk ψ u mfun t α y z - trkH2_weightedTest (n := n) hk ψ u mfun t α x z
      = ∫ q in x..y, trkH2a_dPsi hk ψ ν E u mfun t α q z := by
  have hc : ContinuousOn (fun r : ℝ => trkH2_weightedTest (n := n) hk ψ u mfun t α r z)
      (Icc x y) :=
    hcont.comp (f := fun r : ℝ => (r, z)) (s := Icc x y)
      (continuous_id.prodMk continuous_const).continuousOn
      (fun r hr => ⟨⟨hx.trans hr.1, hr.2.trans hyt⟩, mem_univ _⟩)
  have hi : IntervalIntegrable (fun q => trkH2a_dPsi hk ψ ν E u mfun t α q z) volume x y := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le hxy]
    exact hdc.comp (f := fun q : ℝ => (q, z)) (s := Icc x y)
      (continuous_id.prodMk continuous_const).continuousOn
      (fun r hr => ⟨⟨hx.trans hr.1, hr.2.trans hyt⟩, mem_univ _⟩)
  have := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hxy hc
    (fun r hr => hd z r ⟨lt_of_le_of_lt hx hr.1, hr.2.trans_le hyt⟩) hi
  rw [this]

end VPFPChaos.Tracking.H2.Close
