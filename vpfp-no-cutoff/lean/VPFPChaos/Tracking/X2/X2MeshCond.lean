module

public import VPFPChaos.Tracking.X2.X2MeshCondCore2

/-!
# X2: conditional MGF bound for a stabilized cutoff

This file proves the conditional Gaussian MGF bound for a mesh window of the
pathwise martingale of a function `f`, using cutoffs `g n` that agree with `f`
near every point of the good boxes and whose exponential chain-rule rates agree
with the true rate there.  The stopped regularised processes supply the signed
Dynkin identity, and conditional Fatou passes to the limit on the increasing
good events.
-/

@[expose] public section

namespace VPFPChaos.Tracking.X2

open VPFPChaos VPFPChaos.Dynkin VPFPChaos.Tracking VPFPChaos.Tracking.S1 CoulombCutoff MeasureTheory
  ProbabilityTheory Filter Topology Set Classical
open scoped NNReal ENNReal

set_option maxHeartbeats 800000 in
/-- Generic conditional MGF bound for a cutoff family. -/
theorem trkX2_condMGF_cut
    {T C0 m κ L0 ν : ℝ} (hT : 0 < T) (hm : 3 < m) (hκ : 0 < κ)
    (hν : 0 < ν) (hν1 : ν ≤ 1)
    {fIn : Phase → ℝ} {W : Measure C(ℝ≥0, Pos)} {Eref : ℝ → Pos → Pos}
    {γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase}
    (hData : IsData T C0 m κ ν fIn W Eref γ) [hμ0 : IsProbabilityMeasure (initialMeasure fIn)]
    {N : ℕ} (hN : 2 ≤ N) (hRange : InRange L0 ν N)
    (lam : ℝ) (f carre : Config N → ℝ) (Crate : ℝ)
    (hCrate0 : 0 ≤ Crate)
    (hcarre : ∀ z, 0 ≤ carre z ∧ carre z ≤ Crate)
    (hGen_cont : ∀ (n : ℕ) (z : Config N),
      trkX2_OpenBox N (trkX2_cutR n) (trkX2_cutM n) (trkX2_cutρ n) z →
      ContinuousAt (fun z : Config N =>
        VPFPChaos.Dynkin.genK ν f z (forceC N z)) z)
    (hCarre_cont : ∀ (n : ℕ) (z : Config N),
      trkX2_OpenBox N (trkX2_cutR n) (trkX2_cutM n) (trkX2_cutρ n) z →
      ContinuousAt carre z)
    (g : ℕ → Config N → ℝ) (rate : ℕ → Config N → (Fin N → Pos) → ℝ)
    (hg_cont : ∀ n, ContDiff ℝ (⊤ : ℕ∞) (g n))
    (hg_cs : ∀ n, HasCompactSupport (g n))
    (hg_eq : ∀ n z, trkX2_OpenBox N (trkX2_cutR n) (trkX2_cutM n) (trkX2_cutρ n) z →
      g n z = f z)
    (hrate_eq : ∀ n z β, trkX2_OpenBox N (trkX2_cutR n) (trkX2_cutM n) (trkX2_cutρ n) z →
      rate n z β = lam * VPFPChaos.Dynkin.genK ν f z β + ν * lam ^ 2 * carre z)
    (hgen : ∀ n z β, VPFPChaos.Dynkin.genK ν (trkX2_expCut (g n) lam) z β =
      rate n z β * trkX2_expCut (g n) lam z)
    (s t : ℝ) (hs0 : 0 ≤ s) (hst : s ≤ t) (htT : t ≤ T)
    (hcarre_meas : Measurable carre) :
    Integrable (fun ω => Real.exp (lam * trkX2_martWin ν f
        (fun u ω' => trkX2_canZ (wholeI ν hν) T hT
          (Measure.pi fun _ : Fin N => initialMeasure fIn)
          (by infer_instance) W hData.wiener ω' (u : ℝ))
        s t ω)) (sampleLaw N fIn W) ∧
    ((sampleLaw N fIn W)[
        fun ω => Real.exp (lam * trkX2_martWin ν f
          (fun u ω' => trkX2_canZ (wholeI ν hν) T hT
            (Measure.pi fun _ : Fin N => initialMeasure fIn)
            (by infer_instance) W hData.wiener ω' (u : ℝ))
          s t ω) |
        VPFPChaos.Dynkin.filt (U := Config N) (N := N) (Real.toNNReal s)])
      ≤ᵐ[sampleLaw N fIn W] fun _ => Real.exp (ν * lam ^ 2 * Crate * (t - s)) := by
  exact trkX2_meshCond_core2 N T C0 m κ L0 ν hT hm hκ hν hν1 fIn W Eref γ hData (hμ0 := hμ0) hN hRange lam f carre Crate hCrate0 hcarre hGen_cont hCarre_cont g rate hg_cont hg_cs hg_eq hrate_eq hgen s t hs0 hst htT hcarre_meas

end VPFPChaos.Tracking.X2
