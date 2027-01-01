module

public import VPFPChaos.Tracking.X2.X2Canonical
public import VPFPChaos.Tracking.X2.X2MeshStop
public import VPFPChaos.Tracking.X2.X2MeshAdaptedIntegral
public import VPFPChaos.Tracking.X2.X2SignedStopped
public import VPFPChaos.Tracking.X2.X2MeshPointwise
public import VPFPChaos.Tracking.X2.X2MeshCover
public import VPFPChaos.Tracking.X2.X2CondFatou
public import VPFPChaos.Tracking.X2.X2MeshCondAux
public import VPFPChaos.Tracking.X2.X2MeshPathFacts
public import VPFPChaos.Tracking.X2.X2MeshRateFacts
public import VPFPChaos.Tracking.X2.X2MeshCarreFacts
public import VPFPChaos.Tracking.X2.X2MeshLocalizeGen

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

lemma trkX2_expCut_inv_bound {N : ℕ} {g : Config N → ℝ} {K : ℝ}
    (hg : VPFPChaos.Dynkin.IsC3b g K) (lam : ℝ) (z : Config N) :
    |(trkX2_expCut g lam z)⁻¹| ≤ Real.exp (|lam| * |K|) := by
  have hg0 := hg.bound0 z
  have habs : |lam * g z| ≤ |lam| * |K| := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hg0.trans (le_abs_self K)) (abs_nonneg lam)
  have hlow : -( |lam| * |K|) ≤ lam * g z := neg_le_of_abs_le habs
  change |(Real.exp (lam * g z))⁻¹| ≤ Real.exp (|lam| * |K|)
  have hpos : 0 < Real.exp (lam * g z) := Real.exp_pos _
  rw [abs_inv, abs_of_pos hpos, inv_le_comm₀ hpos (Real.exp_pos _)]
  rw [← Real.exp_neg]
  exact Real.exp_le_exp.mpr hlow

lemma trkX2_rate_continuous_of_genK {N : ℕ} {ν lam : ℝ}
    {g : Config N → ℝ} {rate : Config N → (Fin N → Pos) → ℝ}
    (hgen : ∀ z β, VPFPChaos.Dynkin.genK ν (trkX2_expCut g lam) z β =
      rate z β * trkX2_expCut g lam z)
    (hg : ContDiff ℝ (⊤ : ℕ∞) g) :
    Continuous fun q : Config N × (Fin N → Pos) => rate q.1 q.2 := by
  have hψ : ContDiff ℝ (⊤ : ℕ∞) (trkX2_expCut g lam) :=
    trkX2_expCut_contDiff hg lam
  have hgencont : Continuous fun q : Config N × (Fin N → Pos) =>
      VPFPChaos.Dynkin.genK ν (trkX2_expCut g lam) q.1 q.2 :=
    VPFPChaos.Dynkin.continuous_genK (hψ.of_le (by simp)) ν
  have hψcont : Continuous fun z : Config N => trkX2_expCut g lam z := hψ.continuous
  have hfun : (fun q : Config N × (Fin N → Pos) => rate q.1 q.2) =
      fun q => VPFPChaos.Dynkin.genK ν (trkX2_expCut g lam) q.1 q.2 /
        trkX2_expCut g lam q.1 := by
    funext q
    have hpos : 0 < trkX2_expCut g lam q.1 := Real.exp_pos _
    rw [hgen q.1 q.2]
    field_simp [ne_of_gt hpos]
  rw [hfun]
  exact hgencont.div (hψcont.comp continuous_fst) (fun q => ne_of_gt (Real.exp_pos _))

lemma trkX2_canZ_measurable_nn (I : Interaction) {N : ℕ} (T : ℝ) (hT : 0 < T)
    (μ : Measure (Config N)) (hμ : IsProbabilityMeasure μ)
    (W : Measure C(ℝ≥0, Pos)) (hW : IsWienerMeasure W) (u : ℝ≥0) :
    Measurable fun ω : Config N × Noise N =>
      trkX2_canZ I T hT μ hμ W hW ω (u : ℝ) := by
  by_cases hu : (u : ℝ) ∈ Icc (0 : ℝ) T
  · exact trkX2_canZ_measurable I T hT μ hμ W hW hu
  · have hfun : (fun ω : Config N × Noise N =>
        trkX2_canZ I T hT μ hμ W hW ω (u : ℝ)) = fun _ => 0 := by
      funext ω
      unfold trkX2_canZ
      rw [dif_neg hu]
    rw [hfun]
    exact measurable_const
