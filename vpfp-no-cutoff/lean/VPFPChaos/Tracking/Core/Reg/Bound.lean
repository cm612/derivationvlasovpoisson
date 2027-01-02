module

public import VPFPChaos.Tracking.Core.Reg.Compose
public import VPFPChaos.Tracking.Core.Reg.Integral
public import VPFPChaos.Tracking.Core.Kolm.Hyps
public import VPFPChaos.Tracking.Core.Kolm.FlowMeas
public import VPFPChaos.Tracking.Core.Flow.Final

/-!
# Item (4): the uniform derivative bounds of the backward test (`trkCK_BoundProp`, L3)

`U s z = ∫ J_a(y,(Φ^w_{s,t} z).1) dW(w)`.  The integrand has derivatives of orders `0..n` bounded
uniformly (`trkCR_integrand_bound`, using the smoothness of the flow `trkC_flowSmooth_proved`);
differentiation under the probability integral (`trkCR_integral_contDiff`) then gives the bounds
of `U s` for every `s ∈ [0,t]`.

Main declaration: `trkCR_bound`, the proof of `trkCK_BoundProp`.
-/

@[expose] public section

namespace VPFPChaos.Tracking.Core

open CoulombCutoff MeasureTheory Set
open VPFPChaos.Tracking.S2 VPFPChaos.Tracking.Interface VPFPChaos.Tracking.P3
open scoped NNReal ENNReal

/-- **Target T1.**  The uniform bounds of all `z`-derivatives of `U s`, for `s ∈ [0,t]`
(statement `trkCK_BoundProp`, (L3) of `Kolm/Hyps.lean`). -/
theorem trkCR_bound {T C₀ ν : ℝ} {E : ℝ → Pos → Pos} (hT : 0 < T) (hν0 : 0 ≤ ν) (hν1 : ν ≤ 1)
    (hE_smooth : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × Pos => E p.1 p.2))
    (hE_bd : ∀ j : ℕ, ∃ M : ℝ, ∀ q ∈ Icc (0 : ℝ) T ×ˢ (univ : Set Pos),
      ‖iteratedFDeriv ℝ j (fun p : ℝ × Pos => E p.1 p.2) q‖ ≤ M)
    (hField : trkS2_FieldData T C₀ E)
    {φ : Pos → ℝ} (hφ : trkP3_Mollifier φ) {a : ℝ} (ha : 0 < a) (y : Pos) (jc : Fin 3)
    {W : Measure C(ℝ≥0, Pos)} [IsProbabilityMeasure W] {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    trkCK_BoundProp hField hT hν0 φ a y jc W t := by
  intro n
  obtain ⟨M, hM⟩ := trkCR_integrand_bound Flow.trkC_flowSmooth_proved hT hν0 hE_smooth hE_bd hField
    hφ ha y jc n
  refine ⟨M, fun s hs => ?_⟩
  have hs0 : 0 ≤ s := hs.1
  have hst : s ≤ t := hs.2
  have htT : t ≤ T := ht.2
  have hsT : s ∈ Icc (0 : ℝ) T := ⟨hs0, hst.trans htT⟩
  have htI : t ∈ Icc s T := ⟨hst, htT⟩
  have hmeas : ∀ z : Phase, AEStronglyMeasurable
      (fun w : C(ℝ≥0, Pos) => trkP3_Ja φ a y (trkS2_flowMap hField hT.le hν0 w s t z).1 jc) W := by
    intro z
    have hcq : Continuous (fun w : C(ℝ≥0, Pos) => ((w, z) : C(ℝ≥0, Pos) × Phase)) :=
      Continuous.prodMk continuous_id continuous_const
    have hcq' := trkCK_flowMap_continuous hField hT hν0 hν1 hsT htI
    have hflow := hcq'.comp hcq
    have hfst := continuous_fst.comp hflow
    have hc := (trkP3_Ja_continuous hφ ha y jc).comp hfst
    exact hc.aestronglyMeasurable
  have hU := trkCR_integral_contDiff n
    (fun w z => trkP3_Ja φ a y (trkS2_flowMap hField hT.le hν0 w s t z).1 jc)
    M (fun w => (hM w s t hs0 hst htT).1)
    (fun j hj w z => (hM w s t hs0 hst htT).2 j hj z) hmeas
  unfold trkCK_U
  exact hU

end VPFPChaos.Tracking.Core
