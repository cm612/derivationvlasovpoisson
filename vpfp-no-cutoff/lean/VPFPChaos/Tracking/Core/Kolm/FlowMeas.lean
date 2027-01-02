module

public import VPFPChaos.Tracking.Core.Kolm.FlowDet
public import VPFPChaos.Tracking.RefFlowMeas

/-!
# Joint continuity of the fixed-noise flow map in (noise, initial phase)

For `0 ≤ s ≤ t ≤ T` the map `(w, z) ↦ Φ^w_{s,t} z` is continuous on `C(ℝ≥0,Pos) × Phase`,
by the noise continuity of the reference flow (`trkP3_rf_continuous_eval_s`) and the continuity of
the noise increment in the path.  This gives the measurability needed for Fubini in the Markov step.
-/

@[expose] public section

namespace VPFPChaos.Tracking.Core

open CoulombCutoff MeasureTheory Set Filter Topology
open VPFPChaos.Tracking.S2 VPFPChaos.Tracking.P3
open scoped NNReal ENNReal

/-- The fixed-noise flow map is jointly continuous in the noise path and the initial phase. -/
lemma trkCK_flowMap_continuous {T C₀ ν : ℝ} {E : ℝ → Pos → Pos}
    (hField : trkS2_FieldData T C₀ E) (hT : 0 < T) (hν0 : 0 ≤ ν) (hν1 : ν ≤ 1)
    {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) T) (ht : t ∈ Icc s T) :
    Continuous (fun q : C(ℝ≥0, Pos) × Phase => trkS2_flowMap hField hT.le hν0 q.1 s t q.2) := by
  have hc := trkP3_rf_continuous_eval_s hField hT.le hν0 hν1 hs ht
  have hrf : (fun q : C(ℝ≥0, Pos) × Phase => trkP3_rf hField hT.le hν0 q.1 s q.2 t) =
      fun q => trkS2_refFlow hField hT.le hν0 q.1 s q.2 t := by
    funext q
    exact trkP3_rf_eq hField hT.le hν0 q.1 s q.2 t
  rw [hrf] at hc
  have h1 : Continuous fun q : C(ℝ≥0, Pos) × Phase => q.1 t.toNNReal :=
    (continuous_eval_const _).comp continuous_fst
  have h2 : Continuous fun q : C(ℝ≥0, Pos) × Phase => q.1 s.toNNReal :=
    (continuous_eval_const _).comp continuous_fst
  have hnoise : Continuous (fun q : C(ℝ≥0, Pos) × Phase => trkS2_noise ν q.1 s t) := by
    unfold trkS2_noise noiseAt
    have h3 : Continuous fun q : C(ℝ≥0, Pos) × Phase => q.1 t.toNNReal - q.1 s.toNNReal :=
      h1.sub h2
    exact (continuous_const (y := (Real.sqrt (2 * ν) : ℝ))).smul h3
  have hfun : (fun q : C(ℝ≥0, Pos) × Phase => trkS2_flowMap hField hT.le hν0 q.1 s t q.2) =
      fun q => ((trkS2_refFlow hField hT.le hν0 q.1 s q.2 t).1,
        (trkS2_refFlow hField hT.le hν0 q.1 s q.2 t).2 + trkS2_noise ν q.1 s t) := by
    funext q
    unfold trkS2_flowMap
    rw [dite_eq_left_of_eq_true (eq_true ⟨hs, ht⟩)]
  rw [hfun]
  exact ((continuous_fst.comp hc).prodMk ((continuous_snd.comp hc).add hnoise))

end VPFPChaos.Tracking.Core
