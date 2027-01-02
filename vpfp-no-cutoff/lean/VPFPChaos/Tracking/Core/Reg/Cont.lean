module

public import VPFPChaos.Tracking.Core.Reg.Bound
public import VPFPChaos.Tracking.Core.Reg.Param
public import VPFPChaos.Tracking.Core.Kolm.FlowCont

/-!
# Item (6): joint continuity of the `z`-derivatives of the backward test (target T2)

`U s z = ∫ J_a(y,(Φ^w_{s,t} z).1) dW(w)`.  For fixed `z` the map `s ↦ U s z` is continuous on
`[0,t]` by dominated convergence (the integrand is bounded by `trkCR_integrand_bound` and
continuous in `s` by `trkCK_flowMap_continuousOn_s`).  The uniform bounds of all `z`-derivatives
come from `trkCR_bound` (T1), and the parametric lemma `trkCR_param_cont` (item 5) then gives joint
continuity on `[0,t] × Phase`.

Main declaration: `trkCR_cont`, the proof of `trkCK_ContProp`.
-/

@[expose] public section

namespace VPFPChaos.Tracking.Core

open CoulombCutoff MeasureTheory Set
open VPFPChaos.Tracking.S2 VPFPChaos.Tracking.Interface VPFPChaos.Tracking.P3
open scoped NNReal ENNReal

/-- **Target T2.**  Joint continuity on `[0,t] × Phase` of all `z`-derivatives of `U`
(statement `trkCK_ContProp`, (L5) of `Kolm/Hyps.lean`). -/
theorem trkCR_cont {T C₀ ν : ℝ} {E : ℝ → Pos → Pos} (hT : 0 < T) (hν0 : 0 ≤ ν) (hν1 : ν ≤ 1)
    (hE_smooth : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × Pos => E p.1 p.2))
    (hE_bd : ∀ j : ℕ, ∃ M : ℝ, ∀ q ∈ Icc (0 : ℝ) T ×ˢ (univ : Set Pos),
      ‖iteratedFDeriv ℝ j (fun p : ℝ × Pos => E p.1 p.2) q‖ ≤ M)
    (hField : trkS2_FieldData T C₀ E)
    {φ : Pos → ℝ} (hφ : trkP3_Mollifier φ) {a : ℝ} (ha : 0 < a) (y : Pos) (jc : Fin 3)
    {W : Measure C(ℝ≥0, Pos)} [IsProbabilityMeasure W] {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    trkCK_ContProp hField hT hν0 φ a y jc W t := by
  have hS : ∀ z : Phase, ContinuousOn
      (fun s => trkCK_U hField hT.le hν0 φ a y jc W t s z) (Icc 0 t) := by
    intro z
    obtain ⟨M, hM⟩ := trkCR_integrand_bound Flow.trkC_flowSmooth_proved hT hν0 hE_smooth hE_bd
      hField hφ ha y jc 0
    have hEm : Measurable (fun p : ℝ × Pos => E p.1 p.2) := hE_smooth.continuous.measurable
    refine continuousOn_of_dominated (bound := fun _ => M) ?_ ?_ (integrable_const M) ?_
    · intro s hs
      have hsT : s ∈ Icc (0 : ℝ) T := ⟨hs.1, hs.2.trans ht.2⟩
      have htI : t ∈ Icc s T := ⟨hs.2, ht.2⟩
      have hcq : Continuous (fun w : C(ℝ≥0, Pos) => ((w, z) : C(ℝ≥0, Pos) × Phase)) :=
        Continuous.prodMk continuous_id continuous_const
      have hcq' := trkCK_flowMap_continuous hField hT hν0 hν1 hsT htI
      have hflow := hcq'.comp hcq
      have hfst := continuous_fst.comp hflow
      exact ((trkP3_Ja_continuous hφ ha y jc).comp hfst).aestronglyMeasurable
    · intro s hs
      refine ae_of_all _ (fun w => ?_)
      have h0 := (hM w s t hs.1 hs.2 ht.2).2 0 (le_refl 0) z
      rw [norm_iteratedFDeriv_zero] at h0
      exact h0
    · refine ae_of_all _ (fun w => ?_)
      have hJ : Continuous (fun x : Pos => trkP3_Ja φ a y x jc) := trkP3_Ja_continuous hφ ha y jc
      have hc := trkCK_flowMap_continuousOn_s hField hT hν0 hν1 hEm w ht z
      exact hJ.comp_continuousOn (continuous_fst.comp_continuousOn hc)
  have hB := trkCR_bound (W := W) hT hν0 hν1 hE_smooth hE_bd hField hφ ha y jc ht
  intro j
  exact trkCR_param_cont (V := Phase) (Icc 0 t) j
    (fun s z => trkCK_U hField hT.le hν0 φ a y jc W t s z) hS hB

end VPFPChaos.Tracking.Core
