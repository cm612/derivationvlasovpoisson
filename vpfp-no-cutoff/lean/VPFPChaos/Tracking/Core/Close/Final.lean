module

public import VPFPChaos.Tracking.Core.Close.Time
public import VPFPChaos.Tracking.Core.Reg.Bound
public import VPFPChaos.Tracking.Core.Reg.Cont
public import VPFPChaos.Tracking.Core.Kolm.Markov
public import VPFPChaos.Tracking.Core.Kolm.Backward
public import VPFPChaos.Tracking.BackwardRefData

/-!
# Assembly of the backward core from its analytic inputs

`trkCL_backwardCore_of_hyps` builds `trkP3_BackwardCore` from: the Markov property (proved in
`Kolm/Markov.lean`), the generator expansion `trkCK_GenProp` (hypothesis), the joint `C²`
regularity (hypothesis `hC2`), and the bounds and continuity (proved in `Reg/`).  The `pde`
field comes from `trkCK_pde_of_hyps`; the `phase_reg` field from `trkCK_BoundProp` with `n = 3`.

Main declarations: `trkCL_backwardCore_of_hyps`, `trkCL_backwardCore_of_RefData_cond`.
-/

@[expose] public section

namespace VPFPChaos.Tracking.Core

open CoulombCutoff MeasureTheory Set Filter Topology
open VPFPChaos.Tracking.S2 VPFPChaos.Tracking.Interface VPFPChaos.Tracking.P3
open scoped NNReal ENNReal InnerProductSpace

variable {T C₀ ν : ℝ} {E : ℝ → Pos → Pos}

/-- The backward core from the analytic inputs, for one fixed time `t ∈ [0,T]`. -/
theorem trkCL_backwardCore_of_hyps {φ : Pos → ℝ} {a : ℝ} {y : Pos} {jc : Fin 3}
    {W : Measure C(ℝ≥0, Pos)} {t : ℝ} (hT : 0 < T) (hν0 : 0 ≤ ν) (hν1 : ν ≤ 1)
    (hE_smooth : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × Pos => E p.1 p.2))
    (hE_bd : ∀ j : ℕ, ∃ M : ℝ, ∀ q ∈ Icc (0 : ℝ) T ×ˢ (univ : Set Pos),
      ‖iteratedFDeriv ℝ j (fun p : ℝ × Pos => E p.1 p.2) q‖ ≤ M)
    (hField : trkS2_FieldData T C₀ E) (hφ : trkP3_Mollifier φ) (ha : 0 < a)
    (hW : IsWienerMeasure W) (hG : trkCK_GenProp hField hT hν0 W)
    (ht : t ∈ Icc (0 : ℝ) T)
    (hC2 : ContDiffOn ℝ 2 (fun p : ℝ × Phase => trkCK_U hField hT.le hν0 φ a y jc W t p.1 p.2)
      (Icc 0 t ×ˢ univ)) :
    trkP3_BackwardCore ν t E (fun s z => trkCK_U hField hT.le hν0 φ a y jc W t s z) := by
  have := hW.isProbabilityMeasure
  have hEc : Continuous (fun p : ℝ × Pos => E p.1 p.2) := hE_smooth.continuous
  have hEm : Measurable (fun p : ℝ × Pos => E p.1 p.2) := hEc.measurable
  have hM := trkCK_markov_proved hField hT hν0 hν1 hEm hφ ha y jc hW t
  have hB := trkCR_bound (W := W) hT hν0 hν1 hE_smooth hE_bd hField hφ ha y jc ht
  have hC := trkCR_cont (W := W) hT hν0 hν1 hE_smooth hE_bd hField hφ ha y jc ht
  refine ⟨hC2, ?_, ?_⟩
  · intro s hs z
    have h := trkCK_pde_of_hyps hT hν0 ht.1 ht.2 hEc hField hM hG hB hC s hs z
    unfold trkCK_Lop at h
    linarith
  · obtain ⟨K, hK⟩ := hB 3
    exact ⟨K, fun s hs => ⟨(hK s hs).1, fun j _ hj3 z => (hK s hs).2 j hj3 z⟩⟩

/-- The data-level backward obligation, conditional on the two analytic inputs: the generator
expansion `trkCK_GenProp` for every datum, and the joint `C²` regularity of the backward test
for every `RefData` datum. -/
theorem trkCL_backwardCore_of_RefData_cond
    (hG : ∀ (T C₀ ν : ℝ) (E : ℝ → Pos → Pos) (hT : 0 < T) (hν0 : 0 ≤ ν)
      (hField : trkS2_FieldData T C₀ E) (W : Measure C(ℝ≥0, Pos)),
      trkCK_GenProp hField hT hν0 W)
    (hC2 : ∀ (T C₀ m κ ν C₀' : ℝ) (N : ℕ) (hT : 0 < T) (φ : Pos → ℝ) (hφ : trkP3_Mollifier φ)
      (fIn : Phase → ℝ) (W : Measure C(ℝ≥0, Pos)) (E : ℝ → Pos → Pos)
      (γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase),
      trkP3_RefData T C₀ m κ ν C₀' N fIn W E γ →
      ∀ (hField : trkS2_FieldData T C₀ E) (hν0 : 0 ≤ ν) (hν1 : ν ≤ 1) (t : ℝ),
        t ∈ Icc (0 : ℝ) T → ∀ (y : Pos) (jc : Fin 3),
          ContDiffOn ℝ 2
            (fun p : ℝ × Phase => trkCK_U hField hT.le hν0 φ (trkP3_a N) y jc W t p.1 p.2)
            (Icc 0 t ×ˢ univ)) :
    trkP3_BackwardCore_of_RefData := by
  intro T C₀ m κ ν C₀' N hT _ _ hN φ hφ fIn W E γ hRef hField hν0 hν1 t ht y jc
  exact trkCL_backwardCore_of_hyps hT hν0 hν1 hRef.E_smooth hRef.E_deriv_bounded hField hφ
    (trkP3_a_pos hN) hRef.wiener (hG T C₀ ν E hT hν0 hField W) ht
    (hC2 T C₀ m κ ν C₀' N hT φ hφ fIn W E γ hRef hField hν0 hν1 t ht y jc)

end VPFPChaos.Tracking.Core
