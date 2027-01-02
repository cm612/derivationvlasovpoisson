module

public import VPFPChaos.Tracking.Core.Unique.Repr
public import VPFPChaos.Tracking.BackwardRefData
public import VPFPChaos.Tracking.A4.KernelBounds

/-!
# Uniform bound of the backward test

`trkC_backward_bound`: for `φ` a mollifier there is a constant `C ≥ 0`, depending only on `φ`,
such that for all data of `trkC_backward_repr`, `|u s z| ≤ C a^{-2}` on `[0,t] × Phase`.
The constant comes from `trkA4_Ja_bound`; the representation from `trkC_backward_repr`.
-/

@[expose] public section

namespace VPFPChaos.Tracking.Core

open CoulombCutoff MeasureTheory Set
open VPFPChaos.Tracking.S2 VPFPChaos.Tracking.Interface VPFPChaos.Tracking.P3
open VPFPChaos.Tracking.A4
open scoped NNReal ENNReal

/-- Uniform bound of the backward test, with a constant depending only on the mollifier `φ`. -/
theorem trkC_backward_bound {φ : Pos → ℝ} (hφ : trkP3_Mollifier φ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (T C₀ ν : ℝ) (E : ℝ → Pos → Pos) (hT : 0 < T) (hν0 : 0 ≤ ν)
      (hν1 : ν ≤ 1) (hField : trkS2_FieldData T C₀ E)
      (hE_smooth : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × Pos => E p.1 p.2))
      (hE_bd : ∀ j : ℕ, ∃ M : ℝ, ∀ q ∈ Icc (0 : ℝ) T ×ˢ (univ : Set Pos),
        ‖iteratedFDeriv ℝ j (fun p : ℝ × Pos => E p.1 p.2) q‖ ≤ M)
      (W : Measure C(ℝ≥0, Pos)) (hW : IsWienerMeasure W)
      (t : ℝ) (ht : t ∈ Icc 0 T) (u : ℝ → Phase → ℝ) (Gfun : ℝ → Phase → Pos)
      (hB : trkP3_Backward ν t E u Gfun)
      (a : ℝ) (ha : 0 < a) (y : Pos) (jc : Fin 3)
      (hterm : ∀ z, u t z = trkP3_Ja φ a y z.1 jc)
      (s : ℝ) (hs : s ∈ Icc 0 t) (z : Phase),
      |u s z| ≤ C * a ^ (-(2 : ℝ)) := by
  obtain ⟨C, hC0, hC⟩ := trkA4_Ja_bound (trkP3_mollifier_toA4 hφ)
  refine ⟨C, hC0, fun T C₀ ν E hT hν0 hν1 hField hE_smooth hE_bd W hW t ht u Gfun hB a ha y jc
    hterm s hs z => ?_⟩
  haveI := hW.isProbabilityMeasure
  rw [trkC_backward_repr hT hν0 hν1 hField hE_smooth hE_bd hW ht hB hφ ha y jc hterm s hs z,
    ← Real.norm_eq_abs]
  have hpt : ∀ x : Pos, ‖trkP3_Ja φ a y x jc‖ ≤ C * a ^ (-(2 : ℝ)) := fun x => by
    rw [trkP3_Ja_eq_A4]
    exact hC a ha y x jc
  calc ‖∫ w : C(ℝ≥0, Pos), trkP3_Ja φ a y (trkS2_flowMap hField hT.le hν0 w s t z).1 jc ∂W‖
      ≤ C * a ^ (-(2 : ℝ)) * W.real univ :=
        norm_integral_le_of_norm_le_const (Filter.Eventually.of_forall fun w => hpt _)
    _ = C * a ^ (-(2 : ℝ)) := by simp

end VPFPChaos.Tracking.Core
