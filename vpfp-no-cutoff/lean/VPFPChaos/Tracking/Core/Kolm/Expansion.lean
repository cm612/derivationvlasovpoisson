module

public import VPFPChaos.Tracking.Core.Kolm.ExpEstimate
public import VPFPChaos.Tracking.Core.Kolm.Hyps

/-!
# The one-step generator expansion (L7)

`trkCK_gen_proved`: for every bound `K ≥ 0` on the derivatives of the test function, every
starting phase `z` and every `ε > 0` there is a `δ > 0`, independent of the test function and of
the time, such that the one-step expectation of `g` matches `g z + h · Lop g z` up to `ε h`.
The constant `δ` is chosen from `Cb`, which depends only on `K`, `ν` and the bounds
`β`, `C₁` built from `z`, `C₀` and the derivative bound `M` of the field.
-/

@[expose] public section

namespace VPFPChaos.Tracking.Core

open CoulombCutoff MeasureTheory ProbabilityTheory VPFPChaos.Dynkin VPFPChaos.Tracking.S2
open scoped NNReal
open Set

/-- (L7) The one-step generator expansion, uniform in the test function of the class. -/
theorem trkCK_gen_proved {T C₀ ν : ℝ} {E : ℝ → Pos → Pos} {W : Measure C(ℝ≥0, Pos)}
    (hW : IsWienerMeasure W) (hν1 : ν ≤ 1)
    (hE_smooth : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × Pos => E p.1 p.2))
    (hE_bd : ∀ j : ℕ, ∃ M : ℝ, ∀ q ∈ Icc (0 : ℝ) T ×ˢ (univ : Set Pos),
      ‖iteratedFDeriv ℝ j (fun p : ℝ × Pos => E p.1 p.2) q‖ ≤ M)
    (hField : trkS2_FieldData T C₀ E) (hT : 0 < T) (hν0 : 0 ≤ ν) :
    trkCK_GenProp hField hT hν0 W := by
  unfold trkCK_GenProp
  intro K hK z ε hε
  obtain ⟨M, hM⟩ := hE_bd 1
  have hC0 : 0 ≤ C₀ := (norm_nonneg _).trans (hField.bounded 0 ⟨le_rfl, hT.le⟩ 0)
  obtain ⟨β, hβdef⟩ : ∃ β : ℝ, β = ‖z.2‖ + C₀ := ⟨_, rfl⟩
  obtain ⟨C1, hC1def⟩ : ∃ C1 : ℝ, C1 = |C₀ + M * (1 + ‖z.2‖ + C₀) + (1 + M)| := ⟨_, rfl⟩
  have hβ0 : 0 ≤ β := by rw [hβdef]; exact add_nonneg (norm_nonneg _) hC0
  have hC10 : 0 ≤ C1 := by rw [hC1def]; exact abs_nonneg _
  have hC1 : C₀ + M * (1 + ‖z.2‖ + C₀) + (1 + M) ≤ C1 := by
    rw [hC1def]; exact le_abs_self _
  obtain ⟨Cb, hCbdef⟩ : ∃ Cb : ℝ, Cb = trkCK_Cb ν K β C1 := ⟨_, rfl⟩
  have hCb0 : 0 ≤ Cb := by rw [hCbdef]; exact trkCK_Cb_nonneg hν0 hK hβ0 hC10
  have hc : 0 < Cb + 1 := by linarith
  refine ⟨min 1 ((ε / (Cb + 1)) ^ 2), lt_min one_pos (pow_pos (div_pos hε hc) 2), ?_⟩
  intro g hg hg1 hg0 s h hs hh hhδ hsT
  have hh1 : h ≤ 1 := hhδ.trans (min_le_left _ _)
  have hhq : h ≤ (ε / (Cb + 1)) ^ 2 := hhδ.trans (min_le_right _ _)
  have hβ : ‖((z.2 : Pos), E s z.1)‖ ≤ β := by
    rw [hβdef, Prod.norm_def]
    exact max_le (le_add_of_nonneg_right hC0)
      ((hField.bounded s ⟨hs, by linarith⟩ z.1).trans (le_add_of_nonneg_left (norm_nonneg _)))
  have hest := trkCK_estimate hW hField hT hν0 hν1 hM hE_smooth hK hg hg1 hg0 z hβ0 hC10 hC1
    hs hh hh1 hsT hβ
  rw [← hCbdef] at hest
  have hCs : Real.sqrt h ≤ ε / (Cb + 1) := by
    have := Real.sqrt_le_sqrt hhq
    rwa [Real.sqrt_sq (div_nonneg hε.le hc.le)] at this
  have e : h ^ ((3 : ℝ) / 2) = h * Real.sqrt h := by
    rw [Real.sqrt_eq_rpow, show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add hh,
      Real.rpow_one]
  have hCbs : Cb * Real.sqrt h ≤ ε := by
    calc Cb * Real.sqrt h ≤ (Cb + 1) * Real.sqrt h :=
          mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg h)
      _ ≤ (Cb + 1) * (ε / (Cb + 1)) := mul_le_mul_of_nonneg_left hCs hc.le
      _ = ε := by field_simp
  refine hest.trans ?_
  rw [e]
  calc Cb * (h * Real.sqrt h) = h * (Cb * Real.sqrt h) := by ring
    _ ≤ h * ε := mul_le_mul_of_nonneg_left hCbs hh.le
    _ = ε * h := mul_comm _ _

end VPFPChaos.Tracking.Core
