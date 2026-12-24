module

public import ChaosF.MathlibImports
public import ChaosF.Barrier.Defs

/-! # Section 13, B4: `ball_probability` (one designated mark in a small ball, uniformly in its centre). -/

@[expose] public section

namespace ChaosF.BarrierProofs

open MeasureTheory Set Filter
open scoped ENNReal

/-- **B4 `ball_probability`**: the launch law charges every ball `|x - y| ≤ ρ`, `|v| ≤ 1` (with `|y| ≤ 6`, `ρ ≤ 1`) by at least `c ρ³`. -/
theorem ball_probability (g : Phase → ℝ) (hg : LaunchDensity g) :
    ∃ c : ℝ, 0 < c ∧ ∀ (y : Pos) (ρ : ℝ), ‖y‖ ≤ 6 → 0 < ρ → ρ ≤ 1 →
      ENNReal.ofReal (c * ρ ^ 3) ≤ launchLaw g {z | ‖z.1 - y‖ ≤ ρ ∧ ‖z.2‖ ≤ 1} := by
  have hK : IsCompact (Metric.closedBall (0 : Pos) 7 ×ˢ Metric.closedBall (0 : Pos) 1) :=
    (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  obtain ⟨zs, hzs, hmin⟩ := hK.exists_isMinOn
    ⟨(0, 0), mem_prod.mpr ⟨Metric.mem_closedBall_self (by norm_num), Metric.mem_closedBall_self zero_le_one⟩⟩
    hg.cont.continuousOn
  have hmpos : 0 < g zs := hg.pos zs
  have hVpos : 0 < volume (Metric.closedBall (0 : Pos) 1) :=
    Metric.measure_closedBall_pos volume 0 one_pos
  have hVfin : volume (Metric.closedBall (0 : Pos) 1) ≠ ⊤ := measure_closedBall_lt_top.ne
  have hVr : 0 < (volume (Metric.closedBall (0 : Pos) 1)).toReal :=
    ENNReal.toReal_pos hVpos.ne' hVfin
  have hV' : ENNReal.ofReal (volume (Metric.closedBall (0 : Pos) 1)).toReal =
      volume (Metric.closedBall (0 : Pos) 1) := ENNReal.ofReal_toReal hVfin
  refine ⟨g zs * (volume (Metric.closedBall (0 : Pos) 1)).toReal *
    (volume (Metric.closedBall (0 : Pos) 1)).toReal, ?_, fun y ρ hy hρ hρ1 => ?_⟩
  · exact mul_pos (mul_pos hmpos hVr) hVr
  set S : Set Phase := {z | ‖z.1 - y‖ ≤ ρ ∧ ‖z.2‖ ≤ 1} with hSdef
  have hSeq : S = Metric.closedBall y ρ ×ˢ Metric.closedBall (0 : Pos) 1 := by
    ext z
    simp [hSdef, mem_prod, Metric.mem_closedBall, dist_eq_norm]
  have hSmeas : MeasurableSet S := by
    rw [hSeq]
    exact measurableSet_closedBall.prod measurableSet_closedBall
  have hgS : ∀ z ∈ S, g zs ≤ g z := by
    intro z hz
    have hz1 : ‖z.1‖ ≤ 7 := by
      have h2 := norm_le_norm_add_norm_sub' z.1 y
      linarith [hz.1]
    have hz2 : ‖z.2‖ ≤ 1 := hz.2
    have hzK : z ∈ Metric.closedBall (0 : Pos) 7 ×ˢ Metric.closedBall (0 : Pos) 1 :=
      mem_prod.mpr ⟨mem_closedBall_zero_iff.mpr hz1, mem_closedBall_zero_iff.mpr hz2⟩
    exact isMinOn_iff.mp hmin z hzK
  have hvol : volume S = ENNReal.ofReal (ρ ^ 3) * volume (Metric.closedBall (0 : Pos) 1) *
      volume (Metric.closedBall (0 : Pos) 1) := by
    rw [hSeq, Measure.volume_eq_prod, Measure.prod_prod,
      Measure.addHaar_closedBall' volume y hρ.le, finrank_euclideanSpace_fin]
  have hconv : ENNReal.ofReal (g zs * (volume (Metric.closedBall (0 : Pos) 1)).toReal *
      (volume (Metric.closedBall (0 : Pos) 1)).toReal * ρ ^ 3) =
      ENNReal.ofReal (g zs) * (ENNReal.ofReal (ρ ^ 3) * volume (Metric.closedBall (0 : Pos) 1) *
        volume (Metric.closedBall (0 : Pos) 1)) := by
    rw [ENNReal.ofReal_mul (mul_nonneg (mul_nonneg hmpos.le hVr.le) hVr.le),
      ENNReal.ofReal_mul (mul_nonneg hmpos.le hVr.le), ENNReal.ofReal_mul hmpos.le, hV']
    ring
  show ENNReal.ofReal _ ≤ (volume.withDensity fun z => ENNReal.ofReal (g z)) S
  rw [withDensity_apply _ hSmeas]
  calc ENNReal.ofReal _ = ENNReal.ofReal (g zs) * volume S := by rw [hconv, hvol]
    _ = ∫⁻ z in S, ENNReal.ofReal (g zs) := (setLIntegral_const S _).symm
    _ ≤ ∫⁻ z in S, ENNReal.ofReal (g z) :=
        setLIntegral_mono' hSmeas (fun z hz => ENNReal.ofReal_le_ofReal (hgS z hz))

end ChaosF.BarrierProofs
