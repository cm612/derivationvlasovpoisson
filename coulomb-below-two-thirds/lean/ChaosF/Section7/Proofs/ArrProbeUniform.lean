module

public import ChaosF.MathlibImports
public import ChaosF.Setting.Basic

@[expose] public section

namespace ChaosF.Proofs

open Set MeasureTheory
open scoped ENNReal

/-- The uniform probability on the unit ball, with its product density bound
on every offset event. -/
theorem arr_probe_uniform :
    ∃ μ : Measure Pos, IsProbabilityMeasure μ ∧ (∀ᵐ x ∂μ, ‖x‖ ≤ 1) ∧
      ∃ C : ℝ, 0 < C ∧ ∀ (k : ℕ) (A : Set (Fin k → Pos)),
        Measure.pi (fun _ : Fin k => μ) A ≤ ENNReal.ofReal (C ^ k) *
          volume {x : Fin k → Pos | (∀ e, ‖x e‖ ≤ 1) ∧ x ∈ A} := by
  let B := Metric.closedBall (0 : Pos) 1
  have hB : MeasurableSet B := measurableSet_closedBall
  have hpos : 0 < volume B := Metric.measure_closedBall_pos volume 0 one_pos
  have hfin : volume B ≠ ∞ := measure_closedBall_lt_top.ne
  let c := (volume B)⁻¹
  let μ : Measure Pos := c • volume.restrict B
  have hprob : IsProbabilityMeasure μ := ⟨by
    change (c • volume.restrict B) univ = 1
    rw [Measure.smul_apply, smul_eq_mul, Measure.restrict_apply_univ]
    exact ENNReal.inv_mul_cancel hpos.ne' hfin⟩
  have hunit : ∀ᵐ x ∂μ, ‖x‖ ≤ 1 := by
    have hball : ∀ᵐ x ∂volume.restrict B, x ∈ B := ae_restrict_mem hB
    exact (Measure.ae_smul_measure hball c).mono fun _ hx => mem_closedBall_zero_iff.mp hx
  have hcfin : c ≠ ∞ := ENNReal.inv_ne_top.mpr hpos.ne'
  have hcne : c ≠ 0 := ENNReal.inv_ne_zero.mpr hfin
  refine ⟨μ, hprob, hunit, c.toReal, ENNReal.toReal_pos hcne hcfin, ?_⟩
  intro k A
  let U : Set (Fin k → Pos) := univ.pi (fun _ => B)
  have hU : MeasurableSet U := MeasurableSet.univ_pi (fun _ => hB)
  have hPi : Measure.pi (fun _ : Fin k => μ) =
      c ^ k • (Measure.pi fun _ : Fin k => (volume : Measure Pos)).restrict U := by
    rw [show U = univ.pi (fun _ => B) from rfl, Measure.restrict_pi_pi]
    apply Measure.pi_eq
    intro s _
    rw [Measure.smul_apply, Measure.pi_pi]
    simp only [μ, Measure.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, Fin.prod_const]
  apply le_of_eq
  rw [hPi, Measure.smul_apply, smul_eq_mul, ← volume_pi, Measure.restrict_apply' hU,
    ENNReal.ofReal_pow ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hcfin]
  rw [show A ∩ U = {x : Fin k → Pos | (∀ e, ‖x e‖ ≤ 1) ∧ x ∈ A} by
    ext x
    simp [U, B, and_comm, mem_closedBall_zero_iff]]

end ChaosF.Proofs
