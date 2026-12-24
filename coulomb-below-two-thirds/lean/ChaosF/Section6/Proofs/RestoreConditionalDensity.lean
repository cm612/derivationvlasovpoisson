module
public import ChaosF.Section6.Proofs.RestoreVolumeDensity
public import ChaosF.Section6.Proofs.ProbeDensity

@[expose] public section
namespace ChaosF.S6

open Set MeasureTheory ChaosF.Proofs
open scoped ENNReal NNReal

/-- Bounded left-offset densities, followed by an anti-Lipschitz
change of variables, control the integral of any nonnegative test. -/
theorem restore_conditional_density {ι : Type*} [Fintype ι]
    (g : ι → Pos → ℝ≥0∞) (hg : ∀ i, Measurable (g i))
    (hp : ∀ i, IsProbabilityMeasure (volume.withDensity (g i)))
    (B : ℝ≥0∞) (hB : ∀ i x, g i x ≤ B)
    (hu : ∀ i x, 1 < ‖x‖ → g i x = 0)
    (f : (ι × Fin 3 → ℝ) → (ι × Fin 3 → ℝ)) (hf : Measurable f)
    (L : ℝ≥0)
    (hanti : ∀ X, (∀ i, ‖probeUnflat X i‖ ≤ 1) → ∀ Y, (∀ i, ‖probeUnflat Y i‖ ≤ 1) →
      dist X Y ≤ (L:ℝ) * dist (f X) (f Y))
    (Z : (ι × Fin 3 → ℝ) → ℝ≥0∞) (hZ : Measurable Z) :
    (∫⁻ x : ι → Pos, Z (f (probeFlat x)) ∂(Measure.pi fun i => volume.withDensity (g i))) ≤
      B ^ Fintype.card ι * ((L:ℝ≥0∞) ^ Fintype.card (ι × Fin 3) * ∫⁻ y, Z y) := by
  classical
  let S : Set (ι × Fin 3 → ℝ) := {X | ∀ i, ‖probeUnflat X i‖ ≤ 1}
  let U : Set (ι → Pos) := {x | ∀ i, ‖x i‖ ≤ 1}
  let μ := Measure.pi fun i => volume.withDensity (g i)
  let A := B ^ Fintype.card ι
  let G (X : ι × Fin 3 → ℝ) := Z (f X)
  have hG : Measurable G := hZ.comp hf
  have hpF : MeasurePreserving (probeFlat (ι:=ι)) := probe_flat_volume
  have hS : MeasurableSet S := by
    rw [show S = ⋂ i, {X | ‖probeUnflat X i‖ ≤ 1} by ext X; simp [S]]
    exact MeasurableSet.iInter fun i => measurableSet_le
      ((PiLp.continuous_toLp 2 _).measurable.comp (measurable_pi_iff.mpr fun k => measurable_pi_apply (i,k))).norm
      measurable_const
  have hle : Measure.map probeFlat μ ≤ A • volume.restrict S := by
    apply Measure.le_iff.mpr
    intro E hE
    rw [Measure.map_apply hpF.measurable hE,Measure.smul_apply,smul_eq_mul,Measure.restrict_apply hE]
    have heq : probeFlat ⁻¹' (E ∩ S) = probeFlat ⁻¹' E ∩ U := by
      ext x
      simp [S,U,probe_unflat_flat]
    have hh := probe_density_event g hg hp B hB hu (probeFlat ⁻¹' E) (hpF.measurable hE)
    change μ (probeFlat ⁻¹' E) ≤ A * volume (probeFlat ⁻¹' E ∩ U) at hh
    rw [←heq,hpF.measure_preimage (hE.inter hS).nullMeasurableSet] at hh
    exact hh
  change (∫⁻ x, G (probeFlat x) ∂μ) ≤ _
  rw [←lintegral_map hG hpF.measurable]
  calc
    _ ≤ ∫⁻ X, G X ∂(A • volume.restrict S) := lintegral_mono' hle le_rfl
    _ = A * ∫⁻ X in S, Z (f X) := by rw [lintegral_smul_measure,smul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left (restore_inverse_volume_lintegral S hS f hf L hanti Z hZ) (by positivity)

end ChaosF.S6
