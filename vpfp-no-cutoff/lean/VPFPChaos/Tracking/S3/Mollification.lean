module

public import VPFPChaos.Tracking.Interface.S3
public import VPFPChaos.Tracking.S3.FieldMeas
public import VPFPChaos.Infra.ODE.OnePath

/-!
# Block S3, first conjunct: spatial mollification (`trkS3Mollification`)

For an `IsData` datum we mollify the field in space at scale `ε` and use the S2
reference flow for the mollified field.  The spatial bounds are preserved, the field
changes by `O(ε)` uniformly in time and the reference process is measurable in the
noise/initial phase variables.

Main declaration: `trkS3Mollification_proved`.
-/

@[expose] public section

namespace VPFPChaos.Tracking.S3

open CoulombCutoff MeasureTheory Set Metric Filter Topology
open VPFPChaos.Tracking.Interface
open VPFPChaos.Tracking.S2
open VPFPChaos.Tracking.S1
open scoped NNReal ENNReal

/-- The first conjunct of frozen block S3: spatial mollification of the field of `IsData`. -/
theorem trkS3Mollification_proved : trkS3Mollification := by
  intro T C₀ m κ hT _hm _hκ
  refine ⟨max 1 C₀ + 1, by positivity, ?_⟩
  intro ν hν0 hν1 fIn W E γ hD ε hε
  have hT0 : 0 < T := hT
  let Eε : ℝ → Pos → Pos := trkS3_mollField T ε hε E
  have hField : trkS2_FieldData T C₀ Eε := trkS3_mollField_data hT0 hD ε hε
  let γε : Phase × C(ℝ≥0, Pos) → ℝ → Phase :=
    fun p u => trkS3_refPath hField hT0.le hν0 p.2 p.1 u
  haveI : IsProbabilityMeasure (initialMeasure fIn) :=
    trkS1_isProbabilityMeasure_initialMeasure fIn hD.mass
  haveI : IsProbabilityMeasure W := hD.wiener.isProbabilityMeasure
  refine ⟨Eε, γε, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro t ht
      exact trkS3_mollField_contDiff hT0 hD ε hε t ht
    · intro t ht x
      exact hField.bounded t ht x
    · intro t ht x y
      exact hField.lip t ht x y
    · have hzeroW : ∀ᵐ w ∂W, noiseAt w 0 = 0 := by
        filter_upwards [wiener_ae_zero hD.wiener] with w hw
        simpa [noiseAt] using hw
      have hzero : ∀ᵐ p ∂(oneLaw fIn W), noiseAt p.2 0 = 0 :=
        (Measure.quasiMeasurePreserving_snd (μ := initialMeasure fIn) (ν := W)).ae hzeroW
      filter_upwards [hzero] with p hp
      exact trkS3_refPath_isRef hField hT0.le hν0 p.2 p.1 hp
    · intro t ht
      let Φ : C(ℝ≥0, Pos) × Phase → Phase :=
        fun q => trkS3_refPath hField hT0.le hν0 q.1 q.2 t
      have hΦ : Continuous Φ := trkS3_refPath_continuous_eval hField hT0.le hν0 hν1 ht
      have hswap : Measurable (fun p : Phase × C(ℝ≥0, Pos) => (p.2, p.1)) :=
        measurable_snd.prodMk measurable_fst
      have hmeas : Measurable (fun p : Phase × C(ℝ≥0, Pos) => Φ (p.2, p.1)) :=
        hΦ.measurable.comp hswap
      simpa [Φ] using hmeas.aemeasurable
  · intro t ht x
    have h := trkS3_mollField_sub_le hT0 hD ε hε t ht x
    have hle : C₀ ≤ max 1 C₀ + 1 := by
      have := le_max_right (1 : ℝ) C₀
      linarith
    exact h.trans (mul_le_mul_of_nonneg_right hle hε.le)

end VPFPChaos.Tracking.S3
