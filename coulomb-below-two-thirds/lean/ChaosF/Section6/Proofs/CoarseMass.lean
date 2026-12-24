module
public import ChaosF.Section6.Proofs.CoarseLawTransport
public import RepulsiveChaos.Infra.Product.P3

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory ChaosF.S6
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false

noncomputable def coarseMassK (C c : ℝ) := C*(∫ v : Pos, Real.exp (-(c*‖v‖)))*RepulsiveChaos.spatialBallConstant

theorem coarseMassK_nonneg (C c : ℝ) (hC : 0 ≤ C) : 0 ≤ coarseMassK C c := by
  unfold coarseMassK
  have hi : 0 ≤ ∫ v : Pos, Real.exp (-(c*‖v‖)) := integral_nonneg fun _ => Real.exp_nonneg _
  have hk := RepulsiveChaos.spatialBallConstant_pos
  positivity

theorem coarse_one_mass {T pad C c : ℝ} {f : ℝ → Phase → ℝ}
    (hf : ChaosData T pad C c f) {φ : ℝ → ℝ → Phase → Phase} (hφ : ReferenceFlow T pad f φ)
    {s t : ℝ} (hs : s ∈ paddedWindow T pad) (ht : t ∈ paddedWindow T pad)
    (μ : Measure Phase) (K : ℝ) (hK : 0 ≤ K)
    (hμ : μ ≤ ENNReal.ofReal K • RepulsiveChaos.markLaw f s)
    (x : Pos) (r : ℝ) (hr : 0 < r) :
    μ {z | ‖x-(φ t s z).1‖ ≤ r} ≤ ENNReal.ofReal (K*coarseMassK C c*r^3) := by
  obtain ⟨hc,hmap⟩ := coarse_reference_transport hf hφ hs ht
  have hμ' := (Measure.map_mono hμ hc.measurable)
  rw [Measure.map_smul _ hc.measurable.aemeasurable,hmap] at hμ'
  let S := {z : Phase | ‖x-z.1‖ ≤ r}
  have hS : MeasurableSet S := measurableSet_le (measurable_const.sub measurable_fst).norm measurable_const
  change μ ((φ t s) ⁻¹' S) ≤ _
  rw [←Measure.map_apply hc.measurable hS]
  calc
    _ ≤ (ENNReal.ofReal K • RepulsiveChaos.markLaw f t) S := hμ' S
    _ = ENNReal.ofReal K * (RepulsiveChaos.markLaw f t) S := by rw [Measure.smul_apply]; rfl
    _ ≤ ENNReal.ofReal K * ENNReal.ofReal (coarseMassK C c*r^3) := by
      gcongr
      exact RepulsiveChaos.repulsive_position_mass hf.toRepulsive ht x r hr
    _ = _ := by rw [←ENNReal.ofReal_mul hK]; congr 1; ring

theorem coarse_two_mass {T pad C c : ℝ} {f : ℝ → Phase → ℝ}
    (hf : ChaosData T pad C c f) {φ : ℝ → ℝ → Phase → Phase} (hφ : ReferenceFlow T pad f φ)
    {s t u : ℝ} (hs : s ∈ paddedWindow T pad) (ht : t ∈ paddedWindow T pad) (hu : u ∈ paddedWindow T pad)
    (htu : t < u) (hsmall : C*(u-t)^2 ≤ 1/4)
    (μ : Measure Phase) (K : ℝ) (hK : 0 ≤ K)
    (hμ : μ ≤ ENNReal.ofReal K • RepulsiveChaos.markLaw f s)
    (z₀ : Phase) (r : ℝ) (hr : 0 < r) :
    μ {z | ‖(φ t s z₀).1-(φ t s z).1‖ ≤ r ∧ ‖(φ u s z₀).1-(φ u s z).1‖ ≤ r} ≤
      ENNReal.ofReal (K*(64*C*RepulsiveChaos.spatialBallConstant^2)*(r^6/(u-t)^3)) := by
  obtain ⟨hc,hmap⟩ := coarse_reference_transport hf hφ hs ht
  obtain ⟨hc',_⟩ := coarse_reference_transport hf hφ ht hu
  have hμ' := (Measure.map_mono hμ hc.measurable)
  rw [Measure.map_smul _ hc.measurable.aemeasurable,hmap] at hμ'
  let z₁ := φ t s z₀
  let S := {z : Phase | ‖z₁.1-z.1‖ ≤ r ∧ ‖(φ u t z₁).1-(φ u t z).1‖ ≤ r}
  have hS : MeasurableSet S := (measurableSet_le (measurable_const.sub measurable_fst).norm measurable_const).inter
    (measurableSet_le (measurable_const.sub (measurable_fst.comp hc'.measurable)).norm measurable_const)
  have he : {z | ‖(φ t s z₀).1-(φ t s z).1‖ ≤ r ∧ ‖(φ u s z₀).1-(φ u s z).1‖ ≤ r} = (φ t s) ⁻¹' S := by
    ext z
    simp only [S,z₁,mem_setOf_eq,mem_preimage,hφ.comp u hu t ht s hs]
  rw [he,←Measure.map_apply hc.measurable hS]
  calc
    _ ≤ (ENNReal.ofReal K • RepulsiveChaos.markLaw f t) S := hμ' S
    _ = ENNReal.ofReal K * (RepulsiveChaos.markLaw f t) S := by rw [Measure.smul_apply]; rfl
    _ ≤ ENNReal.ofReal K * ENNReal.ofReal (64*C*RepulsiveChaos.spatialBallConstant^2*(r^3*r^3/(u-t)^3)) := by
      gcongr
      exact RepulsiveChaos.reference_joint_mass hf.toRepulsive hφ ht hu htu hsmall z₁ r r hr hr
    _ = _ := by rw [←ENNReal.ofReal_mul hK]; congr 1; ring

end ChaosF.Proofs
