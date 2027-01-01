module

public import VPFPChaos.Tracking.A4.A4StartJoint
public import VPFPChaos.Tracking.A4.KernelBounds
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# A4 support: joint measurability of the backward function `u(s, z)` in `(s, z)`

Combining the endpoint joint-measurability theorem `trkA4_end_aemeasurable_start`
with the continuity of `J_a` (`trkA4_Ja_continuous`) and the parameterized Bochner
integral measurability `AEStronglyMeasurable.integral_prod_right'`, the backward
function `u(s, z) = ∫ w, J_a(y - (Φ s t z w)_t) ∂W` is jointly `AEMeasurable` in
`(s, z)` on `(volume.restrict (Ioc 0 t)).prod volume`.
-/

@[expose] public section

namespace VPFPChaos.Tracking.A4

open CoulombCutoff MeasureTheory Set
open scoped NNReal ENNReal
open VPFPChaos.Tracking.Interface

/-- Joint `AEMeasurable` of the integrand `(p, w) ↦ J_a(y - (Φ p.1 t p.2 w)_t)` for
`s ∈ (0, t]`. -/
lemma trkA4_Ja_aemeasurable_start
    {φ : Pos → ℝ} (hφ : trkA4_Mollifier φ) {a : ℝ} (ha : 0 < a)
    {T C₀ ν : ℝ} (hT : 0 ≤ T) (hν : 0 ≤ ν) (hC₀ : 0 ≤ C₀)
    {E : ℝ → Pos → Pos}
    (hE_meas : Measurable (fun p : ℝ × Pos => E p.1 p.2))
    (hE_bdd : ∀ r ∈ Icc (0 : ℝ) T, ∀ x : Pos, ‖E r x‖ ≤ C₀)
    (hE_lip : ∀ r ∈ Icc (0 : ℝ) T, ∀ x y : Pos, ‖E r x - E r y‖ ≤ C₀ * ‖x - y‖)
    {W : Measure C(ℝ≥0, Pos)} (hW : IsWienerMeasure W)
    {Φ : ℝ → ℝ → Phase → C(ℝ≥0, Pos) → ℝ → Phase}
    (hΦ : trkA4_Flow ν T E W Φ)
    (y : Pos) (k : Fin 3) {t : ℝ} (ht0 : 0 ≤ t) (htT : t ≤ T) :
    AEMeasurable
      (fun p : (ℝ × Phase) × C(ℝ≥0, Pos) =>
        trkA4_Ja φ a y ((trkA4_end Φ p.2 p.1.1 t p.1.2).1) k)
      (((volume.restrict (Ioc (0 : ℝ) t)).prod volume).prod W) := by
  classical
  have : IsProbabilityMeasure W := hW.isProbabilityMeasure
  let μ : Measure (ℝ × Phase) := (volume.restrict (Ioc (0 : ℝ) t)).prod volume
  have hF : AEMeasurable
      (fun p : (ℝ × Phase) × C(ℝ≥0, Pos) => trkA4_end Φ p.2 p.1.1 t p.1.2)
      (μ.prod W) :=
    trkA4_end_aemeasurable_start hT hν hC₀ hE_meas hE_bdd hE_lip hW hΦ ht0 htT
  have hF1 : AEMeasurable
      (fun p : (ℝ × Phase) × C(ℝ≥0, Pos) => (trkA4_end Φ p.2 p.1.1 t p.1.2).1)
      (μ.prod W) :=
    continuous_fst.measurable.comp_aemeasurable hF
  exact (trkA4_Ja_continuous hφ ha y k).measurable.comp_aemeasurable hF1

/-- Joint `AEMeasurable` of `u(s, z)` in `(s, z)` for `s ∈ (0, t]`, with the measure
`(volume.restrict (Ioc 0 t)).prod volume`. -/
theorem trkA4_u_aemeasurable_start
    {φ : Pos → ℝ} (hφ : trkA4_Mollifier φ) {a : ℝ} (ha : 0 < a)
    {T C₀ ν : ℝ} (hT : 0 ≤ T) (hν : 0 ≤ ν) (hC₀ : 0 ≤ C₀)
    {E : ℝ → Pos → Pos}
    (hE_meas : Measurable (fun p : ℝ × Pos => E p.1 p.2))
    (hE_bdd : ∀ r ∈ Icc (0 : ℝ) T, ∀ x : Pos, ‖E r x‖ ≤ C₀)
    (hE_lip : ∀ r ∈ Icc (0 : ℝ) T, ∀ x y : Pos, ‖E r x - E r y‖ ≤ C₀ * ‖x - y‖)
    {W : Measure C(ℝ≥0, Pos)} (hW : IsWienerMeasure W)
    {Φ : ℝ → ℝ → Phase → C(ℝ≥0, Pos) → ℝ → Phase}
    (hΦ : trkA4_Flow ν T E W Φ)
    (y : Pos) (k : Fin 3) {t : ℝ} (ht0 : 0 ≤ t) (htT : t ≤ T) :
    AEMeasurable
      (fun p : ℝ × Phase => trkA4_u φ a W Φ p.1 t y k p.2)
      ((volume.restrict (Ioc (0 : ℝ) t)).prod volume) := by
  classical
  have : IsProbabilityMeasure W := hW.isProbabilityMeasure
  let μ : Measure (ℝ × Phase) := (volume.restrict (Ioc (0 : ℝ) t)).prod volume
  have hJa : AEMeasurable
      (fun p : (ℝ × Phase) × C(ℝ≥0, Pos) =>
        trkA4_Ja φ a y ((trkA4_end Φ p.2 p.1.1 t p.1.2).1) k)
      (μ.prod W) :=
    trkA4_Ja_aemeasurable_start hφ ha hT hν hC₀ hE_meas hE_bdd hE_lip hW hΦ
      y k ht0 htT
  have hint : AEStronglyMeasurable
      (fun p : ℝ × Phase =>
        ∫ w : C(ℝ≥0, Pos),
          trkA4_Ja φ a y ((trkA4_end Φ w p.1 t p.2).1) k ∂W) μ :=
    hJa.aestronglyMeasurable.integral_prod_right'
  refine hint.aemeasurable.congr ?_
  filter_upwards with p
  simp [trkA4_u, trkA4_end]

end VPFPChaos.Tracking.A4
