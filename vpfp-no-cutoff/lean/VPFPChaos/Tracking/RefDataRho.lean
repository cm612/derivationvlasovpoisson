module

public import VPFPChaos.Tracking.MollifyApprox
public import VPFPChaos.Tracking.RefData
public import VPFPChaos.Tracking.S3.RhoDominated
public import VPFPChaos.Tracking.S1.PosExistence

/-!
# P3 support: the mollified field is `S2` field data and its spatial law is dominated

The joint space-time mollification `trkP3_mollField T n m E` is bounded, `C₀`-Lipschitz
in `x`, smooth in `x`, measurable in time, hence a `trkS2_FieldData`.  Its reference
path from the S2 flow has spatial law dominated by `M0 • volume`, with the same `M0`
as in block S2.

Main declarations: `trkP3_mollField_fieldData`, `trkP3_rho_sharp_dominated`.
-/

@[expose] public section

namespace VPFPChaos.Tracking.P3

open CoulombCutoff MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Convolution
open VPFPChaos.Tracking.Interface
open VPFPChaos.Tracking.S3
open VPFPChaos.Tracking.S2
open VPFPChaos.Tracking.S1

/-- The joint space-time mollified field is an `S2` field datum with the same `C₀`
bounds. -/
lemma trkP3_mollField_fieldData {T C₀ m κ ν : ℝ} {fIn : Phase → ℝ}
    {W : Measure C(ℝ≥0, Pos)} {E : ℝ → Pos → Pos}
    {γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase}
    (hT : 0 < T) (hD : IsData T C₀ m κ ν fIn W E γ) (n mm : ℕ) :
    trkS2_FieldData T C₀ (trkP3_mollField T n mm E) where
  bounded t _ht x := trkP3_mollField_bounded hT hD n mm t x
  lip t _ht x y := trkP3_mollField_lip hT hD n mm t x y
  cont t _ht := (trkP3_mollField_contDiff_x hT hD n mm t).continuous
  meas x := trkP3_mollField_measurable_time hT hD n mm x

/-- The sharp reference process: the S2 reference path of the joint space-time
mollified field.  Marked irreducible as `trkS3_mollPath` in block S3. -/
@[irreducible] noncomputable def trkP3_sharpPath {T C₀ m κ ν : ℝ} {fIn : Phase → ℝ}
    {W : Measure C(ℝ≥0, Pos)} {E : ℝ → Pos → Pos}
    {γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase}
    (hT : 0 < T) (hD : IsData T C₀ m κ ν fIn W E γ) (hν0 : 0 ≤ ν) (n mm : ℕ) :
    Phase × C(ℝ≥0, Pos) → ℝ → Phase :=
  let hField := trkP3_mollField_fieldData hT hD n mm
  fun p u => trkS3_refPath hField hT.le hν0 p.2 p.1 u

/-- At almost every sample, the sharp reference path solves the reference equation
of the joint space-time mollified field. -/
lemma trkP3_sharpPath_isRef {T C₀ m κ ν : ℝ} {fIn : Phase → ℝ}
    {W : Measure C(ℝ≥0, Pos)} {E : ℝ → Pos → Pos}
    {γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase}
    (hT : 0 < T) (hD : IsData T C₀ m κ ν fIn W E γ) (hν0 : 0 ≤ ν) (n mm : ℕ)
    (p : Phase × C(ℝ≥0, Pos)) (hzero : noiseAt p.2 0 = 0) :
    IsRef ν (trkP3_mollField T n mm E) T p.1 p.2
      (trkP3_sharpPath hT hD hν0 n mm p) := by
  have hField := trkP3_mollField_fieldData hT hD n mm
  simpa [trkP3_sharpPath] using trkS3_refPath_isRef hField hT.le hν0 p.2 p.1 hzero

/-- At fixed time, the sharp reference path is continuous in noise and initial phase. -/
lemma trkP3_sharpPath_continuous_eval {T C₀ m κ ν : ℝ} {fIn : Phase → ℝ}
    {W : Measure C(ℝ≥0, Pos)} {E : ℝ → Pos → Pos}
    {γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase}
    (hT : 0 < T) (hD : IsData T C₀ m κ ν fIn W E γ) (hν0 : 0 ≤ ν) (hν1 : ν ≤ 1)
    (n mm : ℕ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    Continuous (fun q : C(ℝ≥0, Pos) × Phase =>
      trkP3_sharpPath hT hD hν0 n mm (q.2, q.1) t) := by
  simpa [trkP3_sharpPath] using
    trkS3_refPath_continuous_eval (trkP3_mollField_fieldData hT hD n mm) hT.le hν0 hν1 ht

/-- The spatial law of the sharp reference path (the S2 reference path for the joint
space-time mollified field) is dominated by `M0 • volume` uniformly on `[0,T]`, with the
constant `M0` of the `f_in` spatial-image bound of block S2. -/
lemma trkP3_rho_sharp_dominated {T C₀ m κ ν : ℝ} {fIn : Phase → ℝ}
    {W : Measure C(ℝ≥0, Pos)} {E : ℝ → Pos → Pos}
    {γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase}
    (hT : 0 < T) (hm : 3 < m) (hκ : 0 < κ)
    (hD : IsData T C₀ m κ ν fIn W E γ) (hν0 : 0 ≤ ν) (hν1 : ν ≤ 1) :
    ∃ M0 : ℝ, 0 < M0 ∧
      ∀ (n mm : ℕ) (t : ℝ), t ∈ Icc (0 : ℝ) T →
        trkP3_rho fIn W (trkP3_sharpPath hT hD hν0 n mm) t
          ≤ ENNReal.ofReal M0 • (volume : Measure Pos) := by
  classical
  obtain ⟨M0, hM0pos, hM0⟩ := trkS2_all.2.2 T C₀ m κ hT hm hκ
  refine ⟨M0, hM0pos, ?_⟩
  intro n mm t ht
  have hField : trkS2_FieldData T C₀ (trkP3_mollField T n mm E) :=
    trkP3_mollField_fieldData hT hD n mm
  let Φ : C(ℝ≥0, Pos) → ℝ → ℝ → Phase → Phase :=
    trkS2_flowMap hField hT.le hν0
  have hΦeq : trkS2FlowEq ν (trkP3_mollField T n mm E) T Φ :=
    trkS2_flowMap_flowEq hField hT.le hν0
  have hInitProb : IsProbabilityMeasure (initialMeasure fIn) :=
    trkS1_isProbabilityMeasure_initialMeasure fIn hD.mass
  have hWProb : IsProbabilityMeasure W := hD.wiener.isProbabilityMeasure
  have hOneProb : IsProbabilityMeasure (oneLaw fIn W) := by
    unfold oneLaw
    infer_instance
  have hcont := trkP3_sharpPath_continuous_eval hT hD hν0 hν1 n mm ht
  have hswap : Measurable (fun p : Phase × C(ℝ≥0, Pos) => (p.2, p.1)) :=
    measurable_snd.prodMk measurable_fst
  let Xf : Phase × C(ℝ≥0, Pos) → Pos := fun p =>
    (trkP3_sharpPath hT hD hν0 n mm p t).1
  have hXmeas : Measurable Xf := by
    have h1 : Measurable (fun q : C(ℝ≥0, Pos) × Phase =>
        (trkP3_sharpPath hT hD hν0 n mm (q.2, q.1) t).1) :=
      (continuous_fst.comp hcont).measurable
    exact h1.comp hswap
  have hEcd : ∀ r ∈ Icc (0 : ℝ) T,
      ContDiff ℝ 1 (fun x : Pos => trkP3_mollField T n mm E r x) := fun r _ =>
    (trkP3_mollField_contDiff_x hT hD n mm r).of_le (by simp)
  have hfIn_bound : ∀ z : Phase, fIn z ≤ C₀ * trkS2_weight m κ z := by
    intro z
    simpa [trkS2_weight, mul_assoc] using hD.bound z
  rw [Measure.le_iff]
  intro A hA
  rw [smul_apply, smul_eq_mul]
  have hXpre : MeasurableSet (Xf ⁻¹' A) := hXmeas hA
  rw [trkP3_rho, Measure.map_apply hXmeas hA]
  have hprod : (oneLaw fIn W) (Xf ⁻¹' A) =
      ∫⁻ w : C(ℝ≥0, Pos), (initialMeasure fIn)
        {z0 : Phase | Xf (z0, w) ∈ A} ∂W := by
    unfold oneLaw
    rw [Measure.prod_apply_symm (s := Xf ⁻¹' A) hXpre]
    rfl
  rw [hprod]
  have hsection : ∀ w : C(ℝ≥0, Pos),
      (initialMeasure fIn) {z0 : Phase | Xf (z0, w) ∈ A} =
        trkS2_spatialImage Φ w 0 t fIn A := by
    intro w
    have hEqAll : ∀ z0 : Phase,
        trkP3_sharpPath hT hD hν0 n mm (z0, w) t = Φ w 0 t z0 := by
      intro z0
      rw [trkP3_sharpPath]
      exact trkS3_refPath_eq_flowMap hField hT.le hν0 w z0 ht
    have hset : {z0 : Phase | Xf (z0, w) ∈ A} =
        {z0 : Phase | (Φ w 0 t z0).1 ∈ A} := by
      ext z0
      simp only [Set.mem_setOf_eq, Xf]
      rw [hEqAll z0]
    rw [hset]
    have hslice : Measurable (fun z0 : Phase =>
        (trkP3_sharpPath hT hD hν0 n mm (z0, w) t).1) :=
      hXmeas.comp (measurable_id.prodMk measurable_const)
    have hPhiMeas : Measurable (fun z0 : Phase => (Φ w 0 t z0).1) := by
      have hEqFun : (fun z0 : Phase =>
          (trkP3_sharpPath hT hD hν0 n mm (z0, w) t).1) =
          fun z0 : Phase => (Φ w 0 t z0).1 := by
        funext z0
        rw [hEqAll z0]
      rw [← hEqFun]
      exact hslice
    unfold trkS2_spatialImage initialMeasure
    rw [Measure.map_apply hPhiMeas hA]
    rfl
  have hterm : ∀ w : C(ℝ≥0, Pos),
      (initialMeasure fIn) {z0 : Phase | Xf (z0, w) ∈ A} ≤
        ENNReal.ofReal M0 * volume A := by
    intro w
    rw [hsection w]
    have hdens := hM0 ν hν0 hν1 (trkP3_mollField T n mm E)
      hField.bounded hField.lip hEcd hField.meas fIn hD.measurable hD.nonneg
      hfIn_bound Φ hΦeq w 0 t (le_refl 0) ht.1 ht.2
    exact (Measure.le_iff.mp (trkS3_measure_le_of_densityMass hM0pos.le hdens)) A hA
  calc ∫⁻ w : C(ℝ≥0, Pos), (initialMeasure fIn)
        {z0 : Phase | Xf (z0, w) ∈ A} ∂W
      ≤ ∫⁻ w : C(ℝ≥0, Pos), ENNReal.ofReal M0 * volume A ∂W :=
        lintegral_mono hterm
    _ = ENNReal.ofReal M0 * volume A := by
        rw [lintegral_const]
        simp

end VPFPChaos.Tracking.P3
