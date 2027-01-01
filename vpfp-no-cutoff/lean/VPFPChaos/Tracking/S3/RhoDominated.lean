module

public import VPFPChaos.Tracking.Interface.S3
public import VPFPChaos.Tracking.S2.All
public import VPFPChaos.Tracking.S3.FieldMeas
public import VPFPChaos.Tracking.S3.Mollifier
public import VPFPChaos.Tracking.S3.Compare
public import VPFPChaos.Tracking.S3.WeakLimit
public import VPFPChaos.Tracking.S1.PosExistence
public import VPFPChaos.Infra.ODE.OnePath
public import Mathlib.Analysis.Calculus.ContDiff.Defs

/-!
# Uniform spatial density bound for the reference law (block S3)

We prove that for every `IsData` datum the spatial law `trkS3_rho fIn W γ t` of the
reference position is dominated by `M • volume`, with `M > 0` depending only on
`T, C₀, m, κ` (not on `ν`, the data, or `t`).

The proof approximates the field `E` by spatial mollifications `Eε = mollField ε E`.
For each `ε > 0`, the S2 spatial-density theorem bounds the law of the mollified
reference process uniformly in the noise path.  Sending `ε → 0` along a sequence and
using the weak-limit lemma (`trkS3_measure_le_of_weak_limit`) yields the bound for `E`.

Main declaration: `trkS3_rho_dominated`.
-/

@[expose] public section

namespace VPFPChaos.Tracking.S3

open CoulombCutoff MeasureTheory Set Metric Filter Topology
open VPFPChaos.Tracking.Interface
open VPFPChaos.Tracking.S2
open VPFPChaos.Tracking.S1
open scoped NNReal ENNReal

/-- The mollified reference process at scale `ε`. -/
@[irreducible] noncomputable def trkS3_mollPath {T C₀ m κ ν : ℝ} {fIn : Phase → ℝ}
    {W : Measure C(ℝ≥0, Pos)} {E : ℝ → Pos → Pos} {γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase}
    (hT : 0 < T) (hD : IsData T C₀ m κ ν fIn W E γ) (hν0 : 0 ≤ ν)
    (ε : ℝ) (hε : 0 < ε) : Phase × C(ℝ≥0, Pos) → ℝ → Phase :=
  let hField := trkS3_mollField_data hT hD ε hε
  fun p u => trkS3_refPath hField hT.le hν0 p.2 p.1 u

/-- At almost every sample, the mollified reference path solves the mollified reference equation. -/
lemma trkS3_mollPath_isRef {T C₀ m κ ν : ℝ} {fIn : Phase → ℝ}
    {W : Measure C(ℝ≥0, Pos)} {E : ℝ → Pos → Pos} {γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase}
    (hT : 0 < T) (hD : IsData T C₀ m κ ν fIn W E γ) (hν0 : 0 ≤ ν)
    (ε : ℝ) (hε : 0 < ε) (p : Phase × C(ℝ≥0, Pos)) (hzero : noiseAt p.2 0 = 0) :
    IsRef ν (trkS3_mollField T ε hε E) T p.1 p.2 (trkS3_mollPath hT hD hν0 ε hε p) := by
  have hField := trkS3_mollField_data hT hD ε hε
  simpa [trkS3_mollPath] using trkS3_refPath_isRef hField hT.le hν0 p.2 p.1 hzero

/-- At fixed time, the mollified reference path is continuous in noise and initial phase. -/
lemma trkS3_mollPath_continuous_eval {T C₀ m κ ν : ℝ} {fIn : Phase → ℝ}
    {W : Measure C(ℝ≥0, Pos)} {E : ℝ → Pos → Pos} {γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase}
    (hT : 0 < T) (hD : IsData T C₀ m κ ν fIn W E γ) (hν0 : 0 ≤ ν) (hν1 : ν ≤ 1)
    (ε : ℝ) (hε : 0 < ε) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    Continuous (fun q : C(ℝ≥0, Pos) × Phase =>
      trkS3_mollPath hT hD hν0 ε hε (q.2, q.1) t) := by
  simpa [trkS3_mollPath] using
    trkS3_refPath_continuous_eval (trkS3_mollField_data hT hD ε hε) hT.le hν0 hν1 ht

/-- The spatial law of the mollified process is dominated by `M0 • volume`. -/
lemma trkS3_rho_moll_le {T C₀ m κ ν M0 : ℝ} {fIn : Phase → ℝ}
    {W : Measure C(ℝ≥0, Pos)} {E : ℝ → Pos → Pos} {γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase}
    (hT : 0 < T) (hν0 : 0 ≤ ν) (hν1 : ν ≤ 1)
    (hD : IsData T C₀ m κ ν fIn W E γ)
    (hM0pos : 0 < M0)
    (hM0 : ∀ (ν : ℝ), 0 ≤ ν → ν ≤ 1 →
      ∀ (E : ℝ → Pos → Pos),
        (∀ t ∈ Icc (0 : ℝ) T, ∀ x : Pos, ‖E t x‖ ≤ C₀) →
        (∀ t ∈ Icc (0 : ℝ) T, ∀ x y : Pos, ‖E t x - E t y‖ ≤ C₀ * ‖x - y‖) →
        (∀ t ∈ Icc (0 : ℝ) T, ContDiff ℝ 1 (fun x : Pos => E t x)) →
        (∀ x : Pos, Measurable (fun t : ℝ => E t x)) →
        ∀ (fIn : Phase → ℝ), Measurable fIn → (∀ z : Phase, 0 ≤ fIn z) →
          (∀ z : Phase, fIn z ≤ C₀ * trkS2_weight m κ z) →
          ∀ (Φ : C(ℝ≥0, Pos) → ℝ → ℝ → Phase → Phase),
            trkS2FlowEq ν E T Φ →
            ∀ (p : C(ℝ≥0, Pos)) (s t : ℝ), 0 ≤ s → s ≤ t → t ≤ T →
              trkS2_densityMass (trkS2_spatialImage Φ p s t fIn) M0)
    (ε : ℝ) (hε : 0 < ε) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    trkS3_rho fIn W (trkS3_mollPath hT hD hν0 ε hε) t ≤
      ENNReal.ofReal M0 • (volume : Measure Pos) := by
  classical
  have hField : trkS2_FieldData T C₀ (trkS3_mollField T ε hε E) :=
    trkS3_mollField_data hT hD ε hε
  let Φ : C(ℝ≥0, Pos) → ℝ → ℝ → Phase → Phase :=
    trkS2_flowMap hField hT.le hν0
  have hΦeq : trkS2FlowEq ν (trkS3_mollField T ε hε E) T Φ :=
    trkS2_flowMap_flowEq hField hT.le hν0
  -- probability of `oneLaw`
  have hInitProb : IsProbabilityMeasure (initialMeasure fIn) :=
    trkS1_isProbabilityMeasure_initialMeasure fIn hD.mass
  have hWProb : IsProbabilityMeasure W := hD.wiener.isProbabilityMeasure
  have hOneProb : IsProbabilityMeasure (oneLaw fIn W) := by
    unfold oneLaw
    infer_instance
  -- measurability of the position map in the pair `(z0, w)`
  have hcont := trkS3_mollPath_continuous_eval hT hD hν0 hν1 ε hε ht
  have hswap : Measurable (fun p : Phase × C(ℝ≥0, Pos) => (p.2, p.1)) :=
    measurable_snd.prodMk measurable_fst
  let Xf : Phase × C(ℝ≥0, Pos) → Pos := fun p =>
    (trkS3_mollPath hT hD hν0 ε hε p t).1
  have hXmeas : Measurable Xf :=
    (continuous_fst.comp hcont).measurable.comp hswap
  -- field regularity hypotheses
  have hEcd : ∀ r ∈ Icc (0 : ℝ) T,
      ContDiff ℝ 1 (fun x : Pos => trkS3_mollField T ε hε E r x) := by
    intro r hr
    exact (trkS3_mollField_contDiff hT hD ε hε r hr).of_le (by simp)
  have hfIn_bound : ∀ z : Phase, fIn z ≤ C₀ * trkS2_weight m κ z := by
    intro z
    simpa [trkS2_weight, mul_assoc] using hD.bound z
  rw [Measure.le_iff]
  intro A hA
  rw [smul_apply, smul_eq_mul]
  have hXpre : MeasurableSet (Xf ⁻¹' A) := hXmeas hA
  rw [trkS3_rho, Measure.map_apply hXmeas hA]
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
        trkS3_mollPath hT hD hν0 ε hε (z0, w) t = Φ w 0 t z0 := by
      intro z0
      rw [trkS3_mollPath]
      exact trkS3_refPath_eq_flowMap hField hT.le hν0 w z0 ht
    have hset : {z0 : Phase | Xf (z0, w) ∈ A} =
        {z0 : Phase | (Φ w 0 t z0).1 ∈ A} := by
      ext z0
      simp only [Set.mem_setOf_eq, Xf]
      rw [hEqAll z0]
    rw [hset]
    have hslice : Measurable (fun z0 : Phase =>
        (trkS3_mollPath hT hD hν0 ε hε (z0, w) t).1) := by
      exact hXmeas.comp (measurable_id.prodMk measurable_const)
    have hPhiMeas : Measurable (fun z0 : Phase => (Φ w 0 t z0).1) := by
      have hEqFun : (fun z0 : Phase =>
          (trkS3_mollPath hT hD hν0 ε hε (z0, w) t).1) =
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
    have hdens := hM0 ν hν0 hν1 (trkS3_mollField T ε hε E)
      hField.bounded hField.lip hEcd hField.meas fIn hD.measurable hD.nonneg hfIn_bound
      Φ hΦeq w 0 t (le_refl 0) ht.1 ht.2
    exact (Measure.le_iff.mp (trkS3_measure_le_of_densityMass hM0pos.le hdens)) A hA
  calc ∫⁻ w : C(ℝ≥0, Pos), (initialMeasure fIn)
        {z0 : Phase | Xf (z0, w) ∈ A} ∂W
      ≤ ∫⁻ w : C(ℝ≥0, Pos), ENNReal.ofReal M0 * volume A ∂W :=
        lintegral_mono hterm
    _ = ENNReal.ofReal M0 * volume A := by
        rw [lintegral_const]
        simp

/-- Weak convergence of the mollified spatial laws to the original one along a sequence
of scales tending to zero. -/
lemma trkS3_rho_moll_tendsto {T C₀ m κ ν : ℝ} {fIn : Phase → ℝ}
    {W : Measure C(ℝ≥0, Pos)} {E : ℝ → Pos → Pos} {γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase}
    (hT : 0 < T) (hν0 : 0 ≤ ν) (hν1 : ν ≤ 1)
    (hD : IsData T C₀ m κ ν fIn W E γ)
    (ε : ℕ → ℝ) (hεpos : ∀ n, 0 < ε n) (hεlim : Tendsto ε atTop (𝓝 0))
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    trkS3WeakConv (fun n => trkS3_rho fIn W (trkS3_mollPath hT hD hν0 (ε n) (hεpos n)) t)
      (trkS3_rho fIn W γ t) := by
  classical
  have hInitProb : IsProbabilityMeasure (initialMeasure fIn) :=
    trkS1_isProbabilityMeasure_initialMeasure fIn hD.mass
  have hWProb : IsProbabilityMeasure W := hD.wiener.isProbabilityMeasure
  have hOneProb : IsProbabilityMeasure (oneLaw fIn W) := by
    unfold oneLaw
    infer_instance
  have hC₀_nn : 0 ≤ C₀ := by
    have h := hD.field_le 0 ⟨le_refl 0, hT.le⟩ 0
    exact (norm_nonneg _).trans h
  intro f hf_cont hf_bdd
  obtain ⟨Cb, hCb⟩ := hf_bdd
  let Mf : ℝ := max Cb 0
  have hMf_nn : 0 ≤ Mf := le_max_right _ _
  have hf_bound : ∀ x : Pos, |f x| ≤ Mf := fun x => (hCb x).trans (le_max_left _ _)
  -- a.e. good samples: zero initial noise and `IsRef` for the original field
  have hzeroW : ∀ᵐ w ∂W, noiseAt w 0 = 0 := by
    filter_upwards [wiener_ae_zero hD.wiener] with w hw
    simpa [noiseAt] using hw
  have hzero : ∀ᵐ p ∂(oneLaw fIn W), noiseAt p.2 0 = 0 :=
    (Measure.quasiMeasurePreserving_snd (μ := initialMeasure fIn) (ν := W)).ae hzeroW
  have hgood : ∀ᵐ p ∂(oneLaw fIn W), noiseAt p.2 0 = 0 ∧ IsRef ν E T p.1 p.2 (γ p) := by
    filter_upwards [hzero, hD.solves] with p hp hpeq
    exact ⟨hp, hpeq⟩
  have hpoint : ∀ᵐ p ∂(oneLaw fIn W),
      Tendsto (fun n => (trkS3_mollPath hT hD hν0 (ε n) (hεpos n) p t).1)
        atTop (𝓝 ((γ p t).1)) := by
    filter_upwards [hgood] with p hp
    rcases hp with ⟨hpzero, hpRef⟩
    have hbound : ∀ n,
        ‖(γ p t).1 - (trkS3_mollPath hT hD hν0 (ε n) (hεpos n) p t).1‖ ≤
          (C₀ * ε n) * T * Real.exp ((max 1 C₀) * T) := by
      intro n
      have hRefn := trkS3_mollPath_isRef hT hD hν0 (ε n) (hεpos n) p hpzero
      have hdiff : ∀ r ∈ Icc (0 : ℝ) T, ∀ x : Pos,
          ‖E r x - trkS3_mollField T (ε n) (hεpos n) E r x‖ ≤ C₀ * ε n := by
        intro r hr x
        have h := trkS3_mollField_sub_le hT hD (ε n) (hεpos n) r hr x
        simpa [norm_sub_rev] using h
      have hlipn : ∀ r ∈ Icc (0 : ℝ) T, ∀ x y : Pos,
          ‖trkS3_mollField T (ε n) (hεpos n) E r x -
            trkS3_mollField T (ε n) (hεpos n) E r y‖ ≤ C₀ * ‖x - y‖ := by
        intro r hr x y
        exact trkS3_mollField_lip hT hD (ε n) (hεpos n) r hr x y
      have hdist := trkS3_isRef_dist_le hT.le hν0 (E₁ := E)
        (E₂ := trkS3_mollField T (ε n) (hεpos n) E)
        hD.field_lip hlipn hdiff (mul_nonneg hC₀_nn (hεpos n).le)
        hpzero hpRef hRefn t ht
      have hpos : ‖(γ p t).1 - (trkS3_mollPath hT hD hν0 (ε n) (hεpos n) p t).1‖ ≤
          ‖γ p t - trkS3_mollPath hT hD hν0 (ε n) (hεpos n) p t‖ := by
        simpa using norm_fst_le (γ p t - trkS3_mollPath hT hD hν0 (ε n) (hεpos n) p t)
      exact hpos.trans hdist
    have hconst : Tendsto (fun n => (C₀ * ε n) * T * Real.exp ((max 1 C₀) * T))
        atTop (𝓝 0) := by
      have h1 : Tendsto (fun n => C₀ * ε n) atTop (𝓝 0) := by
        simpa using hεlim.const_mul C₀
      have h2 := h1.mul_const T
      simpa using h2.mul_const (Real.exp ((max 1 C₀) * T))
    have hnorm : Tendsto (fun n =>
        ‖(trkS3_mollPath hT hD hν0 (ε n) (hεpos n) p t).1 - (γ p t).1‖)
        atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hconst ?_ ?_
      · intro n
        exact norm_nonneg _
      · intro n
        simpa [norm_sub_rev] using hbound n
    exact tendsto_iff_norm_sub_tendsto_zero.mpr hnorm
  -- dominated convergence for `f` along the coupled positions
  let F : ℕ → Phase × C(ℝ≥0, Pos) → ℝ := fun n p =>
    f (trkS3_mollPath hT hD hν0 (ε n) (hεpos n) p t).1
  let G : Phase × C(ℝ≥0, Pos) → ℝ := fun p => f (γ p t).1
  have hF_ae : ∀ n, AEStronglyMeasurable (F n) (oneLaw fIn W) := by
    intro n
    have hcont := trkS3_mollPath_continuous_eval hT hD hν0 hν1 (ε n) (hεpos n) ht
    have hswap : Measurable (fun p : Phase × C(ℝ≥0, Pos) => (p.2, p.1)) :=
      measurable_snd.prodMk measurable_fst
    have hmeas : Measurable (fun p : Phase × C(ℝ≥0, Pos) =>
        f (trkS3_mollPath hT hD hν0 (ε n) (hεpos n) p t).1) :=
      hf_cont.measurable.comp ((continuous_fst.comp hcont).measurable.comp hswap)
    exact hmeas.aestronglyMeasurable
  have hboundF : ∀ n, ∀ᵐ p ∂(oneLaw fIn W), ‖F n p‖ ≤ Mf := by
    intro n
    filter_upwards with p
    rw [Real.norm_eq_abs]
    exact hf_bound _
  have hbound_int : Integrable (fun _ : Phase × C(ℝ≥0, Pos) => Mf) (oneLaw fIn W) :=
    integrable_const Mf
  have hG_ae : ∀ᵐ p ∂(oneLaw fIn W), Tendsto (fun n => F n p) atTop (𝓝 (G p)) := by
    filter_upwards [hpoint] with p hp
    exact (hf_cont.tendsto _).comp hp
  have hdom_conv := tendsto_integral_of_dominated_convergence
    (bound := fun _ : Phase × C(ℝ≥0, Pos) => Mf) hF_ae hbound_int hboundF hG_ae
  -- rewrite both sides as integrals of `f` against the spatial laws
  have hXn_ae : ∀ n, AEMeasurable (fun p : Phase × C(ℝ≥0, Pos) =>
      (trkS3_mollPath hT hD hν0 (ε n) (hεpos n) p t).1) (oneLaw fIn W) := by
    intro n
    have hcont := trkS3_mollPath_continuous_eval hT hD hν0 hν1 (ε n) (hεpos n) ht
    have hswap : Measurable (fun p : Phase × C(ℝ≥0, Pos) => (p.2, p.1)) :=
      measurable_snd.prodMk measurable_fst
    exact ((continuous_fst.comp hcont).measurable.comp hswap).aemeasurable
  have hX_ae : AEMeasurable (fun p : Phase × C(ℝ≥0, Pos) => (γ p t).1)
      (oneLaw fIn W) :=
    measurable_fst.comp_aemeasurable (hD.aemeasurable t ht)
  have hf_aestrong : ∀ (μ : Measure Pos), AEStronglyMeasurable f μ :=
    fun μ => hf_cont.measurable.aestronglyMeasurable
  have hleft : ∀ n, ∫ p, F n p ∂(oneLaw fIn W) =
      ∫ x, f x ∂(trkS3_rho fIn W (trkS3_mollPath hT hD hν0 (ε n) (hεpos n)) t) := by
    intro n
    unfold trkS3_rho
    exact (integral_map (hXn_ae n) (hf_aestrong _)).symm
  have hright : ∫ p, G p ∂(oneLaw fIn W) =
      ∫ x, f x ∂(trkS3_rho fIn W γ t) := by
    unfold trkS3_rho
    exact (integral_map hX_ae (hf_aestrong _)).symm
  have htend' : Tendsto (fun n => ∫ p, F n p ∂(oneLaw fIn W)) atTop
      (𝓝 (∫ p, G p ∂(oneLaw fIn W))) := hdom_conv
  simpa [hleft, hright] using htend'

/-- **Formula for the spatial density bound.**  There is `M > 0`, depending only on
`T, C₀, m, κ`, such that for every `IsData` datum and every `t ∈ [0,T]`,
`trkS3_rho fIn W γ t ≤ M • volume`. -/
theorem trkS3_rho_dominated {T C₀ m κ : ℝ}
    (hT : 0 < T) (hm : 3 < m) (hκ : 0 < κ) :
    ∃ M : ℝ, 0 < M ∧
      ∀ (ν : ℝ), 0 ≤ ν → ν ≤ 1 →
        ∀ (fIn : Phase → ℝ) (W : Measure C(ℝ≥0, Pos)) (E : ℝ → Pos → Pos)
          (γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase),
          IsData T C₀ m κ ν fIn W E γ →
          ∀ t ∈ Icc (0 : ℝ) T,
            trkS3_rho fIn W γ t ≤ ENNReal.ofReal M • (volume : Measure Pos) := by
  classical
  obtain ⟨M0, hM0pos, hM0⟩ := trkS2_all.2.2 T C₀ m κ hT hm hκ
  refine ⟨M0, hM0pos, ?_⟩
  intro ν hν0 hν1 fIn W E γ hD t ht
  have hInitProb : IsProbabilityMeasure (initialMeasure fIn) :=
    trkS1_isProbabilityMeasure_initialMeasure fIn hD.mass
  have hWProb : IsProbabilityMeasure W := hD.wiener.isProbabilityMeasure
  have hOneProb : IsProbabilityMeasure (oneLaw fIn W) := by
    unfold oneLaw
    infer_instance
  -- mollification scales `ε n = (n+1)⁻¹`
  let ε : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hεpos : ∀ n, 0 < ε n := by
    intro n
    dsimp [ε]
    positivity
  have hεlim : Tendsto ε atTop (𝓝 0) := by
    have h : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    simpa [ε] using h
  -- domination for each mollified law
  have hdomn : ∀ n : ℕ,
      trkS3_rho fIn W (trkS3_mollPath hT hD hν0 (ε n) (hεpos n)) t ≤
        ENNReal.ofReal M0 • (volume : Measure Pos) :=
    fun n => trkS3_rho_moll_le hT hν0 hν1 hD hM0pos hM0 (ε n) (hεpos n) ht
  have hprob_n : ∀ n : ℕ,
      IsProbabilityMeasure (trkS3_rho fIn W (trkS3_mollPath hT hD hν0 (ε n) (hεpos n)) t) := by
    intro n
    unfold trkS3_rho
    infer_instance
  have hprob : IsProbabilityMeasure (trkS3_rho fIn W γ t) := by
    unfold trkS3_rho
    infer_instance
  have hweak := trkS3_rho_moll_tendsto hT hν0 hν1 hD ε hεpos hεlim ht
  exact trkS3_measure_le_of_weak_limit hM0pos hprob_n hprob hdomn hweak

end VPFPChaos.Tracking.S3
