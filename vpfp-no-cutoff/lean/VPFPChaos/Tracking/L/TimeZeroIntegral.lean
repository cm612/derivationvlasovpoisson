module

public import VPFPChaos.Tracking.Statements
public import VPFPChaos.Tracking.L.KernelTranslation
public import VPFPChaos.Tracking.L.SpatialDensity
public import VPFPChaos.Tracking.L.InitialForce
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
public import Mathlib.MeasureTheory.Measure.Regular

/-!
# Block L: time-zero continuity, measure-theoretic integral layer

This file contains the measure-theoretic part of the proof that the reference
field `E s (γ p s).1` is continuous at time `0` for almost every datum `p`.
The main steps are:

* rewriting the convolution `E s x` against `oneLaw fIn W` as a Bochner
  integral over the single-particle law;
* an unconditional `L¹` triangle inequality for Bochner integrals of
  measurable functions that may fail to be integrable (Lean's default value
  `0` is handled by a case distinction);
* convergence to `0` of `∫⁻ x, ‖E s x - E 0 x‖ ∂μ` via Tonelli's theorem and
  the translation continuity of `kC` in `L¹(μ)`.

No regularity of the reference field beyond `IsData` is used.
-/

@[expose] public section

namespace VPFPChaos.Tracking

open CoulombCutoff MeasureTheory Set Filter Topology
open scoped NNReal ENNReal
open VPFPChaos.Tracking.X2

/-- Under `IsData` the constant `C₀` is positive. -/
lemma trkL_tz_C0_pos {T C₀ m κ ν : ℝ} {fIn : Phase → ℝ}
    {W : Measure C(ℝ≥0, Pos)} {E : ℝ → Pos → Pos}
    {γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase}
    (hdata : IsData T C₀ m κ ν fIn W E γ) : 0 < C₀ := by
  by_contra hC
  have hC0 : C₀ ≤ 0 := le_of_not_gt hC
  have hfzero : ∀ z : Phase, fIn z = 0 := by
    intro z
    have hb := hdata.bound z
    have hpoly : 0 < (1 + ‖z.1‖ ^ 2) ^ (-(m / 2)) :=
      Real.rpow_pos_of_pos (by positivity) _
    have hexp : 0 < Real.exp (-(κ * ‖z.2‖ ^ 2)) := Real.exp_pos _
    have hprod : C₀ * (1 + ‖z.1‖ ^ 2) ^ (-(m / 2)) * Real.exp (-(κ * ‖z.2‖ ^ 2)) ≤ 0 := by
      have h1 : C₀ * (1 + ‖z.1‖ ^ 2) ^ (-(m / 2)) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hC0 hpoly.le
      exact mul_nonpos_of_nonpos_of_nonneg h1 hexp.le
    exact le_antisymm (hb.trans hprod) (hdata.nonneg z)
  have hmass0 : ∫⁻ z : Phase, ENNReal.ofReal (fIn z) = 0 := by
    simp [hfzero]
  rw [hdata.mass] at hmass0
  exact one_ne_zero hmass0

/-- `oneLaw fIn W` is a probability measure under `IsData`. -/
lemma trkL_tz_oneLaw_isProbability {T C₀ m κ ν : ℝ} {fIn : Phase → ℝ}
    {W : Measure C(ℝ≥0, Pos)} {E : ℝ → Pos → Pos}
    {γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase}
    (hdata : IsData T C₀ m κ ν fIn W E γ) :
    IsProbabilityMeasure (oneLaw fIn W) := by
  unfold oneLaw
  have hμ : IsProbabilityMeasure (initialMeasure fIn) :=
    trkL_initialMeasure_isProbabilityMeasure hdata.measurable hdata.nonneg hdata.mass
  have hW : IsProbabilityMeasure W := hdata.wiener.isProbabilityMeasure
  haveI : IsProbabilityMeasure (initialMeasure fIn) := hμ
  haveI : IsProbabilityMeasure W := hW
  infer_instance

/-- The law of the initial position `(p.1).1` under `oneLaw fIn W` is the spatial
marginal `trkL_spatialMeasure fIn`. -/
lemma trkL_tz_map_initial_pos {fIn : Phase → ℝ} {W : Measure C(ℝ≥0, Pos)}
    (hW : IsProbabilityMeasure W) :
    (oneLaw fIn W).map (fun p : Phase × C(ℝ≥0, Pos) => (p.1).1)
      = trkL_spatialMeasure fIn := by
  haveI := hW
  unfold oneLaw trkL_spatialMeasure
  rw [show (fun p : Phase × C(ℝ≥0, Pos) => (p.1).1)
      = Prod.fst ∘ (Prod.fst : Phase × C(ℝ≥0, Pos) → Phase) from rfl]
  rw [← Measure.map_map measurable_fst measurable_fst, Measure.map_fst_prod]
  simp [measure_univ]

/-- For `s ∈ [0,T]`, `E s x` is the Bochner integral of the Coulomb kernel
against the law of `(γ p s).1` under `oneLaw fIn W`. -/
lemma trkL_tz_E_eq_integral {T C₀ m κ ν : ℝ} {fIn : Phase → ℝ}
    {W : Measure C(ℝ≥0, Pos)} {E : ℝ → Pos → Pos}
    {γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase}
    (hdata : IsData T C₀ m κ ν fIn W E γ) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) T) (x : Pos) :
    E s x = ∫ p : Phase × C(ℝ≥0, Pos), kC (x - (γ p s).1) ∂(oneLaw fIn W) := by
  rw [hdata.field_eq s hs x]
  have hX : AEMeasurable (fun p : Phase × C(ℝ≥0, Pos) => (γ p s).1) (oneLaw fIn W) :=
    measurable_fst.comp_aemeasurable (hdata.aemeasurable s hs)
  have hmeas : AEStronglyMeasurable (fun y : Pos => kC (x - y))
      ((oneLaw fIn W).map fun p : Phase × C(ℝ≥0, Pos) => (γ p s).1) := by
    have hk : Measurable fun y : Pos => kC (x - y) :=
      trkL_kC_measurable.comp (measurable_const.sub measurable_id)
    exact hk.aestronglyMeasurable
  exact integral_map hX hmeas

/-- **Unconditional `L¹` bound for differences of Bochner integrals.**
For measurable `f, g : α → Pos`, without assuming integrability, one has
`‖∫ f - ∫ g‖ ≤ ∫⁻ ‖f - g‖`, where Lean's default value `0` for a
non-integrable Bochner integral is harmless. -/
lemma trkL_tz_ofReal_norm_integral_sub_le {α : Type*} [MeasurableSpace α]
    {P : Measure α} {f g : α → Pos}
    (hf : AEStronglyMeasurable f P) (hg : AEStronglyMeasurable g P) :
    ENNReal.ofReal ‖∫ a, f a ∂P - ∫ a, g a ∂P‖
      ≤ ∫⁻ a, ENNReal.ofReal ‖f a - g a‖ ∂P := by
  by_cases hfi : Integrable f P <;> by_cases hgi : Integrable g P
  · have hsub : Integrable (fun a => f a - g a) P := hfi.sub hgi
    have hEq : ∫ a, f a ∂P - ∫ a, g a ∂P = ∫ a, (f a - g a) ∂P :=
      (integral_sub hfi hgi).symm
    rw [hEq]
    calc ENNReal.ofReal ‖∫ a, (f a - g a) ∂P‖
        ≤ ENNReal.ofReal (∫ a, ‖f a - g a‖ ∂P) :=
          ENNReal.ofReal_le_ofReal (norm_integral_le_integral_norm _)
      _ = ∫⁻ a, ENNReal.ofReal ‖f a - g a‖ ∂P :=
          ofReal_integral_eq_lintegral_ofReal hsub.norm
            (Filter.Eventually.of_forall fun _ => norm_nonneg _)
  · have htop : ∫⁻ a, ENNReal.ofReal ‖f a - g a‖ ∂P = ⊤ := by
      by_contra hne
      have hlt : ∫⁻ a, ENNReal.ofReal ‖f a - g a‖ ∂P < ⊤ :=
        lt_top_iff_ne_top.mpr hne
      have hint : Integrable (fun a => f a - g a) P := by
        refine ⟨hf.sub hg, ?_⟩
        rw [hasFiniteIntegral_iff_norm]
        exact hlt
      have hgint : Integrable g P := by
        have h := hfi.sub hint
        refine h.congr (Filter.Eventually.of_forall fun a => ?_)
        exact sub_sub_cancel (f a) (g a)
      exact hgi hgint
    rw [htop]
    exact le_top
  · have htop : ∫⁻ a, ENNReal.ofReal ‖f a - g a‖ ∂P = ⊤ := by
      by_contra hne
      have hlt : ∫⁻ a, ENNReal.ofReal ‖f a - g a‖ ∂P < ⊤ :=
        lt_top_iff_ne_top.mpr hne
      have hint : Integrable (fun a => f a - g a) P := by
        refine ⟨hf.sub hg, ?_⟩
        rw [hasFiniteIntegral_iff_norm]
        exact hlt
      have hfint : Integrable f P := by
        have h := hint.add hgi
        refine h.congr (Filter.Eventually.of_forall fun a => ?_)
        exact sub_add_cancel (f a) (g a)
      exact hfi hfint
    rw [htop]
    exact le_top
  · rw [integral_undef hfi, integral_undef hgi]
    simp


/-- **`L¹(μ)` convergence of the reference field at time zero.**  Under `IsData`,
the spatial-law integral `∫⁻ x, ‖E s x - E 0 x‖` tends to `0` as `s ↓ 0`.
The proof rewrites `E s x` as a Bochner integral over `oneLaw fIn W`, applies
the unconditional integral-difference bound, swaps the two nonnegative
integrals by Tonelli's theorem, and uses dominated convergence in the noise
variable with the spatial translation-continuity bound. -/
lemma trkL_tz_E_lintegral_tendsto_zero
    {T C₀ m κ ν : ℝ} (hT : 0 < T) (hm : 3 < m) (hκ : 0 < κ)
    {fIn : Phase → ℝ} {W : Measure C(ℝ≥0, Pos)} {E : ℝ → Pos → Pos}
    {γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase}
    (hdata : IsData T C₀ m κ ν fIn W E γ) :
    Tendsto (fun s : ℝ => ∫⁻ x : Pos, ENNReal.ofReal ‖E s x - E 0 x‖
      ∂(trkL_spatialMeasure fIn)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  set μ : Measure Pos := trkL_spatialMeasure fIn with hμ
  set P : Measure (Phase × C(ℝ≥0, Pos)) := oneLaw fIn W with hP
  have hμprob : IsProbabilityMeasure μ := trkL_spatialMeasure_isProbability hdata
  have hPprob : IsProbabilityMeasure P := trkL_tz_oneLaw_isProbability hdata
  have hC₀ : 0 < C₀ := trkL_tz_C0_pos hdata
  have hT0 : (0 : ℝ) ∈ Icc (0 : ℝ) T := ⟨le_rfl, hT.le⟩
  let H : ℝ → Pos → (Phase × C(ℝ≥0, Pos)) → ℝ≥0∞ := fun s x p =>
    ENNReal.ofReal ‖kC (x - (γ p s).1) - kC (x - (γ p 0).1)‖
  have hH_ae : ∀ s : ℝ, s ∈ Icc (0 : ℝ) T →
      AEMeasurable (Function.uncurry (H s)) (μ.prod P) := by
    intro s hs
    have hXs : AEMeasurable (fun p : Phase × C(ℝ≥0, Pos) => (γ p s).1) P :=
      measurable_fst.comp_aemeasurable (hdata.aemeasurable s hs)
    have hX0 : AEMeasurable (fun p : Phase × C(ℝ≥0, Pos) => (γ p 0).1) P :=
      measurable_fst.comp_aemeasurable (hdata.aemeasurable 0 hT0)
    have hx : AEMeasurable (fun q : Pos × (Phase × C(ℝ≥0, Pos)) => q.1) (μ.prod P) :=
      measurable_fst.aemeasurable
    have hXsP : AEMeasurable (fun q : Pos × (Phase × C(ℝ≥0, Pos)) =>
        (γ q.2 s).1) (μ.prod P) := hXs.comp_snd
    have hX0P : AEMeasurable (fun q : Pos × (Phase × C(ℝ≥0, Pos)) =>
        (γ q.2 0).1) (μ.prod P) := hX0.comp_snd
    have h1 : AEMeasurable (fun q : Pos × (Phase × C(ℝ≥0, Pos)) =>
        q.1 - (γ q.2 s).1) (μ.prod P) := hx.sub hXsP
    have h2 : AEMeasurable (fun q : Pos × (Phase × C(ℝ≥0, Pos)) =>
        q.1 - (γ q.2 0).1) (μ.prod P) := hx.sub hX0P
    have hk1 : AEMeasurable (fun q : Pos × (Phase × C(ℝ≥0, Pos)) =>
        kC (q.1 - (γ q.2 s).1)) (μ.prod P) :=
      trkL_kC_measurable.comp_aemeasurable h1
    have hk2 : AEMeasurable (fun q : Pos × (Phase × C(ℝ≥0, Pos)) =>
        kC (q.1 - (γ q.2 0).1)) (μ.prod P) :=
      trkL_kC_measurable.comp_aemeasurable h2
    have hsub : AEMeasurable (fun q : Pos × (Phase × C(ℝ≥0, Pos)) =>
        kC (q.1 - (γ q.2 s).1) - kC (q.1 - (γ q.2 0).1)) (μ.prod P) := hk1.sub hk2
    have hnorm : AEMeasurable (fun q : Pos × (Phase × C(ℝ≥0, Pos)) =>
        ‖kC (q.1 - (γ q.2 s).1) - kC (q.1 - (γ q.2 0).1)‖) (μ.prod P) :=
      continuous_norm.measurable.comp_aemeasurable hsub
    change AEMeasurable (fun q : Pos × (Phase × C(ℝ≥0, Pos)) =>
      ENNReal.ofReal ‖kC (q.1 - (γ q.2 s).1) - kC (q.1 - (γ q.2 0).1)‖) (μ.prod P)
    exact ENNReal.measurable_ofReal.comp_aemeasurable hnorm
  let G : ℝ → (Phase × C(ℝ≥0, Pos)) → ℝ≥0∞ := fun s p => ∫⁻ x : Pos, H s x p ∂μ
  have hG_tendsto : Tendsto (fun s : ℝ => ∫⁻ p, G s p ∂P)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hbound : ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ᵐ p ∂P,
        G s p ≤ ENNReal.ofReal (2 * (trkL_spatialConst C₀ κ * (8 * Real.pi) + 1)) := by
      refine Eventually.of_forall fun s => ?_
      refine Eventually.of_forall fun p => ?_
      exact trkL_kernel_diff_lintegral_le_add hC₀ hm hκ hdata _ _
    have hmeasG : ∀ᶠ s in 𝓝[>] (0 : ℝ), AEMeasurable (G s) P := by
      filter_upwards [Ioo_mem_nhdsGT hT] with s hs
      exact (hH_ae s ⟨hs.1.le, hs.2.le⟩).lintegral_prod_left
    have hfin_bound : ∫⁻ _p : Phase × C(ℝ≥0, Pos),
        ENNReal.ofReal (2 * (trkL_spatialConst C₀ κ * (8 * Real.pi) + 1)) ∂P ≠ ∞ := by
      haveI : IsProbabilityMeasure P := hPprob
      rw [lintegral_const]
      have h1 : P Set.univ = 1 := measure_univ
      rw [h1, mul_one]
      exact ENNReal.ofReal_ne_top
    have hlimG : ∀ᵐ p ∂P, Tendsto (fun s : ℝ => G s p) (𝓝[>] (0 : ℝ))
        (𝓝 ((fun _ : Phase × C(ℝ≥0, Pos) => (0 : ℝ≥0∞)) p)) := by
      filter_upwards [hdata.solves] with p hp
      have hmem_nhds : Icc (0 : ℝ) T ∈ 𝓝[>] (0 : ℝ) := by
        apply mem_of_superset (Ioo_mem_nhdsGT hT)
        intro x hx
        exact ⟨hx.1.le, hx.2.le⟩
      have hle_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝[Icc (0 : ℝ) T] (0 : ℝ) :=
        nhdsWithin_le_iff.mpr hmem_nhds
      have hcont0 : ContinuousWithinAt (fun s : ℝ => (γ p s).1) (Icc (0 : ℝ) T) 0 :=
        (continuous_fst.comp_continuousOn hp.continuousOn).continuousWithinAt hT0
      have ha : Tendsto (fun s : ℝ => (γ p s).1) (𝓝[>] (0 : ℝ)) (𝓝 ((γ p 0).1)) :=
        hcont0.tendsto.mono_left hle_nhds
      have h := trkL_kernel_diff_lintegral_tendsto_zero hC₀ hm hκ hdata ha
      simpa [G, H] using h
    have hGint := tendsto_lintegral_filter_of_dominated_convergence'
      (μ := P) (l := 𝓝[>] (0 : ℝ)) (F := G)
      (f := fun _ : Phase × C(ℝ≥0, Pos) => (0 : ℝ≥0∞))
      (bound := fun _ : Phase × C(ℝ≥0, Pos) =>
        ENNReal.ofReal (2 * (trkL_spatialConst C₀ κ * (8 * Real.pi) + 1)))
      hmeasG hbound hfin_bound hlimG
    simpa using hGint
  have hLe : ∀ s : ℝ, s ∈ Icc (0 : ℝ) T →
      ∫⁻ x : Pos, ENNReal.ofReal ‖E s x - E 0 x‖ ∂μ
        ≤ ∫⁻ p, G s p ∂P := by
    intro s hs
    have hpt : ∀ x : Pos,
        ENNReal.ofReal ‖E s x - E 0 x‖ ≤ ∫⁻ p, H s x p ∂P := by
      intro x
      have hEeq := trkL_tz_E_eq_integral hdata hs x
      have hE0eq := trkL_tz_E_eq_integral hdata hT0 x
      let f : (Phase × C(ℝ≥0, Pos)) → Pos := fun p => kC (x - (γ p s).1)
      let g : (Phase × C(ℝ≥0, Pos)) → Pos := fun p => kC (x - (γ p 0).1)
      have hXs : AEMeasurable (fun p : Phase × C(ℝ≥0, Pos) => (γ p s).1) P :=
        measurable_fst.comp_aemeasurable (hdata.aemeasurable s hs)
      have hX0 : AEMeasurable (fun p : Phase × C(ℝ≥0, Pos) => (γ p 0).1) P :=
        measurable_fst.comp_aemeasurable (hdata.aemeasurable 0 hT0)
      have hf_ae : AEStronglyMeasurable f P := by
        have h1 : AEMeasurable (fun p : Phase × C(ℝ≥0, Pos) => x - (γ p s).1) P :=
          (aemeasurable_const (μ := P) (b := x)).sub hXs
        exact (trkL_kC_measurable.comp_aemeasurable h1).aestronglyMeasurable
      have hg_ae : AEStronglyMeasurable g P := by
        have h1 : AEMeasurable (fun p : Phase × C(ℝ≥0, Pos) => x - (γ p 0).1) P :=
          (aemeasurable_const (μ := P) (b := x)).sub hX0
        exact (trkL_kC_measurable.comp_aemeasurable h1).aestronglyMeasurable
      have hineq := trkL_tz_ofReal_norm_integral_sub_le (P := P) hf_ae hg_ae
      rw [← hEeq, ← hE0eq] at hineq
      simpa [f, g, H] using hineq
    calc ∫⁻ x : Pos, ENNReal.ofReal ‖E s x - E 0 x‖ ∂μ
        ≤ ∫⁻ x : Pos, ∫⁻ p, H s x p ∂P ∂μ := lintegral_mono hpt
      _ = ∫⁻ p : Phase × C(ℝ≥0, Pos), ∫⁻ x : Pos, H s x p ∂μ ∂P :=
          lintegral_lintegral_swap (hH_ae s hs)
      _ = ∫⁻ p, G s p ∂P := rfl
  refine ENNReal.tendsto_nhds_zero.mpr ?_
  intro ε hε
  have hsmallG := ENNReal.tendsto_nhds_zero.mp hG_tendsto ε hε
  filter_upwards [hsmallG, Ioo_mem_nhdsGT hT] with s hsG hsI
  calc ∫⁻ x : Pos, ENNReal.ofReal ‖E s x - E 0 x‖ ∂μ
      ≤ ∫⁻ p, G s p ∂P := hLe s ⟨hsI.1.le, hsI.2.le⟩
    _ ≤ ε := hsG

end VPFPChaos.Tracking
