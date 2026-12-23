module

public import VPFPChaos.Hierarchy.Mollify
public import Mathlib.Analysis.Convolution
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Function.L1Space.Integrable

/-!
# Group E2 (part 2): mollifier limits `δ → 0`

For a finite-dimensional real normed space `E` with Haar measure, the convolution
`mollConv φ f z = ∫ φ (z - y) • f y` with a mollifier `φ = mollifier δ` converges to `f` in
`L¹` and in `L²` as `δ → 0`, and the mollified commutator `commK` tends to zero in `L¹`.
The flux helpers `tendsto_integral_mul_of_sq` and `tendsto_integral_mul_of_L1` are the
ε-free limit arguments used for the flux term.

Main declarations: `mollConv`, `exists_integral_norm_mollConv_sub_le`,
`exists_integral_norm_sq_mollConv_sub_le`, `exists_integral_norm_commK_le`,
`tendsto_integral_mul_of_sq`, `tendsto_integral_mul_of_L1`.
-/

@[expose] public section

namespace VPFPChaos.Hierarchy

open MeasureTheory Filter Topology Metric Set

section mollLim

set_option linter.unusedSectionVars false

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]

/-- Convolution `(φ ⋆ f)(z) = ∫ φ(z - y) • f y dy` of a kernel `φ : E → ℝ` with a `V`-valued function. -/
noncomputable def mollConv {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (φ : E → ℝ)
    (f : E → V) (z : E) : V :=
  ∫ y, φ (z - y) • f y

theorem mollConv_eq_convolution (φ f : E → ℝ) (z : E) :
    mollConv φ f z = convolution f φ (ContinuousLinearMap.mul ℝ ℝ) volume z := by
  unfold mollConv convolution
  simp only [smul_eq_mul, ContinuousLinearMap.mul_apply']
  congr 1
  funext y
  ring

/-- Pointwise bound by the convolution of norms. -/
theorem norm_mollConv_le {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {φ : E → ℝ}
    (hφ : ∀ x, 0 ≤ φ x) (f : E → V) (z : E) :
    ‖mollConv φ f z‖ ≤ ∫ y, φ (z - y) * ‖f y‖ := by
  unfold mollConv
  refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
  congr 1
  funext y
  rw [norm_smul, Real.norm_of_nonneg (hφ _)]

/-- Mass identity: the integral of a real convolution is the product of the integrals. -/
theorem integral_mollConv_real {φ f : E → ℝ} (hφ : Integrable φ) (hf : Integrable f) :
    ∫ z, mollConv φ f z = (∫ y, f y) * ∫ y, φ y := by
  have h := integral_convolution (μ := (volume : Measure E)) (ν := (volume : Measure E))
    (ContinuousLinearMap.mul ℝ ℝ) hf hφ
  simp_rw [mollConv_eq_convolution]
  rw [h]
  simp

/-- `L¹` contraction of the mollified `V`-valued function, for a probability kernel. -/
theorem integral_norm_mollConv_le {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {φ : E → ℝ}
    (hφ0 : ∀ x, 0 ≤ φ x) (hφi : Integrable φ) (hφ1 : ∫ x, φ x = 1) (f : E → V)
    (hf : Integrable f) :
    ∫ z, ‖mollConv φ f z‖ ≤ ∫ y, ‖f y‖ := by
  have hn : Integrable (fun y => ‖f y‖) := hf.norm
  have hconv : Integrable (fun z => mollConv φ (fun y => ‖f y‖) z) := by
    simp_rw [mollConv_eq_convolution]
    exact hn.integrable_convolution (ContinuousLinearMap.mul ℝ ℝ) hφi
  calc ∫ z, ‖mollConv φ f z‖
      ≤ ∫ z, mollConv φ (fun y => ‖f y‖) z := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun z => norm_nonneg _) hconv
          (Eventually.of_forall fun z => ?_)
        unfold mollConv
        refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
        congr 1
        funext y
        rw [norm_smul, Real.norm_of_nonneg (hφ0 _), smul_eq_mul]
    _ = (∫ y, ‖f y‖) * ∫ y, φ y := integral_mollConv_real hφi hn
    _ = ∫ y, ‖f y‖ := by rw [hφ1, mul_one]

/-- Cauchy–Schwarz (Jensen) for a probability kernel `φ(z - ·)`: the square of the mollified
nonnegative function is at most the mollified square. -/
theorem sq_mollConv_le_real {φ a : E → ℝ} {Cφ : ℝ} (hφ0 : ∀ x, 0 ≤ φ x) (hφb : ∀ x, |φ x| ≤ Cφ)
    (hφi : Integrable φ) (hφ1 : ∫ x, φ x = 1) (hφm : Measurable φ)
    (hai : Integrable a) (ha2 : Integrable (fun y => a y ^ 2)) (z : E) :
    (∫ y, φ (z - y) * a y) ^ 2 ≤ ∫ y, φ (z - y) * a y ^ 2 := by
  have hψi : Integrable (fun y => φ (z - y)) := hφi.comp_sub_left z
  have hψ1 : ∫ y, φ (z - y) = 1 := by rw [integral_sub_left_eq_self φ]; exact hφ1
  have hψm : AEStronglyMeasurable (fun y => φ (z - y)) :=
    (hφm.comp (measurable_const.sub measurable_id)).aestronglyMeasurable
  have hψb : ∀ᵐ y ∂(volume : Measure E), ‖φ (z - y)‖ ≤ Cφ :=
    ae_of_all _ fun y => by rw [Real.norm_eq_abs]; exact hφb _
  have hA : Integrable (fun y => φ (z - y) * a y) := Integrable.bdd_mul hai hψm hψb
  have hB : Integrable (fun y => φ (z - y) * a y ^ 2) := Integrable.bdd_mul ha2 hψm hψb
  set m := ∫ y, φ (z - y) * a y with hm
  have hnn : 0 ≤ ∫ y, φ (z - y) * (a y - m) ^ 2 :=
    integral_nonneg fun y => mul_nonneg (hφ0 _) (sq_nonneg _)
  have e : (fun y => φ (z - y) * (a y - m) ^ 2)
      = fun y => (φ (z - y) * a y ^ 2 - (2 * m) * (φ (z - y) * a y)) + m ^ 2 * φ (z - y) := by
    funext y; ring
  have expand : ∫ y, φ (z - y) * (a y - m) ^ 2
      = (∫ y, φ (z - y) * a y ^ 2) - 2 * m * m + m ^ 2 := by
    have hI1 : Integrable (fun y => φ (z - y) * a y ^ 2 - 2 * m * (φ (z - y) * a y)) :=
      hB.sub (hA.const_mul _)
    have hI2 : Integrable (fun y => m ^ 2 * φ (z - y)) := hψi.const_mul _
    rw [e, integral_add hI1 hI2, integral_sub hB (hA.const_mul _), integral_const_mul,
      integral_const_mul, hψ1]
    ring
  nlinarith [hnn, expand]

/-- Pointwise `L²` bound for the mollified `V`-valued function. -/
theorem norm_sq_mollConv_le {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {φ : E → ℝ}
    {Cφ : ℝ} (hφ0 : ∀ x, 0 ≤ φ x) (hφb : ∀ x, |φ x| ≤ Cφ) (hφi : Integrable φ)
    (hφ1 : ∫ x, φ x = 1) (hφm : Measurable φ) (f : E → V) (hf1 : Integrable (fun y => ‖f y‖))
    (hf2 : Integrable (fun y => ‖f y‖ ^ 2)) (z : E) :
    ‖mollConv φ f z‖ ^ 2 ≤ ∫ y, φ (z - y) * ‖f y‖ ^ 2 := by
  have h1 := norm_mollConv_le hφ0 f z
  have h2 := sq_mollConv_le_real hφ0 hφb hφi hφ1 hφm hf1 hf2 z
  have h0 : 0 ≤ ∫ y, φ (z - y) * ‖f y‖ :=
    integral_nonneg fun y => mul_nonneg (hφ0 _) (norm_nonneg _)
  calc ‖mollConv φ f z‖ ^ 2 ≤ (∫ y, φ (z - y) * ‖f y‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ ≤ _ := h2

/-- `L²` contraction of the mollified `V`-valued function. -/
theorem integral_norm_sq_mollConv_le {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {φ : E → ℝ} {Cφ : ℝ} (hφ0 : ∀ x, 0 ≤ φ x) (hφb : ∀ x, |φ x| ≤ Cφ) (hφi : Integrable φ)
    (hφ1 : ∫ x, φ x = 1) (hφm : Measurable φ) (f : E → V)
    (hf1 : Integrable (fun y => ‖f y‖)) (hf2 : Integrable (fun y => ‖f y‖ ^ 2)) :
    ∫ z, ‖mollConv φ f z‖ ^ 2 ≤ ∫ y, ‖f y‖ ^ 2 := by
  have hconv : Integrable (fun z => mollConv φ (fun y => ‖f y‖ ^ 2) z) := by
    simp_rw [mollConv_eq_convolution]
    exact hf2.integrable_convolution (ContinuousLinearMap.mul ℝ ℝ) hφi
  calc ∫ z, ‖mollConv φ f z‖ ^ 2 ≤ ∫ z, mollConv φ (fun y => ‖f y‖ ^ 2) z := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun z => by positivity) hconv
          (Eventually.of_forall fun z => ?_)
        unfold mollConv
        simp only [smul_eq_mul]
        exact norm_sq_mollConv_le hφ0 hφb hφi hφ1 hφm f hf1 hf2 z
    _ = (∫ y, ‖f y‖ ^ 2) * ∫ y, φ y := integral_mollConv_real hφi hf2
    _ = ∫ y, ‖f y‖ ^ 2 := by rw [hφ1, mul_one]

/-- A generic integral bound: a nonnegative function vanishing off a compact set `K` and bounded by
`c` on `K` has integral at most `c · vol(K)`. -/
theorem integral_le_of_support_le {F : E → ℝ} {K : Set E} (hK : IsCompact K) {c : ℝ}
    (hF0 : ∀ z, 0 ≤ F z) (hFc : ∀ z ∈ K, F z ≤ c) (hFout : ∀ z, z ∉ K → F z = 0) :
    ∫ z, F z ≤ c * (volume K).toReal := by
  have hmeas : MeasurableSet K := hK.isClosed.measurableSet
  have hint : Integrable (K.indicator fun _ => c) :=
    (integrable_indicator_iff hmeas).mpr
      (integrableOn_const (hK.measure_lt_top).ne)
  calc ∫ z, F z ≤ ∫ z, K.indicator (fun _ => c) z := by
        refine integral_mono_of_nonneg (Eventually.of_forall hF0) hint
          (Eventually.of_forall fun z => ?_)
        by_cases hz : z ∈ K
        · rw [indicator_of_mem hz]; exact hFc z hz
        · rw [indicator_of_notMem hz, hFout z hz]
    _ = c * (volume K).toReal := by
        rw [integral_indicator_const _ hmeas, Measure.real, smul_eq_mul, mul_comm]

/-- The mollifier is bounded. -/
theorem mollifier_abs_le (δ : ℝ) (hδ : 0 < δ) :
    ∃ C : ℝ, ∀ x : E, |mollifier (E := E) δ hδ x| ≤ C := by
  obtain ⟨C, hC⟩ := (mollifier_contDiff (E := E) ⊤ δ hδ).continuous.bounded_above_of_compact_support
    (mollifier_hasCompactSupport (E := E) δ hδ)
  exact ⟨C, fun x => by simpa [Real.norm_eq_abs] using hC x⟩

/-- Pointwise estimate for a continuous compactly supported `V`-valued function with modulus `ε`
at scale `δ ≤ 1`: the mollification differs from the function by at most `ε`. -/
theorem norm_mollConv_sub_self_le {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [CompleteSpace V] (δ : ℝ)
    (hδ : 0 < δ) {f : E → V} (hfc : Continuous f) (hfs : HasCompactSupport f)
    {ε : ℝ} (hε : ∀ y z : E, dist y z < δ → ‖f y - f z‖ ≤ ε) (z : E) :
    ‖mollConv (mollifier (E := E) δ hδ) f z - f z‖ ≤ ε := by
  have hφ0 := mollifier_nonneg (E := E) δ hδ
  have hmass : ∫ y, mollifier (E := E) δ hδ (z - y) = 1 := by
    rw [integral_sub_left_eq_self (mollifier (E := E) δ hδ) volume z]
    exact mollifier_integral δ hδ
  have hφc : Continuous (fun y => mollifier (E := E) δ hδ (z - y)) :=
    (contDiff_shift_mollifier δ hδ z).continuous
  have hφs := hasCompactSupport_shift_mollifier (E := E) δ hδ z
  have hfint : Integrable (fun y => mollifier (E := E) δ hδ (z - y) • f y) :=
    (hφc.smul hfc).integrable_of_hasCompactSupport (hφs.smul_right)
  have hc : Integrable (fun y => mollifier (E := E) δ hδ (z - y) • f z) :=
    (hφc.smul continuous_const).integrable_of_hasCompactSupport (hφs.smul_right)
  have hcz : ∫ y, mollifier (E := E) δ hδ (z - y) • f z = f z := by
    rw [integral_smul_const, hmass, one_smul]
  have hsub : mollConv (mollifier (E := E) δ hδ) f z - f z
      = ∫ y, mollifier (E := E) δ hδ (z - y) • (f y - f z) := by
    unfold mollConv
    simp only [smul_sub]
    rw [integral_sub hfint hc, hcz]
  rw [hsub]
  refine (norm_integral_le_integral_norm _).trans ?_
  have hb : ∫ y, ‖mollifier (E := E) δ hδ (z - y) • (f y - f z)‖
      ≤ ∫ y, mollifier (E := E) δ hδ (z - y) * ε := by
    refine integral_mono_of_nonneg (Eventually.of_forall fun y => norm_nonneg _)
      (hφc.integrable_of_hasCompactSupport hφs |>.mul_const ε) (Eventually.of_forall fun y => ?_)
    dsimp only
    rw [norm_smul, Real.norm_of_nonneg (hφ0 _)]
    by_cases h : δ ≤ ‖z - y‖
    · rw [mollifier_eq_zero δ hδ h]; simp
    · push_neg at h
      apply mul_le_mul_of_nonneg_left _ (hφ0 _)
      apply hε
      rw [dist_eq_norm, norm_sub_rev]
      exact h
  have hεint : ∫ y, mollifier (E := E) δ hδ (z - y) * ε = ε := by
    rw [integral_mul_const, hmass, one_mul]
  linarith [hb, hεint]

/-- The mollified difference vanishes outside the closed `1`-thickening of the support. -/
theorem mollConv_sub_self_eq_zero {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (δ : ℝ)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) {f : E → V} {z : E}
    (hz : z ∉ Metric.cthickening 1 (tsupport f)) :
    mollConv (mollifier (E := E) δ hδ) f z - f z = 0 := by
  have hfz : f z = 0 := by
    by_contra h
    exact hz (Metric.self_subset_cthickening _ (subset_tsupport f (Function.mem_support.mpr h)))
  have hconv : mollConv (mollifier (E := E) δ hδ) f z = 0 := by
    unfold mollConv
    refine integral_eq_zero_of_ae (Eventually.of_forall fun y => ?_)
    dsimp only
    by_cases hy : f y = 0
    · simp [hy]
    · have hyT : y ∈ tsupport f := subset_tsupport f (Function.mem_support.mpr hy)
      have h0 : mollifier (E := E) δ hδ (z - y) = 0 := by
        by_contra hne
        apply hz
        have hlt : ‖z - y‖ < δ := lt_of_not_ge fun h => hne (mollifier_eq_zero δ hδ h)
        exact Metric.mem_cthickening_of_dist_le z y 1 _ hyT (by rw [dist_eq_norm]; linarith)
      simp [h0]
  rw [hconv, hfz, sub_zero]

/-- `L¹` bound of the mollified difference of a continuous compactly supported function. -/
theorem integral_norm_mollConv_sub_self_le {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [CompleteSpace V] (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) {f : E → V} (hfc : Continuous f)
    (hfs : HasCompactSupport f) {ε : ℝ} (hε : ∀ y z : E, dist y z < δ → ‖f y - f z‖ ≤ ε) :
    ∫ z, ‖mollConv (mollifier (E := E) δ hδ) f z - f z‖
      ≤ ε * (volume (Metric.cthickening 1 (tsupport f))).toReal :=
  integral_le_of_support_le (hfs.isCompact.cthickening) (fun z => norm_nonneg _)
    (fun z _ => norm_mollConv_sub_self_le δ hδ hfc hfs hε z)
    (fun z hz => by rw [mollConv_sub_self_eq_zero δ hδ hδ1 hz, norm_zero])

/-- `L²` bound of the mollified difference of a continuous compactly supported function. -/
theorem integral_norm_sq_mollConv_sub_self_le {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [CompleteSpace V] (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) {f : E → V}
    (hfc : Continuous f) (hfs : HasCompactSupport f) {ε : ℝ}
    (hε : ∀ y z : E, dist y z < δ → ‖f y - f z‖ ≤ ε) :
    ∫ z, ‖mollConv (mollifier (E := E) δ hδ) f z - f z‖ ^ 2
      ≤ ε ^ 2 * (volume (Metric.cthickening 1 (tsupport f))).toReal :=
  integral_le_of_support_le (hfs.isCompact.cthickening) (fun z => by positivity)
    (fun z _ => pow_le_pow_left₀ (norm_nonneg _) (norm_mollConv_sub_self_le δ hδ hfc hfs hε z) 2)
    (fun z hz => by rw [mollConv_sub_self_eq_zero δ hδ hδ1 hz, norm_zero]; simp)

/-- Measurability of the mollification of an a.e. strongly measurable function. -/
theorem aestronglyMeasurable_mollConv {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (φ : E → ℝ) (hφc : Continuous φ) {f : E → V} (hf : AEStronglyMeasurable f volume) :
    AEStronglyMeasurable (fun z => mollConv φ f z) volume := by
  have h1 : AEStronglyMeasurable (fun p : E × E => φ (p.1 - p.2) • f p.2)
      (volume.prod volume) :=
    ((hφc.comp (continuous_fst.sub continuous_snd)).aestronglyMeasurable).smul hf.comp_snd
  exact h1.integral_prod_right'

/-- Integrability of the norm of the mollification of an integrable function. -/
theorem integrable_norm_mollConv {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {φ : E → ℝ}
    (hφ0 : ∀ x, 0 ≤ φ x) (hφi : Integrable φ) (hφc : Continuous φ) {f : E → V}
    (hf : Integrable f) : Integrable (fun z => ‖mollConv φ f z‖) := by
  have hn : Integrable (fun y => ‖f y‖) := hf.norm
  have hconv : Integrable (fun z => mollConv φ (fun y => ‖f y‖) z) := by
    simp_rw [mollConv_eq_convolution]
    exact hn.integrable_convolution (ContinuousLinearMap.mul ℝ ℝ) hφi
  refine Integrable.mono' hconv (aestronglyMeasurable_mollConv φ hφc hf.aestronglyMeasurable).norm
    (Eventually.of_forall fun z => ?_)
  rw [Real.norm_of_nonneg (norm_nonneg _)]
  unfold mollConv
  refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
  congr 1
  funext y
  rw [norm_smul, Real.norm_of_nonneg (hφ0 _), smul_eq_mul]

/-- Linearity of the mollification in the function. -/
theorem mollConv_sub {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    {φ : E → ℝ} {Cφ : ℝ} (hφb : ∀ x, |φ x| ≤ Cφ) (hφm : Measurable φ) {f g : E → V}
    (hf : Integrable f) (hg : Integrable g) (z : E) :
    mollConv φ (fun y => f y - g y) z = mollConv φ f z - mollConv φ g z := by
  have hbd : ∀ h : E → V, Integrable h → Integrable (fun y => φ (z - y) • h y) := by
    intro h hh
    refine Integrable.bdd_smul hh Cφ (hφm.comp (measurable_const.sub measurable_id)).aestronglyMeasurable
      (ae_of_all _ fun y => ?_)
    rw [Real.norm_eq_abs]
    exact hφb _
  unfold mollConv
  simp only [smul_sub]
  exact integral_sub (hbd f hf) (hbd g hg)

/-- The indicator of a compact set with a constant value is integrable. -/
theorem integrable_indicator_const_of_isCompact {K : Set E} (hK : IsCompact K) (c : ℝ) :
    Integrable (K.indicator fun _ => c) :=
  (integrable_indicator_iff hK.isClosed.measurableSet).mpr
    (integrableOn_const (hK.measure_lt_top).ne)

/-- **Mollifier convergence in `L¹`.** For an integrable `V`-valued function, the mollification
`φ_δ ⋆ f` converges to `f` in `L¹` as `δ → 0` (quantified form). -/
theorem exists_integral_norm_mollConv_sub_le {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [CompleteSpace V] {f : E → V} (hf : Integrable f) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ0 : ℝ, 0 < δ0 ∧ ∀ (δ : ℝ) (hδ : 0 < δ), δ ≤ δ0 →
      ∫ z, ‖mollConv (mollifier (E := E) δ hδ) f z - f z‖ ≤ ε := by
  obtain ⟨g, hgs, hgf, hgc, hgi⟩ := hf.exists_hasCompactSupport_integral_sub_le (ε := ε / 3)
    (by positivity)
  set c : ℝ := (volume (Metric.cthickening 1 (tsupport g))).toReal with hc
  have hc0 : 0 ≤ c := ENNReal.toReal_nonneg
  obtain ⟨η, hη, hηd⟩ := Metric.uniformContinuous_iff.mp
    (hgs.uniformContinuous_of_continuous hgc) (ε / (3 * (c + 1))) (by positivity)
  refine ⟨min 1 (η / 2), lt_min one_pos (by positivity), fun δ hδ hle => ?_⟩
  have hδ1 : δ ≤ 1 := hle.trans (min_le_left _ _)
  have hδη : δ < η := by
    have := hle.trans (min_le_right _ _)
    linarith
  have hgε : ∀ y z : E, dist y z < δ → ‖g y - g z‖ ≤ ε / (3 * (c + 1)) := fun y z h => by
    rw [← dist_eq_norm]
    exact (hηd (h.trans hδη)).le
  have hpt0 : ∀ z : E, ‖mollConv (mollifier (E := E) δ hδ) g z - g z‖ ≤ ε / (3 * (c + 1)) :=
    fun z => norm_mollConv_sub_self_le δ hδ hgc hgs hgε z
  have hB : ∫ z, ‖mollConv (mollifier (E := E) δ hδ) g z - g z‖ ≤ ε / 3 := by
    refine (integral_norm_mollConv_sub_self_le δ hδ hδ1 hgc hgs hgε).trans ?_
    rw [← hc]
    have : ε / (3 * (c + 1)) * c ≤ ε / 3 := by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    exact this
  obtain ⟨Cφ, hCφ⟩ := mollifier_abs_le (E := E) δ hδ
  have hφ0 := mollifier_nonneg (E := E) δ hδ
  have hφc : Continuous (mollifier (E := E) δ hδ) := (mollifier_contDiff (E := E) ⊤ δ hδ).continuous
  have hφi : Integrable (mollifier (E := E) δ hδ) :=
    hφc.integrable_of_hasCompactSupport (mollifier_hasCompactSupport (E := E) δ hδ)
  have hφ1 := mollifier_integral (E := E) δ hδ
  have hA : ∫ z, ‖mollConv (mollifier (E := E) δ hδ) (fun y => f y - g y) z‖ ≤ ε / 3 := by
    refine (integral_norm_mollConv_le hφ0 hφi hφ1 (fun y => f y - g y) (hf.sub hgi)).trans ?_
    exact hgf
  have hpt : ∀ z : E, ‖mollConv (mollifier (E := E) δ hδ) f z - f z‖
      ≤ ‖mollConv (mollifier (E := E) δ hδ) (fun y => f y - g y) z‖
        + ‖mollConv (mollifier (E := E) δ hδ) g z - g z‖ + ‖f z - g z‖ := by
    intro z
    have e : mollConv (mollifier (E := E) δ hδ) f z - f z
        = mollConv (mollifier (E := E) δ hδ) (fun y => f y - g y) z
          + (mollConv (mollifier (E := E) δ hδ) g z - g z) + (g z - f z) := by
      rw [mollConv_sub hCφ hφc.measurable hf hgi z]
      abel
    rw [e]
    refine norm_add₃_le.trans (le_of_eq ?_)
    rw [norm_sub_rev (g z) (f z)]
  have hIA : Integrable (fun z => ‖mollConv (mollifier (E := E) δ hδ) (fun y => f y - g y) z‖) :=
    integrable_norm_mollConv hφ0 hφi hφc (hf.sub hgi)
  have hIB : Integrable (fun z => ‖mollConv (mollifier (E := E) δ hδ) g z - g z‖) := by
    refine Integrable.mono' (integrable_indicator_const_of_isCompact (hgs.isCompact.cthickening (r := 1))
      (ε / (3 * (c + 1)))) ?_ ?_
    · exact ((aestronglyMeasurable_mollConv _ hφc hgi.aestronglyMeasurable).sub
        hgc.aestronglyMeasurable).norm
    · refine Eventually.of_forall fun z => ?_
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      by_cases hz : z ∈ Metric.cthickening 1 (tsupport g)
      · rw [Set.indicator_of_mem hz]
        exact hpt0 z
      · rw [Set.indicator_of_notMem hz, mollConv_sub_self_eq_zero δ hδ hδ1 hz, norm_zero]
  have hIC : Integrable (fun z => ‖f z - g z‖) := (hf.sub hgi).norm
  have hIAB : Integrable (fun z => ‖mollConv (mollifier (E := E) δ hδ) (fun y => f y - g y) z‖
      + ‖mollConv (mollifier (E := E) δ hδ) g z - g z‖) := hIA.add hIB
  have I1 : ∫ z, (‖mollConv (mollifier (E := E) δ hδ) (fun y => f y - g y) z‖
      + ‖mollConv (mollifier (E := E) δ hδ) g z - g z‖ + ‖f z - g z‖)
      = ((∫ z, ‖mollConv (mollifier (E := E) δ hδ) (fun y => f y - g y) z‖)
        + (∫ z, ‖mollConv (mollifier (E := E) δ hδ) g z - g z‖)) + (∫ z, ‖f z - g z‖) := by
    rw [integral_add hIAB hIC, integral_add hIA hIB]
  calc ∫ z, ‖mollConv (mollifier (E := E) δ hδ) f z - f z‖
      ≤ ∫ z, (‖mollConv (mollifier (E := E) δ hδ) (fun y => f y - g y) z‖
        + ‖mollConv (mollifier (E := E) δ hδ) g z - g z‖ + ‖f z - g z‖) :=
        integral_mono_of_nonneg (Eventually.of_forall fun z => norm_nonneg _)
          (hIAB.add hIC) (Eventually.of_forall hpt)
    _ = _ := I1
    _ ≤ ε / 3 + ε / 3 + ε / 3 := by linarith [hA, hB, hgf]
    _ = ε := by ring

/-- Integrability of the norm of the commutator of an integrable function. -/
theorem integrable_norm_commK {T : E → E} (hTc : Continuous T) {L : ℝ} (hL : 0 ≤ L)
    (hT : ∀ y z : E, ‖T y - T z‖ ≤ L * ‖y - z‖) (δ : ℝ) (hδ : 0 < δ) {g : E → ℝ}
    (hgm : Measurable g) (hg : Integrable g) :
    Integrable (fun z => ‖commK δ hδ T g z‖) := by
  set M : E → ℝ := fun w => ‖w‖ * ‖fderiv ℝ (mollifier (E := E) δ hδ) w‖ with hMdef
  have hMi : Integrable M := integrable_weight_fderiv_mollifier δ hδ
  have hD : Continuous (fderiv ℝ (mollifier (E := E) δ hδ)) :=
    (mollifier_contDiff (E := E) 1 δ hδ).continuous_fderiv (by norm_num)
  have hMc : Continuous M := continuous_norm.mul hD.norm
  set F : E × E → ℝ := fun p => ‖g p.2‖ * (L * M (p.1 - p.2)) with hFdef
  have hFm : Measurable F :=
    (hgm.norm.comp measurable_snd).mul
      (measurable_const.mul (hMc.measurable.comp (measurable_fst.sub measurable_snd)))
  have hFi : Integrable F (volume.prod volume) := by
    rw [integrable_prod_iff' hFm.aestronglyMeasurable]
    constructor
    · refine Eventually.of_forall fun y => ?_
      have hfun : (fun z => F (z, y)) = fun z => (‖g y‖ * L) * M (z - y) := by
        funext z
        simp only [hFdef]
        ring
      rw [hfun]
      exact (hMi.comp_sub_right y).const_mul _
    · have hval : ∀ y, ∫ z, ‖F (z, y)‖ = (L * ∫ w, M w) * ‖g y‖ := by
        intro y
        have hnorm : ∀ z, ‖F (z, y)‖ = ‖g y‖ * L * M (z - y) := fun z => by
          simp only [hFdef]
          rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (mul_nonneg hL (by
            simp only [hMdef]; exact mul_nonneg (norm_nonneg _) (norm_nonneg _))))]
          ring
        simp_rw [hnorm]
        rw [integral_const_mul, integral_sub_right_eq_self M y]
        ring
      simp_rw [hval]
      exact hg.norm.const_mul _
  have hFz : Integrable (fun z => ∫ y, F (z, y)) := hFi.integral_prod_left
  have hGm : AEStronglyMeasurable
      (fun p : E × E => g p.2 * fderiv ℝ (mollifier (E := E) δ hδ) (p.1 - p.2) (T p.2 - T p.1))
      (volume.prod volume) := by
    have hc : Continuous (fun p : E × E =>
        fderiv ℝ (mollifier (E := E) δ hδ) (p.1 - p.2) (T p.2 - T p.1)) :=
      (hD.comp (continuous_fst.sub continuous_snd)).clm_apply
        ((hTc.comp continuous_snd).sub (hTc.comp continuous_fst))
    exact ((hgm.comp measurable_snd).mul hc.measurable).aestronglyMeasurable
  have hcomm : AEStronglyMeasurable (fun z => commK δ hδ T g z) volume :=
    hGm.integral_prod_right'
  refine Integrable.mono' hFz hcomm.norm ?_
  have hz := (integrable_prod_iff hFm.aestronglyMeasurable).1 hFi
  filter_upwards [hz.1] with z hzi
  rw [Real.norm_of_nonneg (norm_nonneg _)]
  unfold commK
  refine (norm_integral_le_integral_norm (fun y => g y * fderiv ℝ
      (mollifier (E := E) δ hδ) (z - y) (T y - T z))).trans (integral_mono_of_nonneg
    (Eventually.of_forall fun y => by show (0 : ℝ) ≤ _; exact norm_nonneg _) hzi
    (Eventually.of_forall fun y => ?_))
  simp only [hFdef, hMdef]
  have hsub : ‖y - z‖ = ‖z - y‖ := norm_sub_rev y z
  calc ‖g y * fderiv ℝ (mollifier (E := E) δ hδ) (z - y) (T y - T z)‖
      = ‖g y‖ * ‖fderiv ℝ (mollifier (E := E) δ hδ) (z - y) (T y - T z)‖ := norm_mul _ _
    _ ≤ ‖g y‖ * (‖fderiv ℝ (mollifier (E := E) δ hδ) (z - y)‖ * ‖T y - T z‖) :=
        mul_le_mul_of_nonneg_left ((fderiv ℝ (mollifier (E := E) δ hδ) (z - y)).le_opNorm _)
          (norm_nonneg _)
    _ ≤ ‖g y‖ * (‖fderiv ℝ (mollifier (E := E) δ hδ) (z - y)‖ * (L * ‖y - z‖)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hT y z) (norm_nonneg _))
          (norm_nonneg _)
    _ = ‖g y‖ * (L * (‖z - y‖ * ‖fderiv ℝ (mollifier (E := E) δ hδ) (z - y)‖)) := by
        rw [hsub]; ring

/-- The commutator kernel at a fixed point is integrable against an integrable function. -/
theorem integrable_mul_commKernel {T : E → E} (hTc : Continuous T) (δ : ℝ) (hδ : 0 < δ) (z : E)
    {k : E → ℝ} (hk : Integrable k) :
    Integrable (fun y => k y * fderiv ℝ (mollifier (E := E) δ hδ) (z - y) (T y - T z)) := by
  have hKc := commK_kernel_continuous hTc δ hδ z
  have hKs := commK_kernel_compact (T := T) δ hδ z
  obtain ⟨C, hC⟩ := hKc.bounded_above_of_compact_support hKs
  have hb : ∀ y, ‖fderiv ℝ (mollifier (E := E) δ hδ) (z - y) (T y - T z)‖ ≤ C := fun y => by
    simpa using hC y
  exact (Integrable.bdd_mul hk hKc.aestronglyMeasurable
    (ae_of_all _ hb)).congr (ae_of_all _ fun y => mul_comm _ _)

/-- Linearity of the commutator in the function, for integrable functions. -/
theorem commK_sub {T : E → E} (hTc : Continuous T) (δ : ℝ) (hδ : 0 < δ) {g h : E → ℝ}
    (hg : Integrable g) (hh : Integrable h) (z : E) :
    commK δ hδ T (fun y => g y - h y) z = commK δ hδ T g z - commK δ hδ T h z := by
  unfold commK
  simp only [sub_mul]
  exact integral_sub (integrable_mul_commKernel hTc δ hδ z hg)
    (integrable_mul_commKernel hTc δ hδ z hh)

/-- Pointwise bound of the commutator of a continuous compactly supported function, with modulus
of continuity `ε'` at scale `δ`. -/
theorem norm_commK_le_of_cont {T : E → E} (hTc : Continuous T)
    (hdiv : ∀ χ : E → ℝ, ContDiff ℝ 1 χ → HasCompactSupport χ → ∫ y, fderiv ℝ χ y (T y) = 0)
    {L : ℝ} (hL : 0 ≤ L) (hT : ∀ y z : E, ‖T y - T z‖ ≤ L * ‖y - z‖) (δ : ℝ) (hδ : 0 < δ)
    {gc : E → ℝ} (hgc : Continuous gc) (hgs : HasCompactSupport gc) {ε' : ℝ} (hε' : 0 ≤ ε')
    (hmod : ∀ y z : E, dist y z ≤ δ → |gc y - gc z| ≤ ε') (z : E) :
    ‖commK δ hδ T gc z‖ ≤ ε' * (L * ∫ u : E, ‖u‖ * ‖fderiv ℝ (mollifier (E := E) 1 one_pos) u‖) := by
  rw [commK_eq_sub hTc hdiv δ hδ hgc hgs z]
  have hint : Integrable (fun y : E => ε' * (L * (‖z - y‖ * ‖fderiv ℝ
      (mollifier (E := E) δ hδ) (z - y)‖))) :=
    ((((integrable_weight_fderiv_mollifier δ hδ).comp_sub_left z).const_mul L)).const_mul ε'
  have hM : ∀ y : E, ‖(gc y - gc z) * fderiv ℝ (mollifier (E := E) δ hδ) (z - y)
      (T y - T z)‖ ≤ ε' * (L * (‖z - y‖ * ‖fderiv ℝ (mollifier (E := E) δ hδ) (z - y)‖)) := by
    intro y
    by_cases h : ‖z - y‖ ≤ δ
    · have hdist : dist y z ≤ δ := by
        rw [dist_eq_norm, norm_sub_rev]
        exact h
      have hg := hmod y z hdist
      rw [norm_mul, Real.norm_eq_abs]
      have h2 : ‖fderiv ℝ (mollifier (E := E) δ hδ) (z - y) (T y - T z)‖
          ≤ ‖fderiv ℝ (mollifier (E := E) δ hδ) (z - y)‖ * (L * ‖z - y‖) := by
        refine ((fderiv ℝ (mollifier (E := E) δ hδ) (z - y)).le_opNorm _).trans ?_
        apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
        exact (hT y z).trans (le_of_eq (by rw [norm_sub_rev]))
      calc |gc y - gc z| * ‖fderiv ℝ (mollifier (E := E) δ hδ) (z - y) (T y - T z)‖
          ≤ ε' * (‖fderiv ℝ (mollifier (E := E) δ hδ) (z - y)‖ * (L * ‖z - y‖)) :=
            mul_le_mul hg h2 (norm_nonneg _) hε'
        _ = ε' * (L * (‖z - y‖ * ‖fderiv ℝ (mollifier (E := E) δ hδ) (z - y)‖)) := by ring
    · push_neg at h
      rw [fderiv_mollifier_eq_zero δ hδ h]
      have h0 : ‖(gc y - gc z) * (0 : E →L[ℝ] ℝ) (T y - T z)‖ = 0 := by simp
      rw [h0]
      exact mul_nonneg hε' (mul_nonneg hL (mul_nonneg (norm_nonneg _) (norm_nonneg _)))
  calc ‖∫ y, (gc y - gc z) * fderiv ℝ (mollifier (E := E) δ hδ) (z - y) (T y - T z)‖
      ≤ ∫ y, ‖(gc y - gc z) * fderiv ℝ (mollifier (E := E) δ hδ) (z - y) (T y - T z)‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ y : E, ε' * (L * (‖z - y‖ * ‖fderiv ℝ (mollifier (E := E) δ hδ) (z - y)‖)) :=
        integral_mono_of_nonneg (Eventually.of_forall fun y => norm_nonneg _) hint
          (Eventually.of_forall hM)
    _ = ε' * (L * ∫ w : E, ‖w‖ * ‖fderiv ℝ (mollifier (E := E) δ hδ) w‖) := by
        rw [integral_const_mul, integral_const_mul]
        congr 2
        exact integral_sub_left_eq_self (fun w : E => ‖w‖ * ‖fderiv ℝ
          (mollifier (E := E) δ hδ) w‖) volume z
    _ ≤ ε' * (L * ∫ u : E, ‖u‖ * ‖fderiv ℝ (mollifier (E := E) 1 one_pos) u‖) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (integral_weight_fderiv_mollifier_le δ hδ) hL) hε'

/-- **DiPerna–Lions commutator tends to zero in `L¹`.** For a Lipschitz field `T` with weakly
divergence-free property and an integrable `g`, `‖commK δ T g‖_{L¹} → 0` as `δ → 0`
(quantified form). -/
theorem exists_integral_norm_commK_le {T : E → E} (hTc : Continuous T)
    (hdiv : ∀ χ : E → ℝ, ContDiff ℝ 1 χ → HasCompactSupport χ → ∫ y, fderiv ℝ χ y (T y) = 0)
    {L : ℝ} (hL : 0 ≤ L) (hT : ∀ y z : E, ‖T y - T z‖ ≤ L * ‖y - z‖) {g : E → ℝ}
    (hgm : Measurable g) (hg : Integrable g) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ0 : ℝ, 0 < δ0 ∧ ∀ (δ : ℝ) (hδ : 0 < δ), δ ≤ δ0 →
      ∫ z, ‖commK δ hδ T g z‖ ≤ ε := by
  obtain ⟨M, hMdef⟩ : ∃ M : ℝ, M = L * ∫ u : E, ‖u‖ * ‖fderiv ℝ (mollifier (E := E) 1 one_pos) u‖ :=
    ⟨_, rfl⟩
  have hC₁0 : 0 ≤ ∫ u : E, ‖u‖ * ‖fderiv ℝ (mollifier (E := E) 1 one_pos) u‖ :=
    integral_nonneg fun u => mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have hM0 : 0 ≤ M := by rw [hMdef]; exact mul_nonneg hL hC₁0
  obtain ⟨gc, hgcs, hgcd, hgcc, hgci⟩ := hg.exists_hasCompactSupport_integral_sub_le
    (ε := ε / (2 * (M + 1))) (by positivity)
  have hgcm : Measurable gc := hgcc.measurable
  obtain ⟨c, hcdef⟩ : ∃ c : ℝ, c = (volume (Metric.cthickening 1 (tsupport gc))).toReal :=
    ⟨_, rfl⟩
  have hc0 : 0 ≤ c := by rw [hcdef]; exact ENNReal.toReal_nonneg
  obtain ⟨ε', hε'def⟩ : ∃ ε' : ℝ, ε' = ε / (2 * (M * (c + 1) + 1)) := ⟨_, rfl⟩
  have hε'0 : 0 < ε' := by rw [hε'def]; positivity
  have key : ε' * M * c ≤ ε / 2 := by
    rw [hε'def, div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) two_pos]
    nlinarith
  obtain ⟨η, hη, hηd⟩ := Metric.uniformContinuous_iff.mp
    (hgcs.uniformContinuous_of_continuous hgcc) ε' hε'0
  refine ⟨min 1 (η / 2), lt_min one_pos (by positivity), fun δ hδ hle => ?_⟩
  have hδ1 : δ ≤ 1 := hle.trans (min_le_left _ _)
  have hδη : δ < η := by
    have := hle.trans (min_le_right _ _)
    linarith
  have hmod : ∀ y z : E, dist y z ≤ δ → |gc y - gc z| ≤ ε' := fun y z h => by
    have := hηd (lt_of_le_of_lt h hδη)
    rw [Real.dist_eq] at this
    exact this.le
  -- the commutator of the continuous part
  have hpart2 : ∫ z, ‖commK δ hδ T gc z‖ ≤ ε / 2 := by
    have hb := integral_le_of_support_le (hgcs.isCompact.cthickening (r := 1))
      (fun z => norm_nonneg _)
      (fun z _ => norm_commK_le_of_cont hTc hdiv hL hT δ hδ hgcc hgcs (le_of_lt hε'0) hmod z)
      (fun z hz => by
        have hzero : ∀ y : E, (gc y - gc z) * fderiv ℝ (mollifier (E := E) δ hδ) (z - y)
            (T y - T z) = 0 := by
          intro y
          by_cases hy : ‖z - y‖ ≤ δ
          · have hgz : gc z = 0 := by
              by_contra hne
              exact hz (Metric.self_subset_cthickening _ (subset_tsupport gc
                (Function.mem_support.mpr hne)))
            have hgy : gc y = 0 := by
              by_contra hne
              apply hz
              exact Metric.mem_cthickening_of_dist_le z y 1 _
                (subset_tsupport gc (Function.mem_support.mpr hne))
                (by rw [dist_eq_norm]; linarith)
            rw [hgz, hgy]
            simp
          · push_neg at hy
            rw [fderiv_mollifier_eq_zero δ hδ hy]
            simp
        have hcz : commK δ hδ T gc z = 0 := by
          rw [commK_eq_sub hTc hdiv δ hδ hgcc hgcs z]
          simp only [hzero, integral_zero]
        rw [hcz, norm_zero])
    refine hb.trans (le_trans (le_of_eq ?_) key)
    rw [hMdef, hcdef]
  -- the difference part
  have hdiff : ∫ z, ‖commK δ hδ T (fun y => g y - gc y) z‖ ≤ ε / 2 := by
    have h1 := integral_norm_commK_le δ hδ T hL hT (hgm.sub hgcm) (hg.sub hgci)
    refine h1.trans ?_
    have hI : ∫ y, ‖(fun y => g y - gc y) y‖ ≤ ε / (2 * (M + 1)) := hgcd
    have hprod : (L * ∫ u : E, ‖u‖ * ‖fderiv ℝ (mollifier (E := E) 1 one_pos) u‖)
        * ∫ y, ‖(fun y => g y - gc y) y‖ ≤ M * (ε / (2 * (M + 1))) := by
      calc _ ≤ (L * ∫ u : E, ‖u‖ * ‖fderiv ℝ (mollifier (E := E) 1 one_pos) u‖)
            * (ε / (2 * (M + 1))) :=
            mul_le_mul_of_nonneg_left hI (mul_nonneg hL hC₁0)
        _ = M * (ε / (2 * (M + 1))) := by rw [hMdef]
    refine hprod.trans ?_
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) two_pos]
    nlinarith
  -- splitting `g = (g - gc) + gc`
  have hsplit : ∀ z, commK δ hδ T g z
      = commK δ hδ T (fun y => g y - gc y) z + commK δ hδ T gc z := by
    intro z
    rw [commK_sub hTc δ hδ hg hgci z]
    ring
  have IA := integrable_norm_commK hTc hL hT δ hδ (hgm.sub hgcm) (hg.sub hgci)
  have IB := integrable_norm_commK hTc hL hT δ hδ hgcm hgci
  calc ∫ z, ‖commK δ hδ T g z‖
      ≤ ∫ z, (‖commK δ hδ T (fun y => g y - gc y) z‖ + ‖commK δ hδ T gc z‖) :=
        integral_mono_of_nonneg (Eventually.of_forall fun z => norm_nonneg _) (IA.add IB)
          (Eventually.of_forall fun z => by
            dsimp only
            rw [hsplit z]
            exact norm_add_le _ _)
    _ = (∫ z, ‖commK δ hδ T (fun y => g y - gc y) z‖) + ∫ z, ‖commK δ hδ T gc z‖ :=
        integral_add IA IB
    _ ≤ ε / 2 + ε / 2 := add_le_add hdiff hpart2
    _ = ε := by ring

/-- AM–GM for the flux: if `∫ u_n² → 0` and `H² ∈ L¹` then `∫ u_n H → 0` (`u_n, H ≥ 0`). -/
theorem tendsto_integral_mul_of_sq {u : ℕ → E → ℝ} {H : E → ℝ}
    (hu0 : ∀ n z, 0 ≤ u n z) (hH0 : ∀ z, 0 ≤ H z)
    (hu2 : ∀ n, Integrable (fun z => u n z ^ 2)) (hH2 : Integrable (fun z => H z ^ 2))
    (hA : Tendsto (fun n => ∫ z, u n z ^ 2) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ z, u n z * H z) atTop (𝓝 0) := by
  obtain ⟨B, hBdef⟩ : ∃ B : ℝ, B = ∫ z, H z ^ 2 := ⟨_, rfl⟩
  have hB0 : 0 ≤ B := by rw [hBdef]; exact integral_nonneg fun z => sq_nonneg _
  -- for `t > 0`, `u H ≤ (t/2) u² + H²/(2t)`
  have hbound : ∀ t : ℝ, 0 < t → ∀ n,
      ∫ z, u n z * H z ≤ (t / 2) * (∫ z, u n z ^ 2) + B / (2 * t) := by
    intro t ht n
    have hpt : ∀ z, u n z * H z ≤ t / 2 * u n z ^ 2 + H z ^ 2 / (2 * t) := by
      intro z
      have hpos : 0 < 2 * t := by positivity
      have e : t / 2 * u n z ^ 2 + H z ^ 2 / (2 * t) - u n z * H z
          = (t * u n z - H z) ^ 2 / (2 * t) := by
        field_simp
        ring
      have : 0 ≤ (t * u n z - H z) ^ 2 / (2 * t) := by positivity
      linarith
    have hint : Integrable (fun z => t / 2 * u n z ^ 2 + H z ^ 2 / (2 * t)) :=
      ((hu2 n).const_mul _).add (hH2.div_const _)
    calc ∫ z, u n z * H z
        ≤ ∫ z, (t / 2 * u n z ^ 2 + H z ^ 2 / (2 * t)) :=
          integral_mono_of_nonneg (Eventually.of_forall fun z => mul_nonneg (hu0 n z) (hH0 z))
            hint (Eventually.of_forall hpt)
      _ = (t / 2) * (∫ z, u n z ^ 2) + B / (2 * t) := by
          rw [integral_add ((hu2 n).const_mul _) (hH2.div_const _), integral_const_mul,
            integral_div, hBdef]
  rw [tendsto_order]
  refine ⟨fun a ha => Eventually.of_forall fun n => lt_of_lt_of_le ha
    (integral_nonneg fun z => mul_nonneg (hu0 n z) (hH0 z)), fun b hb => ?_⟩
  obtain ⟨t, htdef⟩ : ∃ t : ℝ, t = B / b + 1 := ⟨_, rfl⟩
  have ht : 0 < t := by rw [htdef]; positivity
  have hBt : B / (2 * t) < b / 2 := by
    rw [div_lt_iff₀ (by positivity)]
    have hBbt : B < b * t := by
      rw [htdef, mul_add, mul_div_cancel₀ _ hb.ne']
      linarith
    nlinarith
  have hlim : Tendsto (fun n => (t / 2) * (∫ z, u n z ^ 2)) atTop (𝓝 0) := by
    simpa using hA.const_mul (t / 2)
  filter_upwards [hlim.eventually (gt_mem_nhds (show (0 : ℝ) < b / 2 by linarith))] with n hn
  calc ∫ z, u n z * H z ≤ (t / 2) * (∫ z, u n z ^ 2) + B / (2 * t) := hbound t ht n
    _ < b / 2 + b / 2 := add_lt_add hn hBt
    _ = b := by ring

/-- Truncation: if `0 ≤ u_n ≤ M`, `∫ u_n → 0`, and `G ≥ 0` is integrable and measurable, then
`∫ u_n G → 0`. -/
theorem tendsto_integral_mul_of_L1 {u : ℕ → E → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hu0 : ∀ n z, 0 ≤ u n z) (hu : ∀ n z, u n z ≤ M)
    (hui : ∀ n, Integrable (u n)) (hA : Tendsto (fun n => ∫ z, u n z) atTop (𝓝 0))
    {G : E → ℝ} (hGm : Measurable G) (hG0 : ∀ z, 0 ≤ G z) (hG : Integrable G) :
    Tendsto (fun n => ∫ z, u n z * G z) atTop (𝓝 0) := by
  have hmeas : ∀ k : ℕ, MeasurableSet {z : E | (k : ℝ) < G z} := fun k =>
    measurableSet_lt measurable_const hGm
  have hFi : ∀ k : ℕ, Integrable (fun z => Set.indicator {z : E | (k : ℝ) < G z} G z) :=
    fun k => hG.indicator (hmeas k)
  obtain ⟨T, hTdef⟩ : ∃ T : ℕ → ℝ, T = fun k : ℕ =>
      ∫ z, Set.indicator {z : E | (k : ℝ) < G z} G z := ⟨_, rfl⟩
  have hTlim : Tendsto T atTop (𝓝 0) := by
    have hdom := tendsto_integral_of_dominated_convergence (μ := (volume : Measure E)) G
      (F := fun k z => Set.indicator {z : E | (k : ℝ) < G z} G z) (f := fun _ => (0 : ℝ))
      (fun k => (hFi k).aestronglyMeasurable) hG
      (fun k => Eventually.of_forall fun z => by
        by_cases hz : (k : ℝ) < G z
        · rw [Set.indicator_of_mem hz, Real.norm_of_nonneg (hG0 z)]
        · rw [Set.indicator_of_notMem hz, norm_zero]
          exact hG0 z)
      (Eventually.of_forall fun z => by
        obtain ⟨N, hN⟩ := exists_nat_gt (G z)
        refine Tendsto.congr' ?_ tendsto_const_nhds
        filter_upwards [eventually_ge_atTop N] with k hk
        have hk' : ¬ ((k : ℝ) < G z) := by
          have : (N : ℝ) ≤ k := by exact_mod_cast hk
          linarith
        rw [Set.indicator_of_notMem hk']
        )
    simpa [hTdef] using hdom
  rw [tendsto_order]
  refine ⟨fun a ha => Eventually.of_forall fun n => lt_of_lt_of_le ha
    (integral_nonneg fun z => mul_nonneg (hu0 n z) (hG0 z)), fun b hb => ?_⟩
  obtain ⟨k, hk⟩ := (hTlim.eventually (gt_mem_nhds
    (show (0 : ℝ) < b / (2 * (M + 1)) by positivity))).exists
  have hlimk : Tendsto (fun n => (k : ℝ) * (∫ z, u n z)) atTop (𝓝 0) := by
    have := hA.const_mul (k : ℝ)
    rw [mul_zero] at this
    exact this
  filter_upwards [hlimk.eventually (gt_mem_nhds (show (0 : ℝ) < b / 2 by linarith))] with n hn
  have hpt : ∀ z, u n z * G z ≤ (k : ℝ) * u n z + M * Set.indicator {z : E | (k : ℝ) < G z} G z := by
    intro z
    by_cases hz : (k : ℝ) < G z
    · rw [Set.indicator_of_mem hz]
      have := hu n z
      have h0 := hu0 n z
      nlinarith [hG0 z]
    · rw [Set.indicator_of_notMem hz]
      have h0 := hu0 n z
      have : G z ≤ k := le_of_not_gt hz
      nlinarith
  have hint : Integrable (fun z => (k : ℝ) * u n z + M * Set.indicator {z : E | (k : ℝ) < G z} G z) :=
    ((hui n).const_mul _).add ((hFi k).const_mul _)
  have hmain : (∫ z, u n z * G z) ≤ (k : ℝ) * (∫ z, u n z) + M * T k := by
    calc ∫ z, u n z * G z
        ≤ ∫ z, ((k : ℝ) * u n z + M * Set.indicator {z : E | (k : ℝ) < G z} G z) :=
          integral_mono_of_nonneg (Eventually.of_forall fun z => mul_nonneg (hu0 n z) (hG0 z))
            hint (Eventually.of_forall hpt)
      _ = (k : ℝ) * (∫ z, u n z) + M * T k := by
          rw [integral_add ((hui n).const_mul _) ((hFi k).const_mul _), integral_const_mul,
            integral_const_mul, hTdef]
  have hMT : M * T k ≤ b / 2 := by
    have h1 : M * T k ≤ M * (b / (2 * (M + 1))) := mul_le_mul_of_nonneg_left hk.le hM
    have h2 : M * (b / (2 * (M + 1))) ≤ b / 2 := by
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) two_pos]
      nlinarith
    linarith
  linarith [hmain, hn, hMT]

/-- Integrability of a bounded function vanishing off a compact set. -/
theorem integrable_of_bdd_support {F : E → ℝ} {K : Set E} (hK : IsCompact K)
    (hFm : AEStronglyMeasurable F volume) {c : ℝ} (hF : ∀ z, ‖F z‖ ≤ c)
    (hFout : ∀ z, z ∉ K → F z = 0) : Integrable F := by
  refine Integrable.mono' (integrable_indicator_const_of_isCompact hK c) hFm
    (Eventually.of_forall fun z => ?_)
  by_cases hz : z ∈ K
  · rw [Set.indicator_of_mem hz]
    exact hF z
  · rw [Set.indicator_of_notMem hz, hFout z hz, norm_zero]

/-- Integrability of the squared norm of the mollification of an `L¹ ∩ L²` function. -/
theorem integrable_norm_sq_mollConv {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {φ : E → ℝ} {Cφ : ℝ} (hφ0 : ∀ x, 0 ≤ φ x) (hφb : ∀ x, |φ x| ≤ Cφ) (hφi : Integrable φ)
    (hφ1 : ∫ x, φ x = 1) (hφc : Continuous φ) {f : E → V} (hf : Integrable f)
    (hf1 : Integrable (fun y => ‖f y‖)) (hf2 : Integrable (fun y => ‖f y‖ ^ 2)) :
    Integrable (fun z => ‖mollConv φ f z‖ ^ 2) := by
  have hconv : Integrable (fun z => mollConv φ (fun y => ‖f y‖ ^ 2) z) := by
    simp_rw [mollConv_eq_convolution]
    exact hf2.integrable_convolution (ContinuousLinearMap.mul ℝ ℝ) hφi
  refine Integrable.mono' hconv
    (((aestronglyMeasurable_mollConv φ hφc hf.aestronglyMeasurable).norm).pow 2)
    (Eventually.of_forall fun z => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  refine (norm_sq_mollConv_le hφ0 hφb hφi hφ1 hφc.measurable f hf1 hf2 z).trans (le_of_eq ?_)
  unfold mollConv
  simp only [smul_eq_mul]

/-- **Mollifier convergence in `L²`.** For an `L¹ ∩ L²` function, `‖φ_δ ⋆ f - f‖²_{L¹}` tends to
zero as `δ → 0` (quantified form). -/
theorem exists_integral_norm_sq_mollConv_sub_le {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [CompleteSpace V] {f : E → V} (hf : Integrable f)
    (hf2 : Integrable (fun y => ‖f y‖ ^ 2)) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ0 : ℝ, 0 < δ0 ∧ ∀ (δ : ℝ) (hδ : 0 < δ), δ ≤ δ0 →
      ∫ z, ‖mollConv (mollifier (E := E) δ hδ) f z - f z‖ ^ 2 ≤ ε := by
  have hmemf : MemLp f (ENNReal.ofReal 2) volume := by
    rw [ENNReal.ofReal_ofNat]
    exact (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).2 hf2
  obtain ⟨g, hgs, hgL, hgc, _⟩ := hmemf.exists_hasCompactSupport_integral_rpow_sub_le
    (p := 2) two_pos (ε := ε / 9) (by positivity)
  simp only [Real.rpow_two] at hgL
  have hgi : Integrable g := hgc.integrable_of_hasCompactSupport hgs
  have hgs2 : HasCompactSupport (fun y => ‖g y‖ ^ 2) :=
    HasCompactSupport.comp_left (g := fun t : ℝ => t ^ 2) hgs.norm (by norm_num)
  have hg2i : Integrable (fun y => ‖g y‖ ^ 2) :=
    (hgc.norm.pow 2).integrable_of_hasCompactSupport hgs2
  have hfg1 : Integrable (fun y => f y - g y) := hf.sub hgi
  have hfgn : Integrable (fun y => ‖f y - g y‖) := hfg1.norm
  have hfg2 : Integrable (fun y => ‖f y - g y‖ ^ 2) := by
    refine Integrable.mono' ((hf2.const_mul 2).add (hg2i.const_mul 2))
      ((hfg1.aestronglyMeasurable.norm).pow 2) (Eventually.of_forall fun y => ?_)
    show ‖‖f y - g y‖ ^ 2‖ ≤ 2 * ‖f y‖ ^ 2 + 2 * ‖g y‖ ^ 2
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have h1 : ‖f y - g y‖ ≤ ‖f y‖ + ‖g y‖ := norm_sub_le _ _
    have h2 : ‖f y - g y‖ ^ 2 ≤ (‖f y‖ + ‖g y‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    nlinarith [sq_nonneg (‖f y‖ - ‖g y‖)]
  obtain ⟨c, hcdef⟩ : ∃ c : ℝ, c = (volume (Metric.cthickening 1 (tsupport g))).toReal :=
    ⟨_, rfl⟩
  have hc0 : 0 ≤ c := by rw [hcdef]; exact ENNReal.toReal_nonneg
  obtain ⟨εB, hεBdef⟩ : ∃ εB : ℝ, εB = min 1 (ε / (9 * (c + 1))) := ⟨_, rfl⟩
  have hεB0 : 0 < εB := by rw [hεBdef]; exact lt_min one_pos (by positivity)
  have hεB1 : εB ≤ 1 := by rw [hεBdef]; exact min_le_left _ _
  have hεB2 : εB ≤ ε / (9 * (c + 1)) := by rw [hεBdef]; exact min_le_right _ _
  have hεBc : εB ^ 2 * c ≤ ε / 9 := by
    have h1 : εB ^ 2 ≤ εB := by nlinarith
    have h2 : εB * c ≤ ε / (9 * (c + 1)) * c := mul_le_mul_of_nonneg_right hεB2 hc0
    have h3 : ε / (9 * (c + 1)) * c ≤ ε / 9 := by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    nlinarith [mul_le_mul_of_nonneg_right h1 hc0]
  obtain ⟨η, hη, hηd⟩ := Metric.uniformContinuous_iff.mp
    (hgs.uniformContinuous_of_continuous hgc) εB hεB0
  refine ⟨min 1 (η / 2), lt_min one_pos (by positivity), fun δ hδ hle => ?_⟩
  have hδ1 : δ ≤ 1 := hle.trans (min_le_left _ _)
  have hδη : δ < η := by
    have := hle.trans (min_le_right _ _)
    linarith
  have hmod : ∀ y z : E, dist y z < δ → ‖g y - g z‖ ≤ εB := fun y z h => by
    rw [← dist_eq_norm]
    exact (hηd (h.trans hδη)).le
  obtain ⟨Cφ, hCφ⟩ := mollifier_abs_le (E := E) δ hδ
  have hφ0 := mollifier_nonneg (E := E) δ hδ
  have hφc : Continuous (mollifier (E := E) δ hδ) :=
    (mollifier_contDiff (E := E) ⊤ δ hδ).continuous
  have hφi : Integrable (mollifier (E := E) δ hδ) :=
    hφc.integrable_of_hasCompactSupport (mollifier_hasCompactSupport (E := E) δ hδ)
  have hφ1 := mollifier_integral (E := E) δ hδ
  -- the `B`-part: the mollified difference of the continuous approximant
  have hB2 : ∫ z, ‖mollConv (mollifier (E := E) δ hδ) g z - g z‖ ^ 2 ≤ ε / 9 := by
    refine (integral_norm_sq_mollConv_sub_self_le δ hδ hδ1 hgc hgs hmod).trans ?_
    rw [← hcdef]
    exact hεBc
  -- the `A`-part: the mollification of `f - g`
  have hA2 : ∫ z, ‖mollConv (mollifier (E := E) δ hδ) (fun y => f y - g y) z‖ ^ 2 ≤ ε / 9 :=
    (integral_norm_sq_mollConv_le hφ0 hCφ hφi hφ1 hφc.measurable (fun y => f y - g y)
      hfgn hfg2).trans hgL
  have hpt : ∀ z : E, ‖mollConv (mollifier (E := E) δ hδ) f z - f z‖ ^ 2
      ≤ 3 * (‖mollConv (mollifier (E := E) δ hδ) (fun y => f y - g y) z‖ ^ 2
        + ‖mollConv (mollifier (E := E) δ hδ) g z - g z‖ ^ 2 + ‖f z - g z‖ ^ 2) := by
    intro z
    have e : mollConv (mollifier (E := E) δ hδ) f z - f z
        = mollConv (mollifier (E := E) δ hδ) (fun y => f y - g y) z
          + (mollConv (mollifier (E := E) δ hδ) g z - g z) - (f z - g z) := by
      rw [mollConv_sub hCφ hφc.measurable hf hgi z]
      abel
    rw [e]
    have h1 := norm_sub_le (mollConv (mollifier (E := E) δ hδ) (fun y => f y - g y) z
        + (mollConv (mollifier (E := E) δ hδ) g z - g z)) (f z - g z)
    have h2 := norm_add_le (mollConv (mollifier (E := E) δ hδ) (fun y => f y - g y) z)
        (mollConv (mollifier (E := E) δ hδ) g z - g z)
    have h3 : ‖mollConv (mollifier (E := E) δ hδ) (fun y => f y - g y) z
        + (mollConv (mollifier (E := E) δ hδ) g z - g z) - (f z - g z)‖
        ≤ ‖mollConv (mollifier (E := E) δ hδ) (fun y => f y - g y) z‖
          + ‖mollConv (mollifier (E := E) δ hδ) g z - g z‖ + ‖f z - g z‖ := by linarith
    have h4 := pow_le_pow_left₀ (norm_nonneg _) h3 2
    have hn1 := norm_nonneg (mollConv (mollifier (E := E) δ hδ) (fun y => f y - g y) z)
    have hn2 := norm_nonneg (mollConv (mollifier (E := E) δ hδ) g z - g z)
    have hn3 := norm_nonneg (f z - g z)
    nlinarith [sq_nonneg (‖mollConv (mollifier (E := E) δ hδ) (fun y => f y - g y) z‖
        - ‖mollConv (mollifier (E := E) δ hδ) g z - g z‖),
      sq_nonneg (‖mollConv (mollifier (E := E) δ hδ) g z - g z‖ - ‖f z - g z‖),
      sq_nonneg (‖mollConv (mollifier (E := E) δ hδ) (fun y => f y - g y) z‖ - ‖f z - g z‖)]
  have iA := integrable_norm_sq_mollConv hφ0 hCφ hφi hφ1 hφc hfg1 hfgn hfg2
  have iB : Integrable (fun z => ‖mollConv (mollifier (E := E) δ hδ) g z - g z‖ ^ 2) := by
    refine integrable_of_bdd_support (F := fun z => ‖mollConv (mollifier (E := E) δ hδ) g z - g z‖ ^ 2)
      (hgs.isCompact.cthickening (r := 1)) ?_ (c := εB ^ 2) ?_ ?_
    · exact ((aestronglyMeasurable_mollConv _ hφc hgc.aestronglyMeasurable).sub
        hgc.aestronglyMeasurable).norm.pow 2
    · intro z
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      have := norm_mollConv_sub_self_le δ hδ hgc hgs hmod z
      have h0 := norm_nonneg (mollConv (mollifier (E := E) δ hδ) g z - g z)
      exact pow_le_pow_left₀ h0 this 2
    · intro z hz
      simp only [mollConv_sub_self_eq_zero δ hδ hδ1 hz, norm_zero]
      ring
  have iC : Integrable (fun z => ‖f z - g z‖ ^ 2) := hfg2
  calc ∫ z, ‖mollConv (mollifier (E := E) δ hδ) f z - f z‖ ^ 2
      ≤ ∫ z, 3 * (‖mollConv (mollifier (E := E) δ hδ) (fun y => f y - g y) z‖ ^ 2
        + ‖mollConv (mollifier (E := E) δ hδ) g z - g z‖ ^ 2 + ‖f z - g z‖ ^ 2) :=
        integral_mono_of_nonneg (Eventually.of_forall fun z => sq_nonneg _)
          (((iA.add iB).add iC).const_mul 3) (Eventually.of_forall hpt)
    _ = 3 * ((∫ z, ‖mollConv (mollifier (E := E) δ hδ) (fun y => f y - g y) z‖ ^ 2)
        + (∫ z, ‖mollConv (mollifier (E := E) δ hδ) g z - g z‖ ^ 2)
        + (∫ z, ‖f z - g z‖ ^ 2)) := by
        have iAB : Integrable (fun z => ‖mollConv (mollifier (E := E) δ hδ) (fun y => f y - g y) z‖ ^ 2
            + ‖mollConv (mollifier (E := E) δ hδ) g z - g z‖ ^ 2) := iA.add iB
        rw [integral_const_mul, integral_add iAB iC, integral_add iA iB]
    _ ≤ 3 * (ε / 9 + ε / 9 + ε / 9) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        linarith [hA2, hB2, hgL]
    _ = ε := by ring

end mollLim

end VPFPChaos.Hierarchy
