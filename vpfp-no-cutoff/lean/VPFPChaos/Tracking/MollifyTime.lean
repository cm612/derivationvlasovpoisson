module

public import VPFPChaos.Tracking.Statements
public import VPFPChaos.Tracking.Interface.S2
public import VPFPChaos.Tracking.Interface.S3
public import VPFPChaos.Tracking.S3.FieldMeas
public import VPFPChaos.Tracking.S2.RefFlow
public import VPFPChaos.Tracking.S3.Holder
public import VPFPChaos.Tracking.S2.LocalFlow
public import VPFPChaos.Tracking.S1.PosExistence
public import VPFPChaos.Tracking.A3.KernelBasic
public import VPFPChaos.Tracking.A3.Pairing
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.ContDiff.Convolution
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis

/-!
# P3 support: joint space-time mollification of the field of `IsData`

Block S3 mollifies the field of an `IsData` datum in space only.  `RefData` needs a
field which is smooth in `(t,x)`, so here the spatial mollification is combined with a
time mollification by a normalised smooth bump on `ℝ`.  The result is joint `C^∞`,
keeps the `C₀` bound and the `C₀` spatial Lipschitz constant, and approximates `E`
uniformly to `O(ε + δ^{1/4})` using the time-Hölder modulus proved in block S3.

Main declarations: `trkP3_field_clamp_joint_measurable`, `trkP3_spaceBump`,
`trkP3_timeBump`, `trkP3_bumpKernel`, and `trkP3_mollField` with its regularity,
bound, Lipschitz and approximation lemmas.
-/

@[expose] public section

namespace VPFPChaos.Tracking.P3

open CoulombCutoff MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Convolution
open VPFPChaos.Tracking.Interface
open VPFPChaos.Tracking.S3
open VPFPChaos.Tracking.S2
open VPFPChaos.Tracking.S1
open VPFPChaos.Tracking.A3

/-- The field of an `IsData` datum, clamped in time into `[0,T]`, is jointly measurable
in `(t,x)`. -/
lemma trkP3_field_clamp_joint_measurable {T C₀ m κ ν : ℝ}
    {fIn : Phase → ℝ} {W : Measure C(ℝ≥0, Pos)} {E : ℝ → Pos → Pos}
    {γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase}
    (hT : 0 < T) (hD : IsData T C₀ m κ ν fIn W E γ) :
    Measurable (fun q : ℝ × Pos => E (trkS2_clamp 0 T q.1) q.2) := by
  haveI : IsProbabilityMeasure (initialMeasure fIn) :=
    trkS1_isProbabilityMeasure_initialMeasure fIn hD.mass
  haveI : IsProbabilityMeasure W := hD.wiener.isProbabilityMeasure
  haveI : IsProbabilityMeasure (oneLaw fIn W) := by
    unfold oneLaw
    infer_instance
  obtain ⟨g, hg_meas, hInt⟩ := trkS3_IsData_field_integral_path hT hD
  let c : ℝ → Icc (0 : ℝ) T := fun t =>
    ⟨trkS2_clamp 0 T t, trkS2_clamp_mem hT.le t⟩
  have hc : Measurable c := by
    have hcont : Continuous c :=
      Continuous.subtype_mk (trkS2_clamp_continuous 0 T) (fun t => trkS2_clamp_mem hT.le t)
    exact hcont.measurable
  let F : (ℝ × Pos) × (Phase × C(ℝ≥0, Pos)) → Pos := fun q =>
    kC (q.1.2 - (g q.2 (c q.1.1)).1)
  have hF : Measurable F := by
    have h1 : Measurable (fun q : (ℝ × Pos) × (Phase × C(ℝ≥0, Pos)) =>
        (g q.2, c q.1.1)) :=
      Measurable.prodMk (hg_meas.comp measurable_snd)
        (hc.comp (measurable_fst.comp measurable_fst))
    have heval : Measurable (fun r : Path T × Icc (0 : ℝ) T => r.1 r.2) :=
      continuous_eval.measurable
    have h2 : Measurable (fun q : (ℝ × Pos) × (Phase × C(ℝ≥0, Pos)) =>
        g q.2 (c q.1.1)) := heval.comp h1
    have hsub : Measurable (fun q : (ℝ × Pos) × (Phase × C(ℝ≥0, Pos)) =>
        q.1.2 - (g q.2 (c q.1.1)).1) :=
      (measurable_snd.comp measurable_fst).sub (measurable_fst.comp h2)
    exact trkA3_pair_measurable_kC.comp hsub
  have hstrong : StronglyMeasurable (fun q : ℝ × Pos =>
      ∫ p : Phase × C(ℝ≥0, Pos), F (q, p) ∂(oneLaw fIn W)) :=
    StronglyMeasurable.integral_prod_right' (ν := oneLaw fIn W) hF.stronglyMeasurable
  have heq : (fun q : ℝ × Pos => E (trkS2_clamp 0 T q.1) q.2) =
      fun q : ℝ × Pos => ∫ p : Phase × C(ℝ≥0, Pos), F (q, p) ∂(oneLaw fIn W) := by
    funext q
    exact hInt q.2 (c q.1)
  rw [heq]
  exact hstrong.measurable

/-- A normalised smooth bump on `ℝ` of outer radius `1/(m+1)`. -/
noncomputable def trkP3_timeBump (m : ℕ) : ContDiffBump (0 : ℝ) where
  rIn := 1 / (2 * ((m : ℝ) + 1))
  rOut := 1 / ((m : ℝ) + 1)
  rIn_pos := by positivity
  rIn_lt_rOut := by
    have h : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    field_simp [h.ne']
    norm_num

/-- A normalised smooth bump on `Pos = ℝ³` of outer radius `1/(n+1)`. -/
noncomputable def trkP3_spaceBump (n : ℕ) : ContDiffBump (0 : Pos) where
  rIn := 1 / (2 * ((n : ℝ) + 1))
  rOut := 1 / ((n : ℝ) + 1)
  rIn_pos := by positivity
  rIn_lt_rOut := by
    have h : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    field_simp [h.ne']
    norm_num

/-- The normalised time bump at scale `1/(m+1)`. -/
noncomputable def trkP3_timeKernel (m : ℕ) : ℝ → ℝ :=
  (trkP3_timeBump m).normed volume

/-- The normalised space bump at scale `1/(n+1)`. -/
noncomputable def trkP3_spaceKernel (n : ℕ) : Pos → ℝ :=
  (trkP3_spaceBump n).normed volume

/-- The product bump kernel on `ℝ × Pos`. -/
noncomputable def trkP3_bumpKernel (n m : ℕ) : ℝ × Pos → ℝ :=
  fun p => trkP3_timeKernel m p.1 * trkP3_spaceKernel n p.2

lemma trkP3_timeKernel_contDiff (m : ℕ) {k : ℕ∞} :
    ContDiff ℝ k (trkP3_timeKernel m) :=
  (trkP3_timeBump m).contDiff_normed (μ := volume) (n := k)

lemma trkP3_spaceKernel_contDiff (n : ℕ) {k : ℕ∞} :
    ContDiff ℝ k (trkP3_spaceKernel n) :=
  (trkP3_spaceBump n).contDiff_normed (μ := volume) (n := k)

lemma trkP3_bumpKernel_contDiff (n m : ℕ) {k : ℕ∞} :
    ContDiff ℝ k (trkP3_bumpKernel n m) :=
  (trkP3_timeKernel_contDiff m).comp contDiff_fst |>.mul
    ((trkP3_spaceKernel_contDiff n).comp contDiff_snd)

lemma trkP3_timeKernel_nonneg (m : ℕ) (t : ℝ) : 0 ≤ trkP3_timeKernel m t :=
  (trkP3_timeBump m).nonneg_normed (μ := volume) t

lemma trkP3_spaceKernel_nonneg (n : ℕ) (x : Pos) : 0 ≤ trkP3_spaceKernel n x :=
  (trkP3_spaceBump n).nonneg_normed (μ := volume) x

lemma trkP3_bumpKernel_nonneg (n m : ℕ) (p : ℝ × Pos) : 0 ≤ trkP3_bumpKernel n m p :=
  mul_nonneg (trkP3_timeKernel_nonneg m p.1) (trkP3_spaceKernel_nonneg n p.2)

lemma trkP3_timeKernel_support (m : ℕ) {t : ℝ} (ht : trkP3_timeKernel m t ≠ 0) :
    |t| ≤ 1 / ((m : ℝ) + 1) := by
  have hmem : t ∈ Function.support ((trkP3_timeBump m).normed volume) := ht
  rw [(trkP3_timeBump m).support_normed_eq] at hmem
  rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hmem
  exact le_of_lt hmem

lemma trkP3_spaceKernel_support (n : ℕ) {x : Pos} (hx : trkP3_spaceKernel n x ≠ 0) :
    ‖x‖ ≤ 1 / ((n : ℝ) + 1) := by
  have hmem : x ∈ Function.support ((trkP3_spaceBump n).normed volume) := hx
  rw [(trkP3_spaceBump n).support_normed_eq] at hmem
  rw [Metric.mem_ball, dist_zero_right] at hmem
  exact le_of_lt hmem

lemma trkP3_bumpKernel_support (n m : ℕ) {p : ℝ × Pos}
    (hp : trkP3_bumpKernel n m p ≠ 0) :
    |p.1| ≤ 1 / ((m : ℝ) + 1) ∧ ‖p.2‖ ≤ 1 / ((n : ℝ) + 1) := by
  unfold trkP3_bumpKernel at hp
  rcases mul_ne_zero_iff.mp hp with ⟨h1, h2⟩
  exact ⟨trkP3_timeKernel_support m h1, trkP3_spaceKernel_support n h2⟩

lemma trkP3_bumpKernel_hasCompactSupport (n m : ℕ) :
    HasCompactSupport (trkP3_bumpKernel n m) := by
  refine HasCompactSupport.of_support_subset_isCompact (K :=
    Metric.closedBall (0 : ℝ) (1 / ((m : ℝ) + 1)) ×ˢ
      Metric.closedBall (0 : Pos) (1 / ((n : ℝ) + 1))) ?_ ?_
  · exact (isCompact_closedBall (0 : ℝ) _).prod (isCompact_closedBall (0 : Pos) _)
  · intro p hp
    have h := trkP3_bumpKernel_support n m hp
    refine ⟨?_, ?_⟩
    · rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs]
      exact h.1
    · rw [Metric.mem_closedBall, dist_zero_right]
      exact h.2

lemma trkP3_timeKernel_integral (m : ℕ) :
    ∫ t : ℝ, trkP3_timeKernel m t = 1 :=
  (trkP3_timeBump m).integral_normed (μ := volume)

lemma trkP3_spaceKernel_integral (n : ℕ) :
    ∫ x : Pos, trkP3_spaceKernel n x = 1 :=
  (trkP3_spaceBump n).integral_normed (μ := volume)

lemma trkP3_timeKernel_integrable (m : ℕ) :
    Integrable (trkP3_timeKernel m) volume :=
  integrable_of_integral_eq_one (trkP3_timeKernel_integral m)

lemma trkP3_spaceKernel_integrable (n : ℕ) :
    Integrable (trkP3_spaceKernel n) volume :=
  integrable_of_integral_eq_one (trkP3_spaceKernel_integral n)

lemma trkP3_bumpKernel_integral (n m : ℕ) :
    ∫ p : ℝ × Pos, trkP3_bumpKernel n m p = 1 := by
  unfold trkP3_bumpKernel
  rw [Measure.volume_eq_prod ℝ Pos]
  rw [integral_prod_mul (trkP3_timeKernel m) (trkP3_spaceKernel n)]
  rw [trkP3_timeKernel_integral, trkP3_spaceKernel_integral, mul_one]

lemma trkP3_bumpKernel_integrable (n m : ℕ) :
    Integrable (trkP3_bumpKernel n m) volume := by
  unfold trkP3_bumpKernel
  rw [Measure.volume_eq_prod ℝ Pos]
  exact (trkP3_timeKernel_integrable m).mul_prod (trkP3_spaceKernel_integrable n)
    |> fun h => by simpa [trkP3_bumpKernel, mul_comm] using h


/-- `volume` on `ℝ × Pos` is invariant under translations. -/
lemma trkP3_volume_prod_addLeftInvariant :
    (volume : Measure (ℝ × Pos)).IsAddLeftInvariant := by
  rw [Measure.volume_eq_prod]
  infer_instance

/-- `volume` on `ℝ × Pos` is invariant under negation. -/
lemma trkP3_volume_prod_negInvariant :
    (volume : Measure (ℝ × Pos)).IsNegInvariant := by
  rw [Measure.volume_eq_prod]
  constructor
  rw [Measure.neg_def]
  have hneg : (Neg.neg : ℝ × Pos → ℝ × Pos) = Prod.map Neg.neg Neg.neg := by
    funext p; rfl
  rw [hneg, ← Measure.map_prod_map _ _ measurable_neg measurable_neg]
  have h1 : (volume : Measure ℝ).neg = volume :=
    (inferInstance : (volume : Measure ℝ).IsNegInvariant).neg_eq_self
  have h2 : (volume : Measure Pos).neg = volume :=
    (inferInstance : (volume : Measure Pos).IsNegInvariant).neg_eq_self
  rw [show Measure.map Neg.neg (volume : Measure ℝ) = volume from h1,
      show Measure.map Neg.neg (volume : Measure Pos) = volume from h2]

/-- The joint space-time mollification of `E`: convolution with the product bump
kernel of spatial scale `1/(n+1)` and time scale `1/(m+1)`, after clamping time. -/
noncomputable def trkP3_mollField (T : ℝ) (n m : ℕ) (E : ℝ → Pos → Pos) :
    ℝ → Pos → Pos :=
  fun t x => ((trkP3_bumpKernel n m) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
      (fun q : ℝ × Pos => E (trkS2_clamp 0 T q.1) q.2)) (t, x)

lemma trkP3_mollField_apply {T : ℝ} {n m : ℕ} {E : ℝ → Pos → Pos} (t : ℝ) (x : Pos) :
    trkP3_mollField T n m E t x =
      ∫ p : ℝ × Pos,
        trkP3_bumpKernel n m p • E (trkS2_clamp 0 T (t - p.1)) (x - p.2) ∂volume := by
  unfold trkP3_mollField
  rw [convolution_lsmul]
  rfl

lemma trkP3_field_clamp_bounded_at {T C₀ m κ ν : ℝ} {fIn : Phase → ℝ}
    {W : Measure C(ℝ≥0, Pos)} {E : ℝ → Pos → Pos}
    {γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase}
    (hT : 0 < T) (hD : IsData T C₀ m κ ν fIn W E γ) (t : ℝ) (x : Pos) :
    ‖E (trkS2_clamp 0 T t) x‖ ≤ C₀ :=
  hD.field_le _ (trkS2_clamp_mem hT.le t) x

lemma trkP3_field_clamp_locallyIntegrable {T C₀ m κ ν : ℝ} {fIn : Phase → ℝ}
    {W : Measure C(ℝ≥0, Pos)} {E : ℝ → Pos → Pos}
    {γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase}
    (hT : 0 < T) (hD : IsData T C₀ m κ ν fIn W E γ) :
    LocallyIntegrable (fun q : ℝ × Pos => E (trkS2_clamp 0 T q.1) q.2) volume := by
  have hmeas := trkP3_field_clamp_joint_measurable hT hD
  rw [locallyIntegrable_iff]
  intro k hk
  refine IntegrableOn.of_bound hk.measure_lt_top ?_ C₀ ?_
  · exact hmeas.aestronglyMeasurable.mono_measure Measure.restrict_le_self
  · filter_upwards with q
    exact trkP3_field_clamp_bounded_at hT hD q.1 q.2

/-- The joint space-time mollification is `C^∞` on `ℝ × Pos`. -/
lemma trkP3_mollField_contDiff {T C₀ m κ ν : ℝ} {fIn : Phase → ℝ}
    {W : Measure C(ℝ≥0, Pos)} {E : ℝ → Pos → Pos}
    {γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase}
    (hT : 0 < T) (hD : IsData T C₀ m κ ν fIn W E γ) (n m : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun q : ℝ × Pos => trkP3_mollField T n m E q.1 q.2) := by
  haveI : (volume : Measure (ℝ × Pos)).IsAddLeftInvariant :=
    trkP3_volume_prod_addLeftInvariant
  haveI : (volume : Measure (ℝ × Pos)).IsNegInvariant :=
    trkP3_volume_prod_negInvariant
  have hloc := trkP3_field_clamp_locallyIntegrable hT hD
  have h := (trkP3_bumpKernel_hasCompactSupport n m).contDiff_convolution_left
    (L := ContinuousLinearMap.lsmul ℝ ℝ) (μ := volume)
    (trkP3_bumpKernel_contDiff n m (k := (⊤ : ℕ∞))) hloc
  exact h

/-- The mollified field at every fixed time is smooth in `x`. -/
lemma trkP3_mollField_contDiff_x {T C₀ m κ ν : ℝ} {fIn : Phase → ℝ}
    {W : Measure C(ℝ≥0, Pos)} {E : ℝ → Pos → Pos}
    {γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase}
    (hT : 0 < T) (hD : IsData T C₀ m κ ν fIn W E γ) (n m : ℕ) (t : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x : Pos => trkP3_mollField T n m E t x) := by
  have h := trkP3_mollField_contDiff hT hD n m
  exact h.comp (contDiff_const.prodMk contDiff_id)

/-- The mollified field is jointly continuous. -/
lemma trkP3_mollField_continuous {T C₀ m κ ν : ℝ} {fIn : Phase → ℝ}
    {W : Measure C(ℝ≥0, Pos)} {E : ℝ → Pos → Pos}
    {γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase}
    (hT : 0 < T) (hD : IsData T C₀ m κ ν fIn W E γ) (n m : ℕ) :
    Continuous (fun q : ℝ × Pos => trkP3_mollField T n m E q.1 q.2) :=
  (trkP3_mollField_contDiff hT hD n m).continuous

/-- The mollified field is measurable jointly. -/
lemma trkP3_mollField_measurable {T C₀ m κ ν : ℝ} {fIn : Phase → ℝ}
    {W : Measure C(ℝ≥0, Pos)} {E : ℝ → Pos → Pos}
    {γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase}
    (hT : 0 < T) (hD : IsData T C₀ m κ ν fIn W E γ) (n m : ℕ) :
    Measurable (fun q : ℝ × Pos => trkP3_mollField T n m E q.1 q.2) :=
  (trkP3_mollField_continuous hT hD n m).measurable

/-- The mollified field is measurable in time at every fixed position. -/
lemma trkP3_mollField_measurable_time {T C₀ m κ ν : ℝ} {fIn : Phase → ℝ}
    {W : Measure C(ℝ≥0, Pos)} {E : ℝ → Pos → Pos}
    {γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase}
    (hT : 0 < T) (hD : IsData T C₀ m κ ν fIn W E γ) (n m : ℕ) (x : Pos) :
    Measurable (fun t : ℝ => trkP3_mollField T n m E t x) := by
  have h := trkP3_mollField_measurable hT hD n m
  exact h.comp (measurable_id.prodMk measurable_const)

lemma trkP3_mollField_integrand_integrable {T C₀ m κ ν : ℝ} {fIn : Phase → ℝ}
    {W : Measure C(ℝ≥0, Pos)} {E : ℝ → Pos → Pos}
    {γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase}
    (hT : 0 < T) (hD : IsData T C₀ m κ ν fIn W E γ) (n m : ℕ) (t : ℝ) (x : Pos) :
    Integrable (fun p : ℝ × Pos =>
      trkP3_bumpKernel n m p • E (trkS2_clamp 0 T (t - p.1)) (x - p.2)) volume := by
  have hC₀ : 0 ≤ C₀ := by
    have h := hD.field_le 0 ⟨le_refl 0, hT.le⟩ 0
    exact (norm_nonneg _).trans h
  have hmeas : Measurable (fun p : ℝ × Pos =>
      trkP3_bumpKernel n m p • E (trkS2_clamp 0 T (t - p.1)) (x - p.2)) := by
    have hK : Measurable (trkP3_bumpKernel n m) :=
      (trkP3_bumpKernel_contDiff n m (k := (⊤ : ℕ∞))).continuous.measurable
    have hEc : Measurable (fun p : ℝ × Pos =>
        E (trkS2_clamp 0 T (t - p.1)) (x - p.2)) := by
      have hmap : Measurable (fun p : ℝ × Pos =>
          (t - p.1, x - p.2)) :=
        (measurable_const.sub (measurable_fst)).prodMk
          (measurable_const.sub (measurable_snd))
      exact (trkP3_field_clamp_joint_measurable hT hD).comp hmap
    exact hK.smul hEc
  refine Integrable.mono' ((trkP3_bumpKernel_integrable n m).mul_const C₀)
    hmeas.aestronglyMeasurable ?_
  filter_upwards with p
  rw [norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (trkP3_bumpKernel_nonneg n m p)]
  exact mul_le_mul_of_nonneg_left (trkP3_field_clamp_bounded_at hT hD (t - p.1) (x - p.2))
    (trkP3_bumpKernel_nonneg n m p)

/-- The mollified field keeps the uniform `C₀` bound. -/
lemma trkP3_mollField_bounded {T C₀ m κ ν : ℝ} {fIn : Phase → ℝ}
    {W : Measure C(ℝ≥0, Pos)} {E : ℝ → Pos → Pos}
    {γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase}
    (hT : 0 < T) (hD : IsData T C₀ m κ ν fIn W E γ) (n m : ℕ) (t : ℝ) (x : Pos) :
    ‖trkP3_mollField T n m E t x‖ ≤ C₀ := by
  have hC₀ : 0 ≤ C₀ := by
    have h := hD.field_le 0 ⟨le_refl 0, hT.le⟩ 0
    exact (norm_nonneg _).trans h
  rw [trkP3_mollField_apply]
  have hint := trkP3_mollField_integrand_integrable hT hD n m t x
  have hbound : Integrable (fun p : ℝ × Pos => trkP3_bumpKernel n m p * C₀) volume :=
    (trkP3_bumpKernel_integrable n m).mul_const C₀
  have hmono : ∀ p : ℝ × Pos,
      ‖trkP3_bumpKernel n m p • E (trkS2_clamp 0 T (t - p.1)) (x - p.2)‖ ≤
        trkP3_bumpKernel n m p * C₀ := by
    intro p
    rw [norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (trkP3_bumpKernel_nonneg n m p)]
    exact mul_le_mul_of_nonneg_left
      (trkP3_field_clamp_bounded_at hT hD (t - p.1) (x - p.2))
      (trkP3_bumpKernel_nonneg n m p)
  calc ‖∫ p : ℝ × Pos,
        trkP3_bumpKernel n m p • E (trkS2_clamp 0 T (t - p.1)) (x - p.2) ∂volume‖
      ≤ ∫ p : ℝ × Pos,
          ‖trkP3_bumpKernel n m p • E (trkS2_clamp 0 T (t - p.1)) (x - p.2)‖ ∂volume :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ p : ℝ × Pos, trkP3_bumpKernel n m p * C₀ ∂volume :=
        integral_mono hint.norm hbound hmono
    _ = C₀ := by
        rw [integral_mul_const, trkP3_bumpKernel_integral, one_mul]

/-- The mollified field keeps the `C₀` spatial Lipschitz constant. -/
lemma trkP3_mollField_lip {T C₀ m κ ν : ℝ} {fIn : Phase → ℝ}
    {W : Measure C(ℝ≥0, Pos)} {E : ℝ → Pos → Pos}
    {γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase}
    (hT : 0 < T) (hD : IsData T C₀ m κ ν fIn W E γ) (n m : ℕ) (t : ℝ) (x y : Pos) :
    ‖trkP3_mollField T n m E t x - trkP3_mollField T n m E t y‖ ≤ C₀ * ‖x - y‖ := by
  rw [trkP3_mollField_apply, trkP3_mollField_apply]
  have hx := trkP3_mollField_integrand_integrable hT hD n m t x
  have hy := trkP3_mollField_integrand_integrable hT hD n m t y
  have hdiff : (∫ p : ℝ × Pos,
        trkP3_bumpKernel n m p • E (trkS2_clamp 0 T (t - p.1)) (x - p.2) ∂volume) -
      (∫ p : ℝ × Pos,
        trkP3_bumpKernel n m p • E (trkS2_clamp 0 T (t - p.1)) (y - p.2) ∂volume) =
      ∫ p : ℝ × Pos,
        (trkP3_bumpKernel n m p • E (trkS2_clamp 0 T (t - p.1)) (x - p.2) -
          trkP3_bumpKernel n m p • E (trkS2_clamp 0 T (t - p.1)) (y - p.2)) ∂volume := by
    rw [← integral_sub hx hy]
  rw [hdiff]
  have hbound : Integrable (fun p : ℝ × Pos =>
      trkP3_bumpKernel n m p * (C₀ * ‖x - y‖)) volume :=
    (trkP3_bumpKernel_integrable n m).mul_const (C₀ * ‖x - y‖)
  have hmono : ∀ p : ℝ × Pos,
      ‖trkP3_bumpKernel n m p • E (trkS2_clamp 0 T (t - p.1)) (x - p.2) -
        trkP3_bumpKernel n m p • E (trkS2_clamp 0 T (t - p.1)) (y - p.2)‖ ≤
        trkP3_bumpKernel n m p * (C₀ * ‖x - y‖) := by
    intro p
    rw [← smul_sub, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (trkP3_bumpKernel_nonneg n m p)]
    have hlip := hD.field_lip (trkS2_clamp 0 T (t - p.1))
      (trkS2_clamp_mem hT.le _) (x - p.2) (y - p.2)
    have hdist : ‖(x - p.2) - (y - p.2)‖ = ‖x - y‖ := by
      congr 1
      abel
    rw [hdist] at hlip
    exact mul_le_mul_of_nonneg_left hlip (trkP3_bumpKernel_nonneg n m p)
  calc ‖∫ p : ℝ × Pos,
        (trkP3_bumpKernel n m p • E (trkS2_clamp 0 T (t - p.1)) (x - p.2) -
          trkP3_bumpKernel n m p • E (trkS2_clamp 0 T (t - p.1)) (y - p.2)) ∂volume‖
      ≤ ∫ p : ℝ × Pos,
          ‖trkP3_bumpKernel n m p • E (trkS2_clamp 0 T (t - p.1)) (x - p.2) -
            trkP3_bumpKernel n m p • E (trkS2_clamp 0 T (t - p.1)) (y - p.2)‖ ∂volume :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ p : ℝ × Pos, trkP3_bumpKernel n m p * (C₀ * ‖x - y‖) ∂volume :=
        integral_mono (hx.sub hy).norm hbound hmono
    _ = C₀ * ‖x - y‖ := by
        rw [integral_mul_const, trkP3_bumpKernel_integral, one_mul]

end VPFPChaos.Tracking.P3

