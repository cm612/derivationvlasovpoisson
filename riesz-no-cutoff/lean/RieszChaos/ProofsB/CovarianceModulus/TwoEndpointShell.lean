module

public import RieszChaos.ProofsB.EqUClosing
public import RieszChaos.ProofsB.SchattenReduction
public import RieszChaos.ProofsB.SchattenDuhamel
public import RieszChaos.ProofsB.TimeIntegratedKernelLayer
public import RieszChaos.Proofs.PulledBackContinuity
public import RieszChaos.Proofs.Centring

/-!
# Two-endpoint shell estimates for the covariance defect

Two-endpoint versions of the time-integral shell estimates of `ShellNorm` and
`ShellTime` on an arbitrary `[a0, b0] ⊆ profileTimeInterval T = [0, T+1]`:
helpers, the short- and long-interval single-shell bounds
`shellCutKernel_timeIntegral_short_le2` and
`shellCutKernel_timeIntegral_uniform2`.
-/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped InnerProduct InnerProductSpace ENNReal NNReal Classical

namespace RieszChaos.ProofsB

open RieszChaos RieszChaos.Proofs

variable {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}

/-! ## Elementary two-endpoint identities -/

/-- On `[a,b]` with `a ≤ b`, the pointwise time integral is the Bochner
integral against `volume.restrict (uIoc a b)`. -/
lemma timeIntegratedKernel_eq_restrict_gen (K : ℝ → Phase → Phase → ℝ) {a b : ℝ}
    (hab : a ≤ b) (z z' : Phase) :
    timeIntegratedKernel K a b z z' =
      ∫ r, K r z z' ∂(volume.restrict (Set.uIoc a b)) := by
  unfold timeIntegratedKernel
  rw [intervalIntegral.integral_of_le hab]
  change (∫ r in Set.Ioc a b, K r z z' ∂volume) =
    ∫ r, K r z z' ∂(volume.restrict (Set.uIoc a b))
  rw [Set.uIoc_of_le hab]

/-- Translation of the kernel in the time variable. -/
lemma timeIntegratedKernel_comp_add_right (K : ℝ → Phase → Phase → ℝ)
    (a0 a b : ℝ) :
    timeIntegratedKernel (fun r z z' => K (a0 + r) z z') a b =
      timeIntegratedKernel K (a0 + a) (a0 + b) := by
  funext z z'
  unfold timeIntegratedKernel
  calc ∫ r in a..b, K (a0 + r) z z'
      = ∫ r in a..b, (fun x : ℝ => K x z z') (r + a0) := by
          apply intervalIntegral.integral_congr
          intro r _
          dsimp only
          rw [add_comm]
    _ = ∫ x in a + a0..b + a0, K x z z' :=
          intervalIntegral.integral_comp_add_right (f := fun x : ℝ => K x z z') a0
    _ = ∫ x in a0 + a..a0 + b, K x z z' := by
          rw [add_comm a a0, add_comm b a0]

/-- Global measurability of the ball indicator extended by the empty set
outside `profileTimeInterval T`. -/
lemma measurableSet_ballSet_setOf (hframe : IsVlasovFrame α T f Φ) (a : ℝ) :
    MeasurableSet {q : ℝ × (Phase × Phase) |
      q.2 ∈ (if q.1 ∈ profileTimeInterval T then ballSet Φ a q.1 else ∅)} := by
  let S : Set (ℝ × (Phase × Phase)) :=
    profileTimeInterval T ×ˢ (univ : Set (Phase × Phase))
  have hSclosed : IsClosed S := isClosed_Icc.prod isClosed_univ
  have hclosed : IsClosed (S ∩ (fun q : ℝ × (Phase × Phase) =>
      relDistance Φ q.1 q.2) ⁻¹' Set.Iic a) :=
    (continuousOn_relDistance (f := f) (T := T) (α := α) hframe).preimage_isClosed_of_isClosed
      hSclosed isClosed_Iic
  have hmeas := hclosed.measurableSet
  convert hmeas using 1
  ext q
  by_cases hmem : q.1 ∈ profileTimeInterval T
  · simp [S, hmem, ballSet]
  · simp [S, hmem]

/-- Fixed-time a.e. strong measurability of the shell-cut raw kernel. -/
lemma aeStronglyMeasurable_shellCutKernel_fixed
    (hbase : BaseProfile α T f) (hframe : IsVlasovFrame α T f Φ)
    {r s : ℝ} (hs : s ∈ profileTimeInterval T) :
    AEStronglyMeasurable (Function.uncurry (shellCutKernel α f Φ r s))
      ((vlasovMeasure f 0).prod (vlasovMeasure f 0)) := by
  have hΦ : Continuous (fun z : Phase => Φ s 0 z) :=
    continuous_flow_space_fixed hframe hs
  have hscore_cont : Continuous (fun z : Phase => velocityScore f s (Φ s 0 z)) := by
    have hj := pr_score_continuousOn hbase.toC2
    have hcont : ContinuousOn (fun z : Phase => velocityScore f s (Φ s 0 z)) univ :=
      hj.comp (continuousOn_const.prodMk hΦ.continuousOn)
        (fun z _ => ⟨hs, mem_univ _⟩)
    exact continuousOn_univ.mp hcont
  have hp1 : Continuous (fun p : Phase × Phase => position (Φ s 0 p.1)) :=
    (continuous_fst.comp hΦ).comp continuous_fst
  have hp2 : Continuous (fun p : Phase × Phase => position (Φ s 0 p.2)) :=
    (continuous_fst.comp hΦ).comp continuous_snd
  have hpos_cont : Continuous (fun p : Phase × Phase =>
      position (Φ s 0 p.1) - position (Φ s 0 p.2)) := hp1.sub hp2
  have hrel_cont : Continuous (fun p : Phase × Phase => relDistance Φ s p) :=
    hpos_cont.norm
  have hKmeas : Measurable (fun p : Phase × Phase =>
      rieszKernel α (position (Φ s 0 p.1) - position (Φ s 0 p.2))) :=
    (pr_rieszKernel_measurable α).comp hpos_cont.measurable
  have hinner : Measurable (fun p : Phase × Phase =>
      ⟪velocityScore f s (Φ s 0 p.1),
        rieszKernel α (position (Φ s 0 p.1) - position (Φ s 0 p.2))⟫_ℝ) :=
    (hscore_cont.comp continuous_fst).measurable.inner hKmeas
  have hind_meas : Measurable (fun p : Phase × Phase =>
      ((shellSet Φ r s).indicator (fun _ : Phase × Phase => (1 : ℝ))) p) := by
    have hset : MeasurableSet (shellSet Φ r s) := by
      have h1 : MeasurableSet {p : Phase × Phase | r / 2 < relDistance Φ s p} :=
        measurableSet_lt measurable_const hrel_cont.measurable
      have h2 : MeasurableSet {p : Phase × Phase | relDistance Φ s p ≤ r} :=
        measurableSet_le hrel_cont.measurable measurable_const
      exact h1.inter h2
    exact measurable_const.indicator hset
  have hprod : Measurable (Function.uncurry (shellCutKernel α f Φ r s)) := by
    have hfun : Function.uncurry (shellCutKernel α f Φ r s) =
        fun p : Phase × Phase =>
          ⟪velocityScore f s (Φ s 0 p.1),
            rieszKernel α (position (Φ s 0 p.1) - position (Φ s 0 p.2))⟫_ℝ *
          ((shellSet Φ r s).indicator (fun _ : Phase × Phase => (1 : ℝ))) p := by
      funext p
      rfl
    rw [hfun]
    exact hinner.mul hind_meas
  exact hprod.aestronglyMeasurable

/-- Short-interval single-shell estimate on any subinterval of
`profileTimeInterval T`. -/
theorem shellCutKernel_timeIntegral_short_le2
    (hbase : BaseProfile α T f) (hframe : IsVlasovFrame α T f Φ)
    (hα : IsRieszExponent α) {B C1 Ccube u₀ : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ t ∈ profileTimeInterval T, ∀ z : Phase, ‖velocityScore f t z‖ ≤ B)
    (hC10 : 0 ≤ C1) (_hCcube0 : 0 ≤ Ccube) (_hu₀ : 0 < u₀) (_hu₀1 : u₀ ≤ 1)
    (hshort : ∀ r ∈ profileTimeInterval T, ∀ r' ∈ profileTimeInterval T,
        |r' - r| ≤ u₀ → ∀ a : ℝ, 0 < a → a ≤ 1 →
          ((vlasovMeasure f 0).prod (vlasovMeasure f 0)) {p : Phase × Phase |
              ‖position (Φ r 0 p.1) - position (Φ r 0 p.2)‖ ≤ a ∧
              ‖position (Φ r' 0 p.1) - position (Φ r' 0 p.2)‖ ≤ a} ≤
            ENNReal.ofReal (C1 * visitBound a |r' - r|))
    (hcube : ∀ r ∈ profileTimeInterval T, ∀ r' ∈ profileTimeInterval T,
        ∀ a : ℝ, 0 < a →
          ((vlasovMeasure f 0).prod (vlasovMeasure f 0)).real {p : Phase × Phase |
              ‖position (Φ r 0 p.1) - position (Φ r 0 p.2)‖ ≤ a ∧
              ‖position (Φ r' 0 p.1) - position (Φ r' 0 p.2)‖ ≤ a} ≤
            Ccube * a ^ 3)
    {a0 b0 r : ℝ} (ha0 : a0 ∈ profileTimeInterval T)
    (hb0 : b0 ∈ profileTimeInterval T) (hab : a0 ≤ b0) (hb0u : b0 - a0 ≤ u₀)
    (hr0 : 0 < r) (hr1 : r ≤ 1) :
    IsHilbertSchmidtKernel (vlasovMeasure f 0)
        (timeIntegratedKernel (shellCutKernel α f Φ r) a0 b0) ∧
      kernelHSNorm (vlasovMeasure f 0)
          (timeIntegratedKernel (shellCutKernel α f Φ r) a0 b0) ≤
        (B * (2 : ℝ) ^ α * Real.sqrt (3 * max C1 Ccube)) *
          Real.sqrt (b0 - a0) * r ^ (2 - α) := by
  have hprob : IsProbabilityMeasure (vlasovMeasure f 0) :=
    isProbabilityMeasure_vlasovMeasure_zero hbase
  let μ : Measure Phase := vlasovMeasure f 0
  let μp : Measure (Phase × Phase) := μ.prod μ
  let CV : ℝ := max C1 Ccube
  let E : ℝ → Set (Phase × Phase) := fun s =>
    if s ∈ profileTimeInterval T then ballSet Φ r s else ∅
  let M : ℝ := B * (r / 2) ^ (-α)
  have hCV0 : 0 ≤ CV := le_trans hC10 (le_max_left _ _)
  have hM0 : 0 ≤ M := mul_nonneg hB0 (Real.rpow_nonneg (by positivity) _)
  have ha0le : a0 ≤ T + 1 := ha0.2
  have hb0le : b0 ≤ T + 1 := hb0.2
  have hshort_ineq := kernelHSNorm_timeIntegratedKernel_short_le
    (μ := μ) (K := shellCutKernel α f Φ r) (E := E)
    (a0 := a0) (b0 := b0) (M := M) (a := r) (CV := CV)
    hab hM0 hr0 hCV0
    (by
      intro s hs
      have hsprof : s ∈ profileTimeInterval T :=
        ⟨le_trans ha0.1 hs.1, le_trans hs.2 hb0.2⟩
      simp [E, hsprof]
      exact measurableSet_ballSet (f := f) (T := T) (α := α) hframe hsprof r)
    (measurableSet_ballSet_setOf (f := f) (T := T) (α := α) hframe r)
    (by
      intro s hs p
      have hsprof : s ∈ profileTimeInterval T :=
        ⟨le_trans ha0.1 hs.1, le_trans hs.2 hb0.2⟩
      have hnorm := norm_shellCutKernel_le (f := f) (T := T) (Φ := Φ) (α := α)
        hα hB0 hB hsprof hr0 p
      have hind : (shellSet Φ r s).indicator (fun _ : Phase × Phase => (1 : ℝ)) p ≤
          (E s).indicator (fun _ : Phase × Phase => (1 : ℝ)) p := by
        simp [E, hsprof]
        by_cases hp : p ∈ shellSet Φ r s
        · have hpb : p ∈ ballSet Φ r s := hp.2
          rw [Set.indicator_of_mem hp, Set.indicator_of_mem hpb]
        · rw [Set.indicator_of_notMem hp]
          exact Set.indicator_nonneg (fun _ _ => by norm_num) p
      calc |shellCutKernel α f Φ r s p.1 p.2|
          = ‖shellCutKernel α f Φ r s p.1 p.2‖ := (Real.norm_eq_abs _).symm
        _ ≤ M * (shellSet Φ r s).indicator (fun _ : Phase × Phase => (1 : ℝ)) p :=
            hnorm
        _ ≤ M * (E s).indicator (fun _ : Phase × Phase => (1 : ℝ)) p :=
            mul_le_mul_of_nonneg_left hind hM0)
    (by
      intro s hs
      have hsprof : s ∈ profileTimeInterval T :=
        ⟨le_trans ha0.1 hs.1, le_trans hs.2 hb0.2⟩
      exact aeStronglyMeasurable_shellCutKernel_fixed hbase hframe hsprof)
    (by
      have hT1 : (T + 1) ∈ profileTimeInterval T :=
        ⟨by linarith [hbase.hT], le_rfl⟩
      have hjoint := aeStronglyMeasurable_shellCutKernel_joint
        (f := f) (T := T) (α := α) hbase hframe (a := r) (s := T + 1) hT1
      have hle : (volume.restrict (Set.uIoc a0 b0)).prod μp ≤
          (volume.restrict (Set.Ioc 0 (T + 1))).prod μp := by
        refine Measure.prod_mono (Measure.restrict_mono ?_ le_rfl) le_rfl
        intro x hx
        rw [Set.uIoc_of_le hab] at hx
        exact ⟨by linarith [ha0.1, hx.1], hx.2.trans hb0le⟩
      simpa [μ, μp] using hjoint.mono_measure hle)
    (by
      intro s hs
      have hsprof : s ∈ profileTimeInterval T :=
        ⟨le_trans ha0.1 hs.1, le_trans hs.2 hb0.2⟩
      have hset : E s = ballSet Φ r s := by simp [E, hsprof]
      have hpairs : ballSet Φ r s =
          {p : Phase × Phase |
            ‖position (Φ s 0 p.1) - position (Φ s 0 p.2)‖ ≤ r ∧
            ‖position (Φ s 0 p.1) - position (Φ s 0 p.2)‖ ≤ r} := by
        ext p
        simp [ballSet, relDistance, relPosition]
      have hreal := hcube s hsprof s hsprof r hr0
      rw [hpairs] at hset
      have hreal' : μp.real (E s) ≤ Ccube * r ^ 3 := by
        rw [hset]
        exact hreal
      have hto : (μp (E s)).toReal ≤ Ccube * r ^ 3 := by
        simpa [Measure.real] using hreal'
      have hfin : μp (E s) ≠ ⊤ := measure_ne_top μp _
      have hle : μp (E s) ≤ ENNReal.ofReal (Ccube * r ^ 3) := by
        rw [← ENNReal.ofReal_toReal hfin]
        exact ENNReal.ofReal_le_ofReal hto
      refine hle.trans (ENNReal.ofReal_le_ofReal ?_)
      exact mul_le_mul_of_nonneg_right (le_max_right C1 Ccube) (by positivity))
    (by
      intro s hs s' hs' hne
      have hsprof : s ∈ profileTimeInterval T :=
        ⟨le_trans ha0.1 hs.1, le_trans hs.2 hb0.2⟩
      have hs'prof : s' ∈ profileTimeInterval T :=
        ⟨le_trans ha0.1 hs'.1, le_trans hs'.2 hb0.2⟩
      have hset : E s ∩ E s' =
          {p : Phase × Phase |
            ‖position (Φ s 0 p.1) - position (Φ s 0 p.2)‖ ≤ r ∧
            ‖position (Φ s' 0 p.1) - position (Φ s' 0 p.2)‖ ≤ r} := by
        ext p
        simp [E, hsprof, hs'prof, ballSet, relDistance, relPosition]
      rw [hset]
      have hδ : |s' - s| ≤ u₀ := by
        rw [abs_le]
        constructor <;> linarith [hs.1, hs.2, hs'.1, hs'.2, hb0u]
      have hbound := hshort s hsprof s' hs'prof hδ r hr0 hr1
      have hne_abs : |s' - s| ≠ 0 := by
        intro h0
        have : s' - s = 0 := abs_eq_zero.mp h0
        exact hne (by linarith)
      have hvb : visitBound r |s' - s| = min (r ^ 3) (r ^ 6 / |s' - s| ^ 3) :=
        visitBound_of_ne hne_abs
      rw [hvb] at hbound
      refine hbound.trans (ENNReal.ofReal_le_ofReal ?_)
      have hmin0 : 0 ≤ min (r ^ 3) (r ^ 6 / |s' - s| ^ 3) :=
        le_min (by positivity) (by positivity)
      have := mul_le_mul_of_nonneg_right (le_max_left C1 Ccube) hmin0
      simpa [CV, abs_sub_comm] using this)
  refine ⟨hshort_ineq.1, ?_⟩
  have hsqrt_mul : Real.sqrt (3 * CV * (b0 - a0)) =
      Real.sqrt (3 * CV) * Real.sqrt (b0 - a0) := by
    rw [Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 3 * CV)]
  have hr_pow : r ^ (-α) * r ^ 2 = r ^ (2 - α) := by
    rw [← Real.rpow_natCast r 2, ← Real.rpow_add hr0]
    congr 1
    ring
  calc kernelHSNorm μ (timeIntegratedKernel (shellCutKernel α f Φ r) a0 b0)
      ≤ M * r ^ 2 * Real.sqrt (3 * CV * (b0 - a0)) := hshort_ineq.2
    _ = B * (r / 2) ^ (-α) * r ^ 2 *
          (Real.sqrt (3 * CV) * Real.sqrt (b0 - a0)) := by
          rw [hsqrt_mul]
    _ = B * ((2 : ℝ) ^ α * r ^ (-α)) * r ^ 2 *
          (Real.sqrt (3 * CV) * Real.sqrt (b0 - a0)) := by
          rw [half_rpow_neg hr0 α]
    _ = (B * (2 : ℝ) ^ α * Real.sqrt (3 * CV)) * Real.sqrt (b0 - a0) *
          (r ^ (-α) * r ^ 2) := by ring
    _ = (B * (2 : ℝ) ^ α * Real.sqrt (3 * CV)) * Real.sqrt (b0 - a0) *
          r ^ (2 - α) := by rw [hr_pow]

/-- Long-interval single-shell estimate on any subinterval of
`profileTimeInterval T`, obtained by translation and the partition lemma. -/
theorem shellCutKernel_timeIntegral_uniform2
    (hbase : BaseProfile α T f) (hframe : IsVlasovFrame α T f Φ)
    (hα : IsRieszExponent α) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a0 ∈ profileTimeInterval T,
      ∀ b0 ∈ profileTimeInterval T, a0 ≤ b0 → ∀ r : ℝ, 0 < r → r ≤ 1 →
        IsHilbertSchmidtKernel (vlasovMeasure f 0)
            (timeIntegratedKernel (shellCutKernel α f Φ r) a0 b0) ∧
          kernelHSNorm (vlasovMeasure f 0)
              (timeIntegratedKernel (shellCutKernel α f Φ r) a0 b0) ≤
            C * Real.sqrt (b0 - a0) * r ^ (2 - α) := by
  obtain ⟨C1, hC10, u₀, hu₀pos, hu₀le1, hshort⟩ :=
    visit_bound_pair_short_visitBound (f := f) (T := T) (α := α) hbase hframe
  obtain ⟨Ccube, hCcube0, hcube⟩ :=
    visit_bound_pair_cube_real (f := f) (T := T) (α := α) hbase hframe
  obtain ⟨B, hB0, hB⟩ := pr_score_bound hbase.toC2
  let C0 : ℝ := B * (2 : ℝ) ^ α * Real.sqrt (3 * max C1 Ccube)
  have hC00 : 0 ≤ C0 := by
    have h1 : 0 ≤ (2 : ℝ) ^ α := Real.rpow_nonneg (by norm_num) _
    have h2 : 0 ≤ Real.sqrt (3 * max C1 Ccube) := Real.sqrt_nonneg _
    positivity
  let D : ℝ := Real.sqrt ((T + 1) / u₀ + 1)
  have hD0 : 0 ≤ D := Real.sqrt_nonneg _
  refine ⟨C0 * D, mul_nonneg hC00 hD0, ?_⟩
  intro a0 ha0 b0 hb0 hab r hr0 hr1
  let K' : ℝ → Phase → Phase → ℝ :=
    fun t z z' => shellCutKernel α f Φ r (a0 + t) z z'
  have hprob : IsProbabilityMeasure (vlasovMeasure f 0) :=
    isProbabilityMeasure_vlasovMeasure_zero hbase
  let S' : ℝ := T + 1 - a0
  have hS'0 : 0 ≤ S' := by dsimp [S']; linarith [ha0.2]
  have hrpow0 : 0 ≤ r ^ (2 - α) := Real.rpow_nonneg hr0.le _
  have hCconst0 : 0 ≤ C0 * r ^ (2 - α) := mul_nonneg hC00 hrpow0
  have hshort' : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ S' → b - a ≤ u₀ →
      IsHilbertSchmidtKernel (vlasovMeasure f 0) (timeIntegratedKernel K' a b) ∧
        kernelHSNorm (vlasovMeasure f 0) (timeIntegratedKernel K' a b) ≤
          (C0 * r ^ (2 - α)) * Real.sqrt (b - a) := by
    intro a b ha0n hab' hbS' hlen
    have haa : a0 + a ∈ profileTimeInterval T := by
      refine ⟨by linarith [ha0.1, ha0n], ?_⟩
      have hbT : b ≤ S' := hbS'
      dsimp [S'] at hbT
      linarith
    have hbb : a0 + b ∈ profileTimeInterval T := by
      refine ⟨by linarith [ha0.1, ha0n, hab'], ?_⟩
      have hbT : b ≤ S' := hbS'
      dsimp [S'] at hbT
      linarith
    have hsub : (a0 + b) - (a0 + a) = b - a := by ring
    have hshortab := shellCutKernel_timeIntegral_short_le2
      (f := f) (T := T) (Φ := Φ) hbase hframe hα hB0 hB hC10 hCcube0
      hu₀pos hu₀le1 hshort hcube haa hbb (by linarith) (by rw [hsub]; exact hlen)
      hr0 hr1
    have htrans := timeIntegratedKernel_comp_add_right
      (shellCutKernel α f Φ r) a0 a b
    have htrans' : timeIntegratedKernel K' a b =
        timeIntegratedKernel (shellCutKernel α f Φ r) (a0 + a) (a0 + b) := htrans
    rw [htrans']
    refine ⟨hshortab.1, ?_⟩
    have h1 := hshortab.2
    rw [hsub] at h1
    calc kernelHSNorm (vlasovMeasure f 0)
            (timeIntegratedKernel (shellCutKernel α f Φ r) (a0 + a) (a0 + b))
        ≤ (C0 * Real.sqrt (b - a)) * r ^ (2 - α) := h1
      _ = (C0 * r ^ (2 - α)) * Real.sqrt (b - a) := by ring
  have hT1 : (T + 1) ∈ profileTimeInterval T :=
    ⟨by linarith [hbase.hT], le_rfl⟩
  let M : ℝ := B * (r / 2) ^ (-α)
  have hM0 : 0 ≤ M := mul_nonneg hB0 (Real.rpow_nonneg (by positivity) _)
  have hKmeas : AEStronglyMeasurable
      (fun q : ℝ × (Phase × Phase) =>
        shellCutKernel α f Φ r q.1 q.2.1 q.2.2)
      ((volume.restrict (Set.Ioc 0 (T + 1))).prod
        ((vlasovMeasure f 0).prod (vlasovMeasure f 0))) :=
    aeStronglyMeasurable_shellCutKernel_joint (f := f) (T := T) (α := α)
      hbase hframe (a := r) (s := T + 1) hT1
  have hKbound : ∀ s ∈ Set.Icc (0 : ℝ) (T + 1), ∀ p : Phase × Phase,
      |shellCutKernel α f Φ r s p.1 p.2| ≤ M := by
    intro s hs p
    have hle := norm_shellCutKernel_le (f := f) (T := T) (Φ := Φ) (α := α)
      hα hB0 hB hs hr0 p
    have hind_le : (shellSet Φ r s).indicator (fun _ : Phase × Phase => (1 : ℝ)) p ≤ 1 := by
      by_cases hp : p ∈ shellSet Φ r s
      · simp [Set.indicator_of_mem hp]
      · simp [Set.indicator_of_notMem hp]
    calc |shellCutKernel α f Φ r s p.1 p.2|
        = ‖shellCutKernel α f Φ r s p.1 p.2‖ := (Real.norm_eq_abs _).symm
      _ ≤ M * (shellSet Φ r s).indicator (fun _ : Phase × Phase => (1 : ℝ)) p := hle
      _ ≤ M * 1 := mul_le_mul_of_nonneg_left hind_le hM0
      _ = M := mul_one M
  have hadd_ae : ∀ a b c : ℝ, 0 ≤ a → a ≤ b → b ≤ c → c ≤ S' →
      Function.uncurry (timeIntegratedKernel K' a c) =ᵐ[
        (vlasovMeasure f 0).prod (vlasovMeasure f 0)]
        fun p : Phase × Phase =>
          timeIntegratedKernel K' a b p.1 p.2 +
            timeIntegratedKernel K' b c p.1 p.2 := by
    intro a b c ha0n hab' hbc' hcS'
    have hadj := timeIntegratedKernel_add_adjacent_ae
      (μ := vlasovMeasure f 0) (K := shellCutKernel α f Φ r)
      (S := T + 1) (M := M) hM0 hKmeas hKbound
      (a := a0 + a) (b := a0 + b) (c := a0 + c)
      (by linarith [ha0.1, ha0n])
      (by linarith)
      (by linarith)
      (by
        have hcS'' : c ≤ T + 1 - a0 := hcS'
        linarith [ha0.1])
    -- rewrite all three time integrals by translation
    have h1 := timeIntegratedKernel_comp_add_right (shellCutKernel α f Φ r) a0 a c
    have h2 := timeIntegratedKernel_comp_add_right (shellCutKernel α f Φ r) a0 a b
    have h3 := timeIntegratedKernel_comp_add_right (shellCutKernel α f Φ r) a0 b c
    dsimp only [K']
    simpa only [Function.uncurry, h1, h2, h3] using hadj
  have hmain := kernelHSNorm_timeIntegratedKernel_le_of_short_ae
    (μ := vlasovMeasure f 0) (K := K') (u := u₀) (S := S')
    (C := C0 * r ^ (2 - α)) hu₀pos hS'0 hCconst0 hshort' hadd_ae
    (b0 - a0) (by linarith) (by
      have := hb0.2
      dsimp [S']
      linarith)
  have htrans0 : timeIntegratedKernel K' 0 (b0 - a0) =
      timeIntegratedKernel (shellCutKernel α f Φ r) a0 b0 := by
    have h := timeIntegratedKernel_comp_add_right (shellCutKernel α f Φ r) a0 0 (b0 - a0)
    have hleft : K' = fun t z z' => shellCutKernel α f Φ r (a0 + t) z z' := rfl
    rw [hleft, h]
    have h0 : a0 + 0 = a0 := by ring
    have h1 : a0 + (b0 - a0) = b0 := by ring
    rw [h0, h1]
  rw [htrans0] at hmain
  refine ⟨hmain.1, ?_⟩
  have hsqrt_le : Real.sqrt (S' / u₀ + 1) ≤ D := by
    apply Real.sqrt_le_sqrt
    have hS'T : S' ≤ T + 1 := by dsimp [S']; linarith [ha0.1]
    have hdiv : S' / u₀ ≤ (T + 1) / u₀ := div_le_div_of_nonneg_right hS'T hu₀pos.le
    linarith
  have hb0a0 : 0 ≤ b0 - a0 := by linarith
  have hstep1 : (C0 * r ^ (2 - α)) * Real.sqrt (S' / u₀ + 1) ≤
      (C0 * r ^ (2 - α)) * D :=
    mul_le_mul_of_nonneg_left hsqrt_le hCconst0
  have hstep2 : ((C0 * r ^ (2 - α)) * Real.sqrt (S' / u₀ + 1)) *
        Real.sqrt (b0 - a0) ≤
      ((C0 * r ^ (2 - α)) * D) * Real.sqrt (b0 - a0) :=
    mul_le_mul_of_nonneg_right hstep1 (Real.sqrt_nonneg _)
  calc kernelHSNorm (vlasovMeasure f 0)
          (timeIntegratedKernel (shellCutKernel α f Φ r) a0 b0)
      ≤ (C0 * r ^ (2 - α)) * Real.sqrt (S' / u₀ + 1) * Real.sqrt (b0 - a0) :=
          hmain.2
    _ = ((C0 * r ^ (2 - α)) * Real.sqrt (S' / u₀ + 1)) *
          Real.sqrt (b0 - a0) := by ring
    _ ≤ ((C0 * r ^ (2 - α)) * D) * Real.sqrt (b0 - a0) := hstep2
    _ = (C0 * D) * Real.sqrt (b0 - a0) * r ^ (2 - α) := by ring

end RieszChaos.ProofsB
