module

public import RieszChaos.ProofsB.CovarianceModulus.TwoEndpointShell
public import RieszChaos.ProofsB.PulledBackJointIntegrable

/-!
# Two-endpoint primitive bound for the linearised generator (assembly)

This module assembles the dyadic-shell and far/centring bounds of
`TwoEndpointShell` into the kernel-level primitive bound
`pulledBackKernel_timeIntegrated_uniform2`, and converts it (via the
kernel-to-operator bridge of `TimeIntegralKernel`) into the ordered
operator-level primitive bound `primitive_Tfam_HS_uniform_ordered`.
-/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped InnerProduct InnerProductSpace ENNReal NNReal

namespace RieszChaos.ProofsB

open RieszChaos RieszChaos.Proofs

variable {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}

/-- Uniform two-endpoint dyadic-shell estimate. -/
theorem dyadicShellKernel_timeIntegral_uniform2
    (hbase : BaseProfile α T f) (hframe : IsVlasovFrame α T f Φ)
    (hα : IsRieszExponent α) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a0 ∈ profileTimeInterval T,
      ∀ b0 ∈ profileTimeInterval T, a0 ≤ b0 → ∀ j : ℕ,
        IsHilbertSchmidtKernel (vlasovMeasure f 0)
            (timeIntegratedKernel (dyadicShellKernel α f Φ j) a0 b0) ∧
          kernelHSNorm (vlasovMeasure f 0)
              (timeIntegratedKernel (dyadicShellKernel α f Φ j) a0 b0) ≤
            C * Real.sqrt (b0 - a0) * (2 : ℝ) ^ (-(j : ℝ) * (2 - α)) := by
  obtain ⟨C, hC0, hC⟩ := shellCutKernel_timeIntegral_uniform2 (f := f) (T := T)
    (Φ := Φ) hbase hframe hα
  refine ⟨C, hC0, fun a0 ha0 b0 hb0 hab j => ?_⟩
  have hr0 : (0 : ℝ) < (2 : ℝ) ^ (-(j : ℝ)) := two_rpow_neg_pos j
  have hr1 : (2 : ℝ) ^ (-(j : ℝ)) ≤ 1 := two_rpow_neg_le_one j
  have h := hC a0 ha0 b0 hb0 hab _ hr0 hr1
  have hpow : ((2 : ℝ) ^ (-(j : ℝ))) ^ (2 - α) =
      (2 : ℝ) ^ (-(j : ℝ) * (2 - α)) := by
    rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
  rw [hpow] at h
  simpa [dyadicShellKernel] using h

/-- Two-endpoint bound for the far-field plus centring kernel. -/
theorem farCentring_timeIntegratedKernel_bound2
    (hbase : BaseProfile α T f) (hα : IsRieszExponent α)
    (hframe : IsVlasovFrame α T f Φ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a0 ∈ profileTimeInterval T,
      ∀ b0 ∈ profileTimeInterval T, a0 ≤ b0 →
        IsHilbertSchmidtKernel (vlasovMeasure f 0)
            (timeIntegratedKernel
              (fun r z z' => farCutKernel α f Φ r z z' +
                centringPulledBackKernel α f Φ r z z') a0 b0) ∧
          kernelHSNorm (vlasovMeasure f 0)
              (timeIntegratedKernel
                (fun r z z' => farCutKernel α f Φ r z z' +
                  centringPulledBackKernel α f Φ r z z') a0 b0) ≤
            C * (b0 - a0) := by
  obtain ⟨B, hB0, hB⟩ := pr_score_bound hbase.toC2
  obtain ⟨E, hE0, hE⟩ := pr_field_bounded hbase.toC2
  have hprob : IsProbabilityMeasure (vlasovMeasure f 0) :=
    isProbabilityMeasure_vlasovMeasure_zero hbase
  let C : ℝ := B + B * E
  have hC0 : 0 ≤ C := add_nonneg hB0 (mul_nonneg hB0 hE0)
  let F : ℝ → Phase → Phase → ℝ := fun r z z' =>
    farCutKernel α f Φ r z z' + centringPulledBackKernel α f Φ r z z'
  refine ⟨C, hC0, fun a0 ha0 b0 hb0 hab => ?_⟩
  have hT1 : (T + 1) ∈ profileTimeInterval T :=
    ⟨by linarith [hbase.hT], le_rfl⟩
  have hle : (volume.restrict (Set.uIoc a0 b0)).prod
        ((vlasovMeasure f 0).prod (vlasovMeasure f 0)) ≤
      (volume.restrict (Set.Ioc 0 (T + 1))).prod
        ((vlasovMeasure f 0).prod (vlasovMeasure f 0)) := by
    refine Measure.prod_mono (Measure.restrict_mono ?_ le_rfl) le_rfl
    intro x hx
    rw [Set.uIoc_of_le hab] at hx
    exact ⟨by linarith [ha0.1, hx.1], hx.2.trans hb0.2⟩
  have hfar := (aeStronglyMeasurable_farCutKernel (f := f) (T := T) (α := α)
    hbase hα hframe (s := T + 1) hT1).mono_measure hle
  have hcent := (aeStronglyMeasurable_centringPulledBackKernel (f := f) (T := T)
    (α := α) hbase hα hframe (s := T + 1) hT1).mono_measure hle
  have hF : AEStronglyMeasurable
      (fun q : ℝ × (Phase × Phase) => F q.1 q.2.1 q.2.2)
      ((volume.restrict (Set.uIoc a0 b0)).prod
        ((vlasovMeasure f 0).prod (vlasovMeasure f 0))) := by
    refine (hfar.add hcent).congr (Eventually.of_forall fun q => ?_)
    simp only [Pi.add_apply, F]
  have hInt := aeStronglyMeasurable_intervalIntegral (f := f) hab hF
  have hmeas : AEStronglyMeasurable
      (Function.uncurry (timeIntegratedKernel F a0 b0))
      ((vlasovMeasure f 0).prod (vlasovMeasure f 0)) := by
    have hEq : Function.uncurry (timeIntegratedKernel F a0 b0) =
        fun p : Phase × Phase => ∫ r in a0..b0, F r p.1 p.2 := by
      funext p
      rfl
    rw [hEq]
    exact hInt
  have hbound : ∀ z z' : Phase,
      |timeIntegratedKernel F a0 b0 z z'| ≤ C * (b0 - a0) := by
    intro z z'
    unfold timeIntegratedKernel
    have hnorm : ‖∫ r in a0..b0, F r z z'‖ ≤ C * |b0 - a0| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const ?_
      intro r hr
      rw [Set.uIoc_of_le hab] at hr
      have hrprof : r ∈ profileTimeInterval T :=
        ⟨le_trans ha0.1 (le_of_lt hr.1), hr.2.trans hb0.2⟩
      have hfar' := abs_farCutKernel_le (f := f) (Φ := Φ) hα z z'
        (r := r) hB0 (hB r hrprof)
      have hcent' := abs_centringPulledBackKernel_le (f := f) (α := α)
        (Φ := Φ) (r := r) z z' hB0 (hB r hrprof) (hE r hrprof)
      have hFle : |F r z z'| ≤ C := by
        calc |farCutKernel α f Φ r z z' + centringPulledBackKernel α f Φ r z z'|
            ≤ |farCutKernel α f Φ r z z'| +
                |centringPulledBackKernel α f Φ r z z'| := abs_add_le _ _
          _ ≤ B + B * E := add_le_add hfar' hcent'
      simpa [Real.norm_eq_abs, F] using hFle
    rw [abs_of_nonneg (sub_nonneg.mpr hab)] at hnorm
    simpa [Real.norm_eq_abs] using hnorm
  have hK : IsHilbertSchmidtKernel (vlasovMeasure f 0)
      (timeIntegratedKernel F a0 b0) :=
    isHilbertSchmidtKernel_of_ae_abs_le hmeas hbound
  refine ⟨hK, ?_⟩
  exact kernelHSNorm_le_of_abs_le
    (mul_nonneg hC0 (sub_nonneg.mpr hab)) hK hbound


/-- `∫_{a0}^{b0} g = ∫_0^{b0} g - ∫_0^{a0} g` for `g` integrable on `(0,b0]`,
with `0 ≤ a0 ≤ b0`. -/
lemma intervalIntegral_sub_of_integrable {g : ℝ → ℝ} {a0 b0 : ℝ}
    (ha0 : 0 ≤ a0) (hab : a0 ≤ b0)
    (hg : Integrable g (volume.restrict (Set.uIoc 0 b0))) :
    ∫ r in a0..b0, g r = (∫ r in (0 : ℝ)..b0, g r) - ∫ r in (0 : ℝ)..a0, g r := by
  have hb0 : 0 ≤ b0 := le_trans ha0 hab
  have h0b : IntervalIntegrable g volume 0 b0 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hb0]
    simpa [IntegrableOn, Set.uIoc_of_le hb0] using hg
  have hsub1 : Set.uIcc (0 : ℝ) a0 ⊆ Set.uIcc (0 : ℝ) b0 := by
    rw [Set.uIcc_of_le ha0, Set.uIcc_of_le hb0]
    intro x hx
    exact ⟨hx.1, hx.2.trans hab⟩
  have hsub2 : Set.uIcc a0 b0 ⊆ Set.uIcc (0 : ℝ) b0 := by
    rw [Set.uIcc_of_le hab, Set.uIcc_of_le hb0]
    intro x hx
    exact ⟨le_trans ha0 hx.1, hx.2⟩
  have h1 : IntervalIntegrable g volume 0 a0 := h0b.mono_set hsub1
  have h2 : IntervalIntegrable g volume a0 b0 := h0b.mono_set hsub2
  have hadd := intervalIntegral.integral_add_adjacent_intervals h1 h2
  linarith

/-- Interval integrability on `[a,b]` from integrability against
`volume.restrict (uIoc a b)`. -/
lemma intervalIntegrable_of_integrable_uIoc {g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hg : Integrable g (volume.restrict (Set.uIoc a b))) :
    IntervalIntegrable g volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  simpa [IntegrableOn, Set.uIoc_of_le hab] using hg

/-- The main kernel-level two-endpoint primitive bound: the time-integrated
pulled-back linearised kernel over `[a0, b0] ⊆ [0, T+1]` is Hilbert--Schmidt
with norm at most `C √(b0 - a0)`. -/
theorem pulledBackKernel_timeIntegrated_uniform2
    (hbase : BaseProfile α T f) (hframe : IsVlasovFrame α T f Φ)
    (hα : IsRieszExponent α) (hα2 : α < 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a0 ∈ profileTimeInterval T,
      ∀ b0 ∈ profileTimeInterval T, a0 ≤ b0 →
        IsHilbertSchmidtKernel (vlasovMeasure f 0)
            (timeIntegratedKernel (pulledBackKernel α f Φ) a0 b0) ∧
          kernelHSNorm (vlasovMeasure f 0)
              (timeIntegratedKernel (pulledBackKernel α f Φ) a0 b0) ≤
            C * Real.sqrt (b0 - a0) := by
  obtain ⟨Csh, hCsh0, hCsh⟩ := dyadicShellKernel_timeIntegral_uniform2
    (f := f) (T := T) (Φ := Φ) hbase hframe hα
  obtain ⟨Cfar, hCfar0, hCfar⟩ := farCentring_timeIntegratedKernel_bound2
    (f := f) (T := T) (Φ := Φ) hbase hα hframe
  have hprob : IsProbabilityMeasure (vlasovMeasure f 0) :=
    isProbabilityMeasure_vlasovMeasure_zero hbase
  let μ : Measure Phase := vlasovMeasure f 0
  let μp : Measure (Phase × Phase) := μ.prod μ
  let d : ℝ := 2 - α
  have hd : 0 < d := by dsimp [d]; linarith
  let q : ℝ := dyadicGeomRatio d
  have hq0 : 0 ≤ q := dyadicGeomRatio_nonneg d
  have hq1 : q < 1 := dyadicGeomRatio_lt_one hd
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  have hinv0 : 0 ≤ (1 - q)⁻¹ := inv_nonneg.mpr h1q.le
  let C : ℝ := Cfar * Real.sqrt (T + 1) + Csh * (1 - q)⁻¹
  have hC0 : 0 ≤ C := by
    have h1 : 0 ≤ Real.sqrt (T + 1) := Real.sqrt_nonneg _
    positivity
  refine ⟨C, hC0, fun a0 ha0 b0 hb0 hab => ?_⟩
  have h0 : (0 : ℝ) ∈ profileTimeInterval T :=
    ⟨le_rfl, by linarith [hbase.hT]⟩
  let K : ℝ → Phase → Phase → ℝ := pulledBackKernel α f Φ
  let P : ℕ → ℝ → Phase → Phase → ℝ := fun N r z z' =>
    m12FarKernel α f Φ r z z' +
      ∑ j ∈ Finset.range N, m12ShellKernel α f Φ j r z z'
  let Kn : ℕ → Phase → Phase → ℝ := fun N z z' =>
    timeIntegratedKernel (m12FarKernel α f Φ) a0 b0 z z' +
      ∑ j ∈ Finset.range N,
        timeIntegratedKernel (m12ShellKernel α f Φ j) a0 b0 z z'
  -- bounds for the far term
  have hF0 : (fun r z z' => farCutKernel α f Φ r z z' +
      centringPulledBackKernel α f Φ r z z') = m12FarKernel α f Φ :=
    (m12FarKernel_eq_farCentring (α := α) (f := f) (Φ := Φ)).symm
  have hfar := hCfar a0 ha0 b0 hb0 hab
  rw [hF0] at hfar
  -- bounds for the shells
  have hshell : ∀ j : ℕ,
      IsHilbertSchmidtKernel μ (timeIntegratedKernel (m12ShellKernel α f Φ j) a0 b0) ∧
        kernelHSNorm μ (timeIntegratedKernel (m12ShellKernel α f Φ j) a0 b0) ≤
          Csh * Real.sqrt (b0 - a0) * q ^ j := by
    intro j
    have h := hCsh a0 ha0 b0 hb0 hab j
    rw [m12ShellKernel_eq_dyadicShellKernel (α := α) (f := f) (Φ := Φ) j]
    rw [dyadic_exponent_eq_pow α j] at h
    have hq : (2 : ℝ) ^ (-(2 - α)) = q := by
      dsimp [q, d, dyadicGeomRatio]
    rw [hq] at h
    simpa [μ] using h
  -- uniform norm bound for `Kn N`
  have hKn : ∀ N : ℕ, IsHilbertSchmidtKernel μ (Kn N) ∧
      kernelHSNorm μ (Kn N) ≤ C * Real.sqrt (b0 - a0) := by
    intro N
    have hsumK : IsHilbertSchmidtKernel μ
        (fun z z' => ∑ j ∈ Finset.range N,
          timeIntegratedKernel (m12ShellKernel α f Φ j) a0 b0 z z') :=
      isHilbertSchmidtKernel_finset_sum (μ := μ) (Finset.range N)
        (fun j z z' => timeIntegratedKernel (m12ShellKernel α f Φ j) a0 b0 z z')
        (fun j _ => (hshell j).1)
    have hsumNorm : kernelHSNorm μ
        (fun z z' => ∑ j ∈ Finset.range N,
          timeIntegratedKernel (m12ShellKernel α f Φ j) a0 b0 z z') ≤
        Csh * Real.sqrt (b0 - a0) * (1 - q)⁻¹ := by
      calc kernelHSNorm μ
            (fun z z' => ∑ j ∈ Finset.range N,
              timeIntegratedKernel (m12ShellKernel α f Φ j) a0 b0 z z')
          ≤ ∑ j ∈ Finset.range N,
              kernelHSNorm μ (timeIntegratedKernel (m12ShellKernel α f Φ j) a0 b0) :=
            kernelHSNorm_finset_sum_le (μ := μ) (Finset.range N)
              (fun j z z' => timeIntegratedKernel (m12ShellKernel α f Φ j) a0 b0 z z')
              (fun j _ => (hshell j).1)
        _ ≤ ∑ j ∈ Finset.range N, (Csh * Real.sqrt (b0 - a0) * q ^ j) := by
            refine Finset.sum_le_sum fun j hj => ?_
            exact (hshell j).2
        _ = Csh * Real.sqrt (b0 - a0) * ∑ j ∈ Finset.range N, q ^ j := by
            rw [Finset.mul_sum]
        _ ≤ Csh * Real.sqrt (b0 - a0) * (1 - q)⁻¹ := by
            refine mul_le_mul_of_nonneg_left
              (sum_range_dyadicGeomRatio_pow_le hd N) ?_
            have h1 : 0 ≤ Real.sqrt (b0 - a0) := Real.sqrt_nonneg _
            positivity
    have haddK := kernelHSNorm_add_le (μ := μ) hfar.1 hsumK
    have hKnEq : Kn N = fun z z' =>
        timeIntegratedKernel (m12FarKernel α f Φ) a0 b0 z z' +
          ∑ j ∈ Finset.range N,
            timeIntegratedKernel (m12ShellKernel α f Φ j) a0 b0 z z' := rfl
    refine ⟨?_, ?_⟩
    · rw [hKnEq]; exact haddK.1
    · rw [hKnEq]
      refine haddK.2.trans ?_
      have hs_le : b0 - a0 ≤ Real.sqrt (T + 1) * Real.sqrt (b0 - a0) := by
        have hb0a0 : 0 ≤ b0 - a0 := sub_nonneg.mpr hab
        have hleT : b0 - a0 ≤ T + 1 := by
          have := hb0.2
          linarith [ha0.1]
        have hsq : (b0 - a0) ^ 2 ≤ (T + 1) * (b0 - a0) := by
          nlinarith
        have hsqrt := Real.sqrt_le_sqrt hsq
        rwa [Real.sqrt_sq hb0a0, Real.sqrt_mul (by linarith [hbase.hT])] at hsqrt
      have hfarNorm : kernelHSNorm μ (timeIntegratedKernel (m12FarKernel α f Φ) a0 b0) ≤
          Cfar * Real.sqrt (T + 1) * Real.sqrt (b0 - a0) := by
        calc kernelHSNorm μ (timeIntegratedKernel (m12FarKernel α f Φ) a0 b0)
            ≤ Cfar * (b0 - a0) := hfar.2
          _ ≤ Cfar * (Real.sqrt (T + 1) * Real.sqrt (b0 - a0)) :=
              mul_le_mul_of_nonneg_left hs_le hCfar0
          _ = Cfar * Real.sqrt (T + 1) * Real.sqrt (b0 - a0) := by ring
      calc kernelHSNorm μ (timeIntegratedKernel (m12FarKernel α f Φ) a0 b0) +
            kernelHSNorm μ (fun z z' => ∑ j ∈ Finset.range N,
              timeIntegratedKernel (m12ShellKernel α f Φ j) a0 b0 z z')
          ≤ Cfar * Real.sqrt (T + 1) * Real.sqrt (b0 - a0) +
              Csh * Real.sqrt (b0 - a0) * (1 - q)⁻¹ :=
            add_le_add hfarNorm hsumNorm
        _ = C * Real.sqrt (b0 - a0) := by
            dsimp [C]
            ring
  -- a.e. convergence of `Kn N` to the full kernel
  have hconv : ∀ᵐ p ∂μp,
      Tendsto (fun N : ℕ => Kn N p.1 p.2) atTop
        (𝓝 (timeIntegratedKernel K a0 b0 p.1 p.2)) := by
    have hconv_b := m12_hconv (f := f) (T := T) (α := α) hbase hα hframe h0 hb0 hb0.1
    have hconv_a := m12_hconv (f := f) (T := T) (α := α) hbase hα hframe h0 ha0 ha0.1
    have hslice_b := m12_all_slice_integrable_ae (f := f) (T := T) (α := α)
      hbase hα hframe h0 hb0 hb0.1
    filter_upwards [hconv_b, hconv_a, hslice_b] with p hpb hpa hslice
    obtain ⟨hpull, _hraw, _hfield, hshellI0, hfarI0⟩ := hslice
    have hmono : volume.restrict (Set.uIoc a0 b0) ≤
        volume.restrict (Set.uIoc 0 b0) := by
      refine Measure.restrict_mono ?_ le_rfl
      intro x hx
      rw [Set.uIoc_of_le hab] at hx
      rw [Set.uIoc_of_le hb0.1]
      exact ⟨by linarith [ha0.1, hx.1], hx.2⟩
    have hrestrict : ∀ {g : ℝ → ℝ},
        Integrable g (volume.restrict (Set.uIoc 0 b0)) →
        Integrable g (volume.restrict (Set.uIoc a0 b0)) :=
      fun hg => hg.mono_measure hmono
    have hlin : ∀ N : ℕ,
        timeIntegratedKernel (P N) a0 b0 p.1 p.2 = Kn N p.1 p.2 := by
      intro N
      have hfarI : IntervalIntegrable
          (fun r : ℝ => m12FarKernel α f Φ r p.1 p.2) volume a0 b0 :=
        intervalIntegrable_of_integrable_uIoc hab (hrestrict hfarI0)
      have hshI : ∀ j ∈ Finset.range N, IntervalIntegrable
          (fun r : ℝ => m12ShellKernel α f Φ j r p.1 p.2) volume a0 b0 :=
        fun j _ => intervalIntegrable_of_integrable_uIoc hab (hrestrict (hshellI0 j))
      have hsumI : IntervalIntegrable
          (fun r : ℝ => ∑ j ∈ Finset.range N,
            m12ShellKernel α f Φ j r p.1 p.2) volume a0 b0 := by
        have h := IntervalIntegrable.sum (Finset.range N) hshI
        have hfun : (∑ j ∈ Finset.range N,
            (fun r : ℝ => m12ShellKernel α f Φ j r p.1 p.2)) =
            fun r : ℝ => ∑ j ∈ Finset.range N,
              m12ShellKernel α f Φ j r p.1 p.2 := by
          funext r
          simp [Finset.sum_apply]
        rw [← hfun]
        exact h
      have h1 := intervalIntegral.integral_add hfarI hsumI
      have h2 := intervalIntegral.integral_finsetSum hshI
      simp only [timeIntegratedKernel, P, Kn]
      rw [h1, h2]
    have hstep : ∀ N : ℕ,
        Kn N p.1 p.2 = timeIntegratedKernel (P N) 0 b0 p.1 p.2 -
          timeIntegratedKernel (P N) 0 a0 p.1 p.2 := by
      intro N
      rw [← hlin N]
      have hfarI : IntervalIntegrable
          (fun r : ℝ => m12FarKernel α f Φ r p.1 p.2) volume 0 b0 :=
        intervalIntegrable_of_integrable_uIoc hb0.1 hfarI0
      have hshI : ∀ j ∈ Finset.range N, IntervalIntegrable
          (fun r : ℝ => m12ShellKernel α f Φ j r p.1 p.2) volume 0 b0 :=
        fun j _ => intervalIntegrable_of_integrable_uIoc hb0.1 (hshellI0 j)
      have hsumI : IntervalIntegrable
          (fun r : ℝ => ∑ j ∈ Finset.range N,
            m12ShellKernel α f Φ j r p.1 p.2) volume 0 b0 := by
        have h := IntervalIntegrable.sum (Finset.range N) hshI
        have hfun : (∑ j ∈ Finset.range N,
            (fun r : ℝ => m12ShellKernel α f Φ j r p.1 p.2)) =
            fun r : ℝ => ∑ j ∈ Finset.range N,
              m12ShellKernel α f Φ j r p.1 p.2 := by
          funext r
          simp [Finset.sum_apply]
        rw [← hfun]
        exact h
      have hPI : Integrable (fun r : ℝ => P N r p.1 p.2)
          (volume.restrict (Set.uIoc 0 b0)) := by
        have hfun : (fun r : ℝ => P N r p.1 p.2) =
            fun r : ℝ => m12FarKernel α f Φ r p.1 p.2 +
              ∑ j ∈ Finset.range N, m12ShellKernel α f Φ j r p.1 p.2 := rfl
        rw [hfun]
        have hsumInt : Integrable
            (fun r : ℝ => ∑ j ∈ Finset.range N,
              m12ShellKernel α f Φ j r p.1 p.2)
            (volume.restrict (Set.uIoc 0 b0)) := by
          have h := integrable_finsetSum (μ := volume.restrict (Set.uIoc 0 b0))
            (Finset.range N) (f := fun j r => m12ShellKernel α f Φ j r p.1 p.2)
            (fun j _ => hshellI0 j)
          exact h
        exact hfarI0.add hsumInt
      exact intervalIntegral_sub_of_integrable ha0.1 hab hPI
    have hdiffK : timeIntegratedKernel K a0 b0 p.1 p.2 =
        timeIntegratedKernel K 0 b0 p.1 p.2 -
          timeIntegratedKernel K 0 a0 p.1 p.2 :=
      intervalIntegral_sub_of_integrable ha0.1 hab hpull
    rw [hdiffK]
    have hlim := hpb.sub hpa
    refine hlim.congr' (Eventually.of_forall fun N => ?_)
    exact (hstep N).symm
  have hK := isHilbertSchmidtKernel_of_ae_tendsto (μ := μ)
    (K := timeIntegratedKernel K a0 b0) (Kn := Kn)
    (B := C * Real.sqrt (b0 - a0))
    (mul_nonneg hC0 (Real.sqrt_nonneg _))
    (fun N => (hKn N).1) (fun N => (hKn N).2) hconv
  exact hK

/-- Ordered two-endpoint primitive bound for the linearised generator. -/
theorem primitive_Tfam_HS_uniform_ordered
    (hbase : BaseProfile α T f) (hα : IsRieszExponent α) (hα2 : α < 2)
    (D : LinearisedData α T f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a0 ∈ profileTimeInterval T,
      ∀ b0 ∈ profileTimeInterval T, a0 ≤ b0 →
        ∃ h : IsHilbertSchmidt (∫ r in a0..b0, D.Tfam r),
          hsNorm (∫ r in a0..b0, D.Tfam r) h ≤ C * Real.sqrt (b0 - a0) := by
  obtain ⟨C, hC0, hC⟩ := pulledBackKernel_timeIntegrated_uniform2
    (f := f) (T := T) (Φ := D.Φ) hbase D.frame hα hα2
  refine ⟨C, hC0, fun a0 ha0 b0 hb0 hab => ?_⟩
  obtain ⟨hK, hKnorm⟩ := hC a0 ha0 b0 hb0 hab
  have hrep : RepresentsIntegralOperator
      (timeIntegratedKernel (pulledBackKernel α f D.Φ) a0 b0)
      (∫ r in a0..b0, D.Tfam r) :=
    representsIntegralOperator_intervalIntegral_pulledBack
      (f := f) (T := T) (Φ := D.Φ) hbase hα D.frame
      D.T_continuous D.propagator.represents ha0 hb0 hab
      (fun f' g' => pulledBackKernel_jointIntegrable (f := f) (T := T)
        (Φ := D.Φ) hbase hα D.frame hab ha0 hb0 f' g') hK
  have hHS : IsHilbertSchmidt (∫ r in a0..b0, D.Tfam r) :=
    isHilbertSchmidt_of_representsIntegralOperator_proof hK hrep
  refine ⟨hHS, ?_⟩
  exact (hsNorm_le_kernelHSNorm_of_representsIntegralOperator hK hrep hHS).trans hKnorm

end RieszChaos.ProofsB
