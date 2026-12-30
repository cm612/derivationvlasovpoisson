module

public import RieszChaos.ProofsB.E3.RowComp

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
set_option linter.unnecessarySimpa false
set_option linter.style.haveILetI false

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology Interval InnerProduct InnerProductSpace ENNReal NNReal

namespace RieszChaos.ProofsB.SoftGrad

open RieszChaos RieszChaos.Proofs RieszChaos.ProofsB

variable {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}

lemma rowL2_continuousOn_of_joint {μ : Measure Phase} [IsProbabilityMeasure μ]
    {K : ℝ → Phase → Phase → ℝ} {a b : ℝ} (z : Phase)
    (hjoint : ContinuousOn (fun q : ℝ × Phase => K q.1 z q.2)
      (Set.Icc a b ×ˢ (Set.univ : Set Phase)))
    (hbound : ∃ CK, ∀ v ∈ Set.Icc a b, ∀ z z', |K v z z'| ≤ CK) :
    ContinuousOn (fun v => rowL2 μ (K v) z) (Set.Icc a b) := by
  obtain ⟨CK, hCK⟩ := hbound
  have hinner_cont : ContinuousOn (fun v => ∫ z' : Phase, (K v z z') ^ 2 ∂μ)
      (Set.Icc a b) := by
    refine continuousOn_of_dominated (μ := μ) (bound := fun _ => CK ^ 2) ?_ ?_ ?_ ?_
    · intro v hv
      have hslice : ContinuousOn (fun z' : Phase => K v z z') Set.univ := by
        have hmap : Set.MapsTo (fun z' : Phase => ((v, z') : ℝ × Phase)) Set.univ
            (Set.Icc a b ×ˢ (Set.univ : Set Phase)) := fun z' _ => ⟨hv, mem_univ z'⟩
        have hc := hjoint.comp
          ((continuous_const (y := v)).prodMk continuous_id).continuousOn hmap
        simpa [Function.comp_def] using hc
      have hc : Continuous (fun z' : Phase => K v z z') := continuousOn_univ.mp hslice
      exact (hc.pow 2).aestronglyMeasurable
    · intro v hv
      filter_upwards with z'
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hCK v hv z z') 2
    · exact integrable_const (CK ^ 2)
    · filter_upwards with z'
      have hmap : Set.MapsTo (fun v : ℝ => ((v, z') : ℝ × Phase)) (Set.Icc a b)
          (Set.Icc a b ×ˢ (Set.univ : Set Phase)) := fun v hv => ⟨hv, mem_univ z'⟩
      have hc := hjoint.comp
        ((continuous_id (X := ℝ)).prodMk (continuous_const (y := z'))).continuousOn hmap
      have hc' : ContinuousOn (fun v => K v z z') (Set.Icc a b) := by
        simpa [Function.comp_def] using hc
      exact hc'.pow 2
  have hsqrt := hinner_cont.sqrt
  simpa [rowL2] using hsqrt

lemma rowL2_timeIntegral_le_integral {μ : Measure Phase} [IsProbabilityMeasure μ]
    {K : ℝ → Phase → Phase → ℝ} {a b : ℝ} (hab : a ≤ b)
    (z : Phase)
    (hjoint : ContinuousOn (fun q : ℝ × Phase => K q.1 z q.2)
      (Set.Icc a b ×ˢ (Set.univ : Set Phase)))
    (hmeas : AEStronglyMeasurable (fun q : ℝ × Phase => K q.1 z q.2)
      ((volume.restrict (Set.uIoc a b)).prod μ))
    (hbound : ∃ CK, ∀ v ∈ Set.Icc a b, ∀ z z', |K v z z'| ≤ CK) :
    rowL2 μ (fun z z' => ∫ v in a..b, K v z z') z ≤
      ∫ v in a..b, rowL2 μ (K v) z := by
  obtain ⟨CK, hCK⟩ := hbound
  have hCK0 : 0 ≤ CK := le_trans (abs_nonneg _) (hCK a (by constructor <;> linarith) z z)
  set ν : Measure ℝ := volume.restrict (Set.uIoc a b) with hνdef
  have hvolfin : volume (Set.uIoc a b) ≠ ⊤ := by
    rw [Set.uIoc_of_le hab, Real.volume_Ioc]; simp
  have hfin : IsFiniteMeasure ν := by rw [hνdef]; exact isFiniteMeasure_restrict.2 hvolfin
  haveI := hfin
  have hae_mem : ∀ᵐ p ∂(ν.prod μ), p.1 ∈ Set.uIoc a b := by
    have hs : MeasurableSet {p : ℝ × Phase | p.1 ∈ Set.uIoc a b} :=
      measurableSet_uIoc.preimage measurable_fst
    exact (Measure.ae_prod_mem_iff_ae_ae_mem hs).2
      ((ae_restrict_mem measurableSet_uIoc).mono fun x hx => ae_of_all _ fun y => hx)
  let F : Phase → ℝ := fun z' => ∫ v : ℝ, K v z z' ∂ν
  have hinner : ∀ z' : Phase, F z' = ∫ v in a..b, K v z z' := by
    intro z'
    dsimp [F]
    rw [hνdef, Set.uIoc_of_le hab, ← intervalIntegral.integral_of_le hab]
  -- bound on F
  have hF_bound : ∀ z' : Phase, |F z'| ≤ CK * (b - a) := by
    intro z'
    have hcont_v : ContinuousOn (fun v => K v z z') (Set.Icc a b) := by
      have hmap : Set.MapsTo (fun v : ℝ => ((v, z') : ℝ × Phase)) (Set.Icc a b)
          (Set.Icc a b ×ˢ (Set.univ : Set Phase)) := fun v hv => ⟨hv, mem_univ z'⟩
      have hc := hjoint.comp
        ((continuous_id (X := ℝ)).prodMk (continuous_const (y := z'))).continuousOn hmap
      simpa [Function.comp_def] using hc
    have hnorm : ‖F z'‖ ≤ CK * |b - a| := by
      dsimp [F]
      have hrewrite_integral : (∫ v : ℝ, K v z z' ∂ν) = ∫ v in a..b, K v z z' := by
        rw [hνdef, Set.uIoc_of_le hab, ← intervalIntegral.integral_of_le hab]
      have hnorm_int : ‖∫ v in a..b, K v z z'‖ ≤ CK * |b - a| := by
        refine intervalIntegral.norm_integral_le_of_norm_le_const ?_
        intro v hv
        rw [Set.uIoc_of_le hab] at hv
        have hvI : v ∈ Set.Icc a b := ⟨le_of_lt hv.1, hv.2⟩
        rw [Real.norm_eq_abs]
        exact hCK v hvI z z'
      rw [hrewrite_integral]
      exact hnorm_int
    rw [Real.norm_eq_abs] at hnorm
    have hbma : |b - a| = b - a := abs_of_nonneg (sub_nonneg.mpr hab)
    rwa [hbma] at hnorm
  -- measurability of F
  have hF_meas : AEMeasurable F μ := by
    have hmeas_sw : AEStronglyMeasurable (fun q : Phase × ℝ => K q.2 z q.1) (μ.prod ν) := by
      have hmp := Measure.measurePreserving_swap (μ := μ) (ν := ν)
      have hcomp := hmeas.comp_measurePreserving hmp
      simpa [Function.comp_def, Prod.swap] using hcomp
    have hint_meas := hmeas_sw.integral_prod_right'
    refine hint_meas.aemeasurable.congr ?_
    exact Filter.Eventually.of_forall fun z' => by
      simp only [F]
  have hF2 : Integrable (fun z' : Phase => F z' ^ 2) μ := by
    refine Integrable.of_bound (hF_meas.pow_const 2).aestronglyMeasurable ((CK * (b - a)) ^ 2)
      (Filter.Eventually.of_forall fun z' => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hF_bound z') 2
  -- row continuity and integrability
  have hrow_cont : ContinuousOn (fun v => rowL2 μ (K v) z) (Set.Icc a b) :=
    rowL2_continuousOn_of_joint z hjoint ⟨CK, hCK⟩
  have hrow_int : IntervalIntegrable (fun v => rowL2 μ (K v) z) volume a b :=
    (by rwa [Set.uIcc_of_le hab] : ContinuousOn _ (Set.uIcc a b)).intervalIntegrable
  -- Fubini identity against any test φ
  have hdual : ∀ (φ : Phase → ℝ), AEMeasurable φ μ →
      Integrable (fun x : Phase => (φ x) ^ 2) μ →
      ∫ z' : Phase, F z' * φ z' ∂μ =
        ∫ v in a..b, (∫ z' : Phase, K v z z' * φ z' ∂μ) := by
    intro φ hφ_meas hφ2
    have hφ_abs : Integrable (fun x : Phase => |φ x|) μ := integrable_abs_of_sq hφ_meas hφ2
    have hFub : Integrable (fun q : ℝ × Phase => K q.1 z q.2 * φ q.2) (ν.prod μ) := by
      have hmaj : Integrable (fun p : ℝ × Phase => CK * |φ p.2|) (ν.prod μ) :=
        (integrable_const (CK : ℝ)).mul_prod hφ_abs
      have hφ_meas_prod : AEStronglyMeasurable (fun q : ℝ × Phase => φ q.2) (ν.prod μ) :=
        hφ_meas.aestronglyMeasurable.comp_quasiMeasurePreserving
          (Measure.quasiMeasurePreserving_snd (μ := ν) (ν := μ))
      have hmeas_prod : AEStronglyMeasurable (fun q : ℝ × Phase => K q.1 z q.2 * φ q.2) (ν.prod μ) :=
        hmeas.mul hφ_meas_prod
      refine Integrable.mono' hmaj hmeas_prod ?_
      filter_upwards [hae_mem] with p hp
      rw [Real.norm_eq_abs, abs_mul]
      have hpI : p.1 ∈ Set.Icc a b := by
        rw [Set.uIoc_of_le hab] at hp
        exact ⟨le_of_lt hp.1, hp.2⟩
      exact mul_le_mul_of_nonneg_right (hCK p.1 hpI z p.2) (abs_nonneg _)
    -- rewrite ∫ F φ = ∫ ν∫μ Kφ via swap
    have h1 : ∫ z' : Phase, F z' * φ z' ∂μ =
        ∫ q : ℝ × Phase, K q.1 z q.2 * φ q.2 ∂(ν.prod μ) := by
      have hprod_raw := integral_prod_symm
        (fun q : ℝ × Phase => K q.1 z q.2 * φ q.2) hFub
      have hprod' : ∫ q : ℝ × Phase, K q.1 z q.2 * φ q.2 ∂(ν.prod μ) =
          ∫ z' : Phase, ∫ v : ℝ, K v z z' * φ z' ∂ν ∂μ := by
        simpa only [Prod.fst, Prod.snd] using hprod_raw
      rw [hprod']
      refine integral_congr_ae (Filter.Eventually.of_forall fun z' => ?_)
      dsimp [F]
      rw [integral_mul_const (φ z') (fun v : ℝ => K v z z')]
    have h2 : ∫ q : ℝ × Phase, K q.1 z q.2 * φ q.2 ∂(ν.prod μ) =
        ∫ v in a..b, (∫ z' : Phase, K v z z' * φ z' ∂μ) := by
      have hprod := integral_prod
        (fun q : ℝ × Phase => K q.1 z q.2 * φ q.2) hFub
      rw [hprod, hνdef, Set.uIoc_of_le hab, ← intervalIntegral.integral_of_le hab]
    exact h1.trans h2
  -- Cauchy-Schwarz for each v
  have hCS_v : ∀ v ∈ Set.Icc a b,
      |∫ z' : Phase, K v z z' * F z' ∂μ| ≤
        rowL2 μ (K v) z * Real.sqrt (∫ z' : Phase, F z' ^ 2 ∂μ) := by
    intro v hv
    have hKv_meas : AEMeasurable (fun z' : Phase => K v z z') μ := by
      have hslice : ContinuousOn (fun z' : Phase => K v z z') Set.univ := by
        have hmap : Set.MapsTo (fun z' : Phase => ((v, z') : ℝ × Phase)) Set.univ
            (Set.Icc a b ×ˢ (Set.univ : Set Phase)) := fun z' _ => ⟨hv, mem_univ z'⟩
        have hc := hjoint.comp
          ((continuous_const (y := v)).prodMk continuous_id).continuousOn hmap
        simpa [Function.comp_def] using hc
      exact (continuousOn_univ.mp hslice).measurable.aemeasurable
    have hKv2 : Integrable (fun z' : Phase => (K v z z') ^ 2) μ := by
      have hslice : Continuous (fun z' : Phase => K v z z') := by
        have hslice' : ContinuousOn (fun z' : Phase => K v z z') Set.univ := by
          have hmap : Set.MapsTo (fun z' : Phase => ((v, z') : ℝ × Phase)) Set.univ
              (Set.Icc a b ×ˢ (Set.univ : Set Phase)) := fun z' _ => ⟨hv, mem_univ z'⟩
          have hc := hjoint.comp
            ((continuous_const (y := v)).prodMk continuous_id).continuousOn hmap
          simpa [Function.comp_def] using hc
        exact continuousOn_univ.mp hslice'
      refine Integrable.of_bound (hslice.pow 2).aestronglyMeasurable (CK ^ 2)
        (Filter.Eventually.of_forall fun z' => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hCK v hv z z') 2
    have hcs := real_abs_integral_mul_le (μ := μ) hKv_meas hF_meas hKv2 hF2
    have hrow_eq : rowL2 μ (K v) z = Real.sqrt (∫ z' : Phase, (K v z z') ^ 2 ∂μ) := rfl
    rw [hrow_eq]
    exact hcs
  -- apply dual identity with φ=F
  have hself : ∫ z' : Phase, F z' ^ 2 ∂μ =
      ∫ v in a..b, (∫ z' : Phase, K v z z' * F z' ∂μ) := by
    have hF2int := hdual F hF_meas hF2
    have hsq : (fun z' : Phase => F z' ^ 2) = fun z' => F z' * F z' := by
      funext z'; rw [sq]
    rw [hsq]
    exact hF2int
  have hinner_bound : ∀ v ∈ Set.Icc a b,
      ∫ z' : Phase, K v z z' * F z' ∂μ ≤
        rowL2 μ (K v) z * Real.sqrt (∫ z' : Phase, F z' ^ 2 ∂μ) := by
    intro v hv
    exact le_trans (le_abs_self _) (hCS_v v hv)
  have hint_le : ∫ v in a..b, (∫ z' : Phase, K v z z' * F z' ∂μ) ≤
      ∫ v in a..b, rowL2 μ (K v) z * Real.sqrt (∫ z' : Phase, F z' ^ 2 ∂μ) := by
    have hint1 : IntervalIntegrable (fun v => ∫ z' : Phase, K v z z' * F z' ∂μ) volume a b := by
      have hcont : ContinuousOn (fun v => ∫ z' : Phase, K v z z' * F z' ∂μ) (Set.Icc a b) := by
        refine continuousOn_of_dominated (μ := μ) (bound := fun z' => CK * |F z'|) ?_ ?_ ?_ ?_
        · intro v hv
          have hslice : Continuous (fun z' : Phase => K v z z') := by
            have hslice' : ContinuousOn (fun z' : Phase => K v z z') Set.univ := by
              have hmap : Set.MapsTo (fun z' : Phase => ((v, z') : ℝ × Phase)) Set.univ
                  (Set.Icc a b ×ˢ (Set.univ : Set Phase)) := fun z' _ => ⟨hv, mem_univ z'⟩
              have hc := hjoint.comp
                ((continuous_const (y := v)).prodMk continuous_id).continuousOn hmap
              simpa [Function.comp_def] using hc
            exact continuousOn_univ.mp hslice'
          exact (hslice.aestronglyMeasurable.mul hF_meas.aestronglyMeasurable)
        · intro v hv
          filter_upwards with z'
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul_of_nonneg_right (hCK v hv z z') (abs_nonneg _)
        · exact (integrable_abs_of_sq hF_meas hF2).const_mul CK
        · filter_upwards with z'
          have hmap : Set.MapsTo (fun v : ℝ => ((v, z') : ℝ × Phase)) (Set.Icc a b)
              (Set.Icc a b ×ˢ (Set.univ : Set Phase)) := fun v hv => ⟨hv, mem_univ z'⟩
          have hc := hjoint.comp
            ((continuous_id (X := ℝ)).prodMk (continuous_const (y := z'))).continuousOn hmap
          have hc' : ContinuousOn (fun v => K v z z') (Set.Icc a b) := by
            simpa [Function.comp_def] using hc
          exact hc'.mul continuousOn_const
      have hcont_u : ContinuousOn (fun v => ∫ z' : Phase, K v z z' * F z' ∂μ)
          (Set.uIcc a b) := by
        rwa [Set.uIcc_of_le hab]
      exact hcont_u.intervalIntegrable
    have hint2 : IntervalIntegrable
        (fun v => rowL2 μ (K v) z * Real.sqrt (∫ z' : Phase, F z' ^ 2 ∂μ)) volume a b :=
      hrow_int.mul_const _
    exact intervalIntegral.integral_mono_on hab hint1 hint2 hinner_bound
  -- conclude
  have hself_le : ∫ z' : Phase, F z' ^ 2 ∂μ ≤
      (∫ v in a..b, rowL2 μ (K v) z) * Real.sqrt (∫ z' : Phase, F z' ^ 2 ∂μ) := by
    calc ∫ z' : Phase, F z' ^ 2 ∂μ
        = ∫ v in a..b, (∫ z' : Phase, K v z z' * F z' ∂μ) := hself
      _ ≤ ∫ v in a..b, rowL2 μ (K v) z * Real.sqrt (∫ z' : Phase, F z' ^ 2 ∂μ) := hint_le
      _ = (∫ v in a..b, rowL2 μ (K v) z) * Real.sqrt (∫ z' : Phase, F z' ^ 2 ∂μ) := by
          rw [intervalIntegral.integral_mul_const]
  set S := Real.sqrt (∫ z' : Phase, F z' ^ 2 ∂μ) with hSdef
  have hS0 : 0 ≤ S := Real.sqrt_nonneg _
  have hSsq : S ^ 2 = ∫ z' : Phase, F z' ^ 2 ∂μ :=
    Real.sq_sqrt (integral_nonneg fun z' => sq_nonneg _)
  have hbound_le : S ≤ ∫ v in a..b, rowL2 μ (K v) z := by
    rcases hS0.eq_or_lt with hzero | hpos
    · have h2 : 0 ≤ ∫ v in a..b, rowL2 μ (K v) z :=
        intervalIntegral.integral_nonneg hab (fun v _ => Real.sqrt_nonneg _)
      linarith
    · have hstep : S ^ 2 ≤ S * (∫ v in a..b, rowL2 μ (K v) z) := by
        rw [hSsq]
        calc ∫ z' : Phase, F z' ^ 2 ∂μ
            ≤ (∫ v in a..b, rowL2 μ (K v) z) * S := hself_le
          _ = S * (∫ v in a..b, rowL2 μ (K v) z) := by ring
      have hstep' : S * S ≤ S * (∫ v in a..b, rowL2 μ (K v) z) := by
        calc S * S = S ^ 2 := by ring
          _ ≤ S * (∫ v in a..b, rowL2 μ (K v) z) := hstep
      exact le_of_mul_le_mul_left hstep' hpos
  calc rowL2 μ (fun z z' => ∫ v in a..b, K v z z') z
      = Real.sqrt (∫ z' : Phase, (∫ v in a..b, K v z z') ^ 2 ∂μ) := rfl
    _ = Real.sqrt (∫ z' : Phase, (F z') ^ 2 ∂μ) := by
        congr 1
        refine integral_congr_ae (Filter.Eventually.of_forall fun z' => ?_)
        simp only []
        rw [← hinner z']
    _ = S := rfl
    _ ≤ ∫ v in a..b, rowL2 μ (K v) z := hbound_le

end RieszChaos.ProofsB.SoftGrad
