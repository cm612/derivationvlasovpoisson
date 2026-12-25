module

public import RieszChaos.ProofsB.E3.SoftGradA
public import RieszChaos.ProofsB.SoftCrossBound
public import RieszChaos.ProofsB.SoftShortInterval
public import RieszChaos.ProofsB.M2L2Minkowski
public import RieszChaos.ProofsB.ECM1Pbound
public import RieszChaos.ProofsB.ECM1GradAll
public import RieszChaos.ProofsB.ShellTime
public import RieszChaos.Proofs.BeKernel
public import RieszChaos.Proofs.BeApplyKer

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
lemma lintegral_finset_sum_eq {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {ι : Type*} (s : Finset ι) {g : ι → X → ℝ≥0∞}
    (hg : ∀ i ∈ s, Measurable (g i)) :
    ∫⁻ x, (∑ i ∈ s, g i x) ∂μ = ∑ i ∈ s, ∫⁻ x, g i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      have hga : Measurable (g a) := hg a (Finset.mem_insert_self a s)
      have hgs : ∀ i ∈ s, Measurable (g i) :=
        fun i hi => hg i (Finset.mem_insert_of_mem hi)
      have hsumfun : (fun x => ∑ i ∈ insert a s, g i x) =
          fun x => g a x + ∑ i ∈ s, g i x := by
        funext x
        rw [Finset.sum_insert ha]
      rw [hsumfun, lintegral_add_left hga, ih hgs]
      rw [Finset.sum_insert ha]

lemma ofReal_finset_sum_eq {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) :
    ENNReal.ofReal (∑ i ∈ s, f i) = ∑ i ∈ s, ENNReal.ofReal (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
      have hfs : 0 ≤ ∑ i ∈ s, f i := Finset.sum_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi)
      rw [ENNReal.ofReal_add hfa hfs]
      congr 1
      exact ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma integral_ofReal_indicator_one_eq {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {S : Set X} (hS : MeasurableSet S) :
    ∫⁻ x, ENNReal.ofReal (S.indicator (fun _ => (1 : ℝ)) x) ∂μ = μ S := by
  have hcongr : (fun x => ENNReal.ofReal (S.indicator (fun _ => (1 : ℝ)) x)) =
      S.indicator (fun _ => (1 : ℝ≥0∞)) := by
    funext x
    by_cases hx : x ∈ S <;> simp [Set.indicator, hx]
  rw [hcongr]
  change (∫⁻ (a : X), S.indicator (fun _ => (1 : ℝ≥0∞)) a ∂μ) = μ S
  exact lintegral_indicator_one hS

/-- Row `L²` bound of the regularised attraction kernel in the Vlasov frame. -/
lemma rowL2_regRaw_le
    (hbase : SoftProfileCoulomb T0 f) (hframe : SoftVlasovFrameFields T0 f Φ)
    (hT0 : 0 < T0) {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (d : ℝ) (hd : 0 < d) (hd1 : d < 1)
      (r : ℝ) (hr : r ∈ softTimeInterval T0) (z : Phase),
        rowL2 (vlasovMeasure f 0) (regRawPulledBackKernel χ d f Φ r) z ≤ C / Real.sqrt d := by
  obtain ⟨B, hB0, hBscore⟩ := hbase.score_boundedLipschitz.bounded
  obtain ⟨Cvis, hCvis0, hCvis⟩ := svb_visit_bound_one_time hbase hframe
  haveI hprob0 : IsProbabilityMeasure (vlasovMeasure f 0) :=
    svb_soft_isProbabilityMeasure_vlasovMeasure_zero hbase hT0.le
  refine ⟨B * Real.sqrt (1 + 32 * Cvis), mul_nonneg hB0 (Real.sqrt_nonneg _), ?_⟩
  intro d hd hd1 r hr z
  set μ0 := vlasovMeasure f 0 with hμ0def
  set J : ℕ := dyadCutoffIndex d hd with hJdef
  have hJle : dyadRadius J ≤ d := dyadCutoffIndex_le d hd
  have hJge : d < 2 * dyadRadius J := dyadCutoffIndex_ge d hd hd1
  have hpoint := regRaw_sq_pointwise_le (f := f) (Φ := Φ) hbase hframe hT0 hχ hd hd1.le
    hB0 hBscore hr hJle hJge
  -- section measurability
  have hfar_sec_meas : MeasurableSet {z' : Phase | 1 < relDistance Φ r (z, z')} := by
    have hcont : Continuous (fun z' : Phase => relDistance Φ r (z, z')) := by
      have hbase_cont := relDistance_continuous_soft hframe hr
      exact hbase_cont.comp (continuous_const.prodMk continuous_id)
    exact hcont.measurable measurableSet_Ioi
  have hshell_sec_meas : ∀ j : ℕ, MeasurableSet
      {z' : Phase | (z, z') ∈ shellSet Φ (dyadRadius j) r} := by
    intro j
    exact (measurable_const.prodMk measurable_id) (measurableSet_shellSet_soft hframe hr _)
  -- indicator functions
  let farI : Phase → ℝ := fun z' =>
    Set.indicator {p : Phase × Phase | 1 < relDistance Φ r p} (fun _ => (1 : ℝ)) (z, z')
  let shI : ℕ → Phase → ℝ := fun j z' =>
    Set.indicator (shellSet Φ (dyadRadius j) r) (fun _ => (1 : ℝ)) (z, z')
  let c : ℕ → ℝ := fun j => (4 : ℝ) ^ (2 * (j + 1))
  let RHS : Phase → ℝ := fun z' => B ^ 2 * (farI z' + ∑ j ∈ Finset.range J, c j * shI j z')
  have hfarI_meas : Measurable farI :=
    measurable_const.indicator hfar_sec_meas
  have hshI_meas : ∀ j, Measurable (shI j) :=
    fun j => measurable_const.indicator (hshell_sec_meas j)
  have hRHS_meas : AEStronglyMeasurable RHS μ0 := by
    refine (measurable_const.mul ?_).aestronglyMeasurable
    refine hfarI_meas.add (Finset.measurable_sum _ fun j _ => ?_)
    exact measurable_const.mul (hshI_meas j)
  have hRHS_nn : ∀ z', 0 ≤ RHS z' := by
    intro z'
    have h1 : 0 ≤ farI z' := indicator_nonneg_real _
    have h2 : 0 ≤ ∑ j ∈ Finset.range J, c j * shI j z' :=
      Finset.sum_nonneg fun j _ => mul_nonneg (by positivity) (indicator_nonneg_real _)
    exact mul_nonneg (sq_nonneg B) (add_nonneg h1 h2)
  -- boundedness constant
  let Mbig : ℝ := B ^ 2 * (1 + ∑ j ∈ Finset.range J, c j)
  have hMbig0 : 0 ≤ Mbig := by
    have hsum0 : 0 ≤ ∑ j ∈ Finset.range J, c j :=
      Finset.sum_nonneg fun j _ => by positivity
    exact mul_nonneg (sq_nonneg B) (by linarith)
  have hfarI_le1 : ∀ z', |farI z'| ≤ 1 := by
    intro z'
    have h1 : 0 ≤ farI z' := indicator_nonneg_real _
    have h2 : farI z' ≤ 1 := by
      by_cases hz : (z, z') ∈ {p : Phase × Phase | 1 < relDistance Φ r p}
      · simp [farI, Set.indicator_of_mem hz]
      · simp [farI, Set.indicator_of_notMem hz]
    rw [abs_of_nonneg h1]; exact h2
  have hshI_le1 : ∀ j z', |shI j z'| ≤ 1 := by
    intro j z'
    have h1 : 0 ≤ shI j z' := indicator_nonneg_real _
    have h2 : shI j z' ≤ 1 := by
      by_cases hz : (z, z') ∈ shellSet Φ (dyadRadius j) r
      · simp [shI, Set.indicator_of_mem hz]
      · simp [shI, Set.indicator_of_notMem hz]
    rw [abs_of_nonneg h1]; exact h2
  have hRHS_bound : ∀ z', |RHS z'| ≤ Mbig := by
    intro z'
    rw [abs_of_nonneg (hRHS_nn z')]
    unfold RHS
    have hsum_le : ∑ j ∈ Finset.range J, c j * shI j z' ≤ ∑ j ∈ Finset.range J, c j := by
      refine Finset.sum_le_sum fun j _ => ?_
      have hsj0 : 0 ≤ shI j z' := indicator_nonneg_real _
      calc c j * shI j z' ≤ c j * 1 :=
            mul_le_mul_of_nonneg_left (le_of_abs_le (hshI_le1 j z')) (by positivity)
        _ = c j := mul_one _
    have hfar_le : farI z' ≤ 1 := le_of_abs_le (hfarI_le1 z')
    have hsum0 : 0 ≤ ∑ j ∈ Finset.range J, c j :=
      Finset.sum_nonneg fun j _ => by positivity
    have hbr : farI z' + ∑ j ∈ Finset.range J, c j * shI j z' ≤
        1 + ∑ j ∈ Finset.range J, c j := by linarith
    exact mul_le_mul_of_nonneg_left hbr (sq_nonneg B)
  -- integrability of RHS and of raw²
  have hRHS_int : Integrable RHS μ0 :=
    Integrable.of_bound hRHS_meas Mbig (Filter.Eventually.of_forall fun z' => by
      rw [Real.norm_eq_abs]; exact hRHS_bound z')
  have hraw_meas : AEStronglyMeasurable
      (fun z' : Phase => (regRawPulledBackKernel χ d f Φ r z z') ^ 2) μ0 := by
    have hm := regRaw_measurable_time (f := f) (Φ := Φ) hbase hframe hT0 hχ hd hr
    have hzmap : Measurable (fun z' : Phase => (z, z')) :=
      measurable_const.prodMk measurable_id
    have hcomp : Measurable (fun z' : Phase =>
        Function.uncurry (regRawPulledBackKernel χ d f Φ r) (z, z')) :=
      hm.comp hzmap
    have hrawf_meas : Measurable (fun z' : Phase => regRawPulledBackKernel χ d f Φ r z z') := by
      have hfun : (fun z' : Phase => regRawPulledBackKernel χ d f Φ r z z') =
          fun z' => Function.uncurry (regRawPulledBackKernel χ d f Φ r) (z, z') := by
        funext z'; rfl
      rw [hfun]
      exact hcomp
    exact (hrawf_meas.pow_const 2).aestronglyMeasurable
  have hraw_int : Integrable
      (fun z' : Phase => (regRawPulledBackKernel χ d f Φ r z z') ^ 2) μ0 := by
    refine Integrable.of_bound hraw_meas Mbig (Filter.Eventually.of_forall fun z' => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact (hpoint z z').trans (le_of_abs_le (hRHS_bound z'))
  -- integral monotonicity
  have hint_le : ∫ z' : Phase, (regRawPulledBackKernel χ d f Φ r z z') ^ 2 ∂μ0 ≤
      ∫ z' : Phase, RHS z' ∂μ0 :=
    integral_mono_ae hraw_int hRHS_int (Filter.Eventually.of_forall fun z' => hpoint z z')
  -- evaluate integral of the majorant
  have hfar_integrable : Integrable farI μ0 :=
    Integrable.of_bound hfarI_meas.aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun z' => by rw [Real.norm_eq_abs]; exact hfarI_le1 z')
  have hsh_integrable : ∀ j ∈ Finset.range J, Integrable (fun z' => c j * shI j z') μ0 := by
    intro j _
    refine Integrable.of_bound (measurable_const.mul (hshI_meas j)).aestronglyMeasurable (abs (c j))
      (Filter.Eventually.of_forall fun z' => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    calc |c j| * |shI j z'| ≤ |c j| * 1 :=
          mul_le_mul_of_nonneg_left (hshI_le1 j z') (abs_nonneg _)
      _ = |c j| := mul_one _
  -- compute far integral
  have hfar_int_val : ∫ z' : Phase, farI z' ∂μ0 = μ0.real {z' : Phase | (z, z') ∈ {p : Phase × Phase | 1 < relDistance Φ r p}} := by
    exact integral_indicator_one_eq μ0 hfar_sec_meas
  have hfar_le : ∫ z' : Phase, farI z' ∂μ0 ≤ 1 := by
    rw [hfar_int_val]
    have hle : μ0 {z' : Phase | (z, z') ∈ {p : Phase × Phase | 1 < relDistance Φ r p}} ≤ 1 := by
      rw [← measure_univ (μ := μ0)]
      exact measure_mono (Set.subset_univ _)
    calc μ0.real _ = (μ0 _).toReal := rfl
      _ ≤ (1 : ℝ≥0∞).toReal := ENNReal.toReal_mono (by simp) hle
      _ = 1 := by simp
  -- compute shell integral bound
  have hsh_int_val : ∀ j : ℕ,
      ∫ z' : Phase, shI j z' ∂μ0 =
        μ0.real {z' : Phase | (z, z') ∈ shellSet Φ (dyadRadius j) r} := by
    intro j
    exact integral_indicator_one_eq μ0 (hshell_sec_meas j)
  have hsh_le : ∀ j : ℕ,
      ∫ z' : Phase, shI j z' ∂μ0 ≤ Cvis * (dyadRadius j) ^ 3 := by
    intro j
    rw [hsh_int_val j]
    have ha : 0 < dyadRadius j := dyadRadius_pos j
    have hmeas_le : μ0 {z' : Phase | (z, z') ∈ shellSet Φ (dyadRadius j) r} ≤
        ENNReal.ofReal (Cvis * (dyadRadius j) ^ 3) := by
      refine (measure_mono ?_).trans (hCvis r hr (dyadRadius j) ha z)
      intro z' hz
      have hrel : relDistance Φ r (z, z') ≤ dyadRadius j := hz.2
      have hnorm : ‖position (Φ r 0 z) - position (Φ r 0 z')‖ ≤ dyadRadius j := by
        simpa [relDistance, relPosition] using hrel
      show ‖position (Φ r 0 z') - position (Φ r 0 z)‖ ≤ dyadRadius j
      rw [norm_sub_rev]
      exact hnorm
    have hreal_le : μ0.real {z' : Phase | (z, z') ∈ shellSet Φ (dyadRadius j) r} ≤
        Cvis * (dyadRadius j) ^ 3 := by
      calc μ0.real _ = (μ0 _).toReal := rfl
        _ ≤ (ENNReal.ofReal (Cvis * (dyadRadius j) ^ 3)).toReal :=
              ENNReal.toReal_mono ENNReal.ofReal_ne_top hmeas_le
        _ = Cvis * (dyadRadius j) ^ 3 := by
              rw [ENNReal.toReal_ofReal]
              positivity
    exact hreal_le
  -- integral of RHS
  have hRHS_int_val : ∫ z' : Phase, RHS z' ∂μ0 =
      B ^ 2 * (∫ z' : Phase, farI z' ∂μ0 +
        ∑ j ∈ Finset.range J, c j * ∫ z' : Phase, shI j z' ∂μ0) := by
    have hfun : RHS = fun z' => B ^ 2 * (farI z' + ∑ j ∈ Finset.range J, c j * shI j z') := rfl
    rw [hfun, integral_const_mul]
    congr 1
    have hsum_int : Integrable (fun z' : Phase => ∑ j ∈ Finset.range J, c j * shI j z') μ0 :=
      integrable_finsetSum (Finset.range J) (fun j hj => hsh_integrable j hj)
    rw [integral_add hfar_integrable hsum_int]
    congr 1
    rw [integral_finsetSum _ (fun j hj => hsh_integrable j hj)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_const_mul]
  -- bound the sum
  have hsum_bound :
      ∑ j ∈ Finset.range J, c j * ∫ z' : Phase, shI j z' ∂μ0 ≤ 32 * Cvis / d := by
    have hterm : ∀ j ∈ Finset.range J,
        c j * ∫ z' : Phase, shI j z' ∂μ0 ≤ 16 * Cvis * (dyadRadius j)⁻¹ := by
      intro j _
      have hcj0 : 0 ≤ c j := by positivity
      have hsh0 : 0 ≤ ∫ z' : Phase, shI j z' ∂μ0 :=
        integral_nonneg fun z' => indicator_nonneg_real _
      calc c j * ∫ z' : Phase, shI j z' ∂μ0
          ≤ c j * (Cvis * (dyadRadius j) ^ 3) :=
            mul_le_mul_of_nonneg_left (hsh_le j) hcj0
        _ = (4 : ℝ) ^ (2 * (j + 1)) * (Cvis * (dyadRadius j) ^ 3) := rfl
        _ = Cvis * ((4 : ℝ) ^ (2 * (j + 1)) * (dyadRadius j) ^ 3) := by ring
        _ = Cvis * (16 * (dyadRadius j)⁻¹) := by rw [dyad_coef_cube j]
        _ = 16 * Cvis * (dyadRadius j)⁻¹ := by ring
    calc ∑ j ∈ Finset.range J, c j * ∫ z' : Phase, shI j z' ∂μ0
        ≤ ∑ j ∈ Finset.range J, 16 * Cvis * (dyadRadius j)⁻¹ :=
          Finset.sum_le_sum hterm
      _ = 16 * Cvis * ∑ j ∈ Finset.range J, (dyadRadius j)⁻¹ := by
          rw [Finset.mul_sum]
      _ ≤ 16 * Cvis * (2 / d) := by
          refine mul_le_mul_of_nonneg_left (dyad_sum_inv_le hd J hJle hJge) (by positivity)
      _ = 32 * Cvis / d := by ring
  have hint_le2 : ∫ z' : Phase, (regRawPulledBackKernel χ d f Φ r z z') ^ 2 ∂μ0 ≤
      B ^ 2 * (1 + 32 * Cvis / d) := by
    calc ∫ z' : Phase, (regRawPulledBackKernel χ d f Φ r z z') ^ 2 ∂μ0
        ≤ ∫ z' : Phase, RHS z' ∂μ0 := hint_le
      _ = B ^ 2 * (∫ z' : Phase, farI z' ∂μ0 +
            ∑ j ∈ Finset.range J, c j * ∫ z' : Phase, shI j z' ∂μ0) := hRHS_int_val
      _ ≤ B ^ 2 * (1 + 32 * Cvis / d) :=
            mul_le_mul_of_nonneg_left (add_le_add hfar_le hsum_bound) (sq_nonneg B)
  -- take square roots
  refine (Real.sqrt_le_sqrt hint_le2).trans ?_
  have hroot : Real.sqrt (B ^ 2 * (1 + 32 * Cvis / d)) ≤
      B * Real.sqrt (1 + 32 * Cvis) / Real.sqrt d := by
    have hdpos : 0 < d := hd
    have hsdpos : 0 < Real.sqrt d := Real.sqrt_pos.mpr hdpos
    have hnonneg : 0 ≤ B * Real.sqrt (1 + 32 * Cvis) / Real.sqrt d := by positivity
    have hsq : (B * Real.sqrt (1 + 32 * Cvis) / Real.sqrt d) ^ 2 =
        B ^ 2 * ((1 + 32 * Cvis) / d) := by
      rw [div_pow, Real.sq_sqrt (by positivity), mul_pow, Real.sq_sqrt (by positivity)]
      field_simp [hdpos.ne']
    have hle : B ^ 2 * (1 + 32 * Cvis / d) ≤ B ^ 2 * ((1 + 32 * Cvis) / d) := by
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg B)
      have h1 : 1 ≤ 1 / d := by
        rw [le_div_iff₀ hdpos]; linarith
      calc 1 + 32 * Cvis / d ≤ 1 / d + 32 * Cvis / d := by linarith
        _ = (1 + 32 * Cvis) / d := by ring
    calc Real.sqrt (B ^ 2 * (1 + 32 * Cvis / d))
        ≤ Real.sqrt (B ^ 2 * ((1 + 32 * Cvis) / d)) := Real.sqrt_le_sqrt hle
      _ = Real.sqrt ((B * Real.sqrt (1 + 32 * Cvis) / Real.sqrt d) ^ 2) := by rw [hsq]
      _ = B * Real.sqrt (1 + 32 * Cvis) / Real.sqrt d := Real.sqrt_sq hnonneg
  exact hroot

/-- Row `L²` bound of the full regularised pulled-back kernel (attraction plus
centring) in the Vlasov frame. -/
lemma rowL2_regPulled_le
    (hbase : SoftProfileCoulomb T0 f) (hframe : SoftVlasovFrameFields T0 f Φ)
    (hT0 : 0 < T0) {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (d : ℝ) (hd : 0 < d) (hd1 : d < 1)
      (r : ℝ) (hr : r ∈ softTimeInterval T0) (z : Phase),
        rowL2 (vlasovMeasure f 0)
          (fun z z' => regularisedPulledBackKernel 2 χ d f Φ r z z') z ≤
            C / Real.sqrt d := by
  obtain ⟨Craw, hCraw0, hCraw⟩ := rowL2_regRaw_le (f := f) (Φ := Φ) hbase hframe hT0 hχ
  obtain ⟨B, hB0, hBscore⟩ := hbase.score_boundedLipschitz.bounded
  obtain ⟨CE, hCE0, hCE⟩ := ecm1_regField_bound (T0 := T0) (f := f) hbase hT0 hχ
  haveI hprob0 : IsProbabilityMeasure (vlasovMeasure f 0) :=
    svb_soft_isProbabilityMeasure_vlasovMeasure_zero hbase hT0.le
  refine ⟨Real.sqrt 2 * (Craw + B * CE), by positivity, ?_⟩
  intro d hd hd1 r hr z
  set μ0 := vlasovMeasure f 0 with hμ0def
  let raw : Phase → ℝ := fun z' => regRawPulledBackKernel χ d f Φ r z z'
  let cen : Phase → ℝ := fun z' => regCentringPulledBackKernel χ d f Φ r z z'
  let full : Phase → ℝ := fun z' => regularisedPulledBackKernel 2 χ d f Φ r z z'
  have hdecomp : full = fun z' => raw z' + cen z' := by
    funext z'
    exact regularisedPulledBackKernel_eq_regRaw_add_regCentring (χ := χ) (f := f) (Φ := Φ) d r z z'
  have hμprob : IsProbabilityMeasure μ0 := hprob0
  -- pointwise bounds and measurability
  have hscore : ∀ z : Phase, ‖velocityScore f r (Φ r 0 z)‖ ≤ B :=
    fun z => hBscore r hr (Φ r 0 z)
  have hraw_abs : ∀ z', |raw z'| ≤ B / d ^ 2 := by
    intro z'
    have hinner := abs_real_inner_le_norm (velocityScore f r (Φ r 0 z))
      (regularisedKernel 2 χ d (position (Φ r 0 z) - position (Φ r 0 z')))
    have h1 : |raw z'| ≤ B * ‖regularisedKernel 2 χ d
        (position (Φ r 0 z) - position (Φ r 0 z'))‖ := by
      have hraw_eq : raw z' = ⟪velocityScore f r (Φ r 0 z),
          regularisedKernel 2 χ d (position (Φ r 0 z) - position (Φ r 0 z'))⟫_ℝ := rfl
      rw [hraw_eq]
      exact hinner.trans (mul_le_mul (hscore z) le_rfl (norm_nonneg _) hB0)
    have hK := pr_regKernel_bound (α := 2) ⟨by norm_num, by norm_num⟩ hχ hd
      (position (Φ r 0 z) - position (Φ r 0 z'))
    have hK2 : ‖regularisedKernel 2 χ d
        (position (Φ r 0 z) - position (Φ r 0 z'))‖ ≤ (d ^ 2)⁻¹ := by
      simpa [Real.rpow_neg hd.le, Real.rpow_natCast] using hK
    calc |raw z'| ≤ B * (d ^ 2)⁻¹ :=
          h1.trans (mul_le_mul_of_nonneg_left hK2 hB0)
      _ = B / d ^ 2 := by rw [div_eq_mul_inv]
  have hcen_abs : ∀ z', |cen z'| ≤ B * CE := by
    intro z'
    exact abs_regCentring_le hB0 hCE0 hscore (fun x => hCE d r hr x) z z'
  have hrawf_meas : Measurable raw := by
    have hm := regRaw_measurable_time (f := f) (Φ := Φ) hbase hframe hT0 hχ hd hr
    have hzmap : Measurable (fun z' : Phase => (z, z')) :=
      measurable_const.prodMk measurable_id
    have hcomp : Measurable (fun z' : Phase =>
        Function.uncurry (regRawPulledBackKernel χ d f Φ r) (z, z')) :=
      hm.comp hzmap
    have hfun : raw = fun z' => Function.uncurry (regRawPulledBackKernel χ d f Φ r) (z, z') := by
      funext z'; rfl
    rw [hfun]; exact hcomp
  have hcenf_meas : Measurable cen := by
    have hm := regCentring_measurable_time (f := f) (Φ := Φ) hbase hframe hT0 hχ hd hr
    have hzmap : Measurable (fun z' : Phase => (z, z')) :=
      measurable_const.prodMk measurable_id
    have hcomp : Measurable (fun z' : Phase =>
        Function.uncurry (regCentringPulledBackKernel χ d f Φ r) (z, z')) :=
      hm.comp hzmap
    have hfun : cen = fun z' => Function.uncurry (regCentringPulledBackKernel χ d f Φ r) (z, z') := by
      funext z'; rfl
    rw [hfun]; exact hcomp
  have hraw_meas : AEStronglyMeasurable (fun z' => raw z' ^ 2) μ0 :=
    (hrawf_meas.pow_const 2).aestronglyMeasurable
  have hcen_meas : AEStronglyMeasurable (fun z' => cen z' ^ 2) μ0 :=
    (hcenf_meas.pow_const 2).aestronglyMeasurable
  have hfull_meas : AEStronglyMeasurable (fun z' => full z' ^ 2) μ0 := by
    rw [hdecomp]
    exact ((hrawf_meas.add hcenf_meas).pow_const 2).aestronglyMeasurable
  have hraw_sq_int : Integrable (fun z' => raw z' ^ 2) μ0 := by
    refine Integrable.of_bound hraw_meas ((B / d ^ 2) ^ 2) ?_
    filter_upwards with z'
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hraw_abs z') 2
  have hcen_sq_int : Integrable (fun z' => cen z' ^ 2) μ0 := by
    refine Integrable.of_bound hcen_meas ((B * CE) ^ 2) ?_
    filter_upwards with z'
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hcen_abs z') 2
  have hbound_sum : ∀ z', (raw z' + cen z') ^ 2 ≤ 2 * raw z' ^ 2 + 2 * cen z' ^ 2 := by
    intro z'
    nlinarith [sq_nonneg (raw z' - cen z')]
  have hfull_int : Integrable (fun z' => full z' ^ 2) μ0 := by
    have hmaj_int : Integrable (fun z' => 2 * raw z' ^ 2 + 2 * cen z' ^ 2) μ0 :=
      (hraw_sq_int.const_mul 2).add (hcen_sq_int.const_mul 2)
    refine hmaj_int.mono' hfull_meas ?_
    filter_upwards with z'
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have hnonneg : 0 ≤ 2 * raw z' ^ 2 + 2 * cen z' ^ 2 := by nlinarith [sq_nonneg (raw z'), sq_nonneg (cen z')]
    have h := hbound_sum z'
    rw [hdecomp]
    exact h
  have hfull_le : ∫ z' : Phase, full z' ^ 2 ∂μ0 ≤
      2 * ∫ z' : Phase, raw z' ^ 2 ∂μ0 + 2 * ∫ z' : Phase, cen z' ^ 2 ∂μ0 := by
    have hmaj_int : Integrable (fun z' => 2 * raw z' ^ 2 + 2 * cen z' ^ 2) μ0 :=
      (hraw_sq_int.const_mul 2).add (hcen_sq_int.const_mul 2)
    have hmono : ∫ z' : Phase, full z' ^ 2 ∂μ0 ≤
        ∫ z' : Phase, (2 * raw z' ^ 2 + 2 * cen z' ^ 2) ∂μ0 := by
      refine integral_mono_ae hfull_int hmaj_int (Filter.Eventually.of_forall fun z' => ?_)
      rw [hdecomp]
      exact hbound_sum z'
    rw [integral_add (hraw_sq_int.const_mul 2) (hcen_sq_int.const_mul 2),
      integral_const_mul, integral_const_mul] at hmono
    exact hmono
  -- bound raw and centring integrals
  have hraw_sqrt := hCraw d hd hd1 r hr z
  have hraw_sq_le : ∫ z' : Phase, raw z' ^ 2 ∂μ0 ≤ (Craw / Real.sqrt d) ^ 2 := by
    have hnn : 0 ≤ ∫ z' : Phase, raw z' ^ 2 ∂μ0 := integral_nonneg fun z' => sq_nonneg _
    have hsqeq : rowL2 μ0 (regRawPulledBackKernel χ d f Φ r) z ^ 2 =
        ∫ z' : Phase, raw z' ^ 2 ∂μ0 := by
      unfold rowL2; rw [Real.sq_sqrt hnn]
    rw [← hsqeq]
    have hrhs0 : 0 ≤ Craw / Real.sqrt d := by positivity
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hraw_sqrt 2
  have hcen_sq_eq : ∫ z' : Phase, cen z' ^ 2 ∂μ0 = cen z ^ 2 := by
    have hconst : (fun z' : Phase => cen z' ^ 2) = fun _ => cen z ^ 2 := by
      funext z'
      simp only [cen, regCentringPulledBackKernel]
    rw [hconst, integral_const]
    simp [μ0]
  have hcen_sq_le : ∫ z' : Phase, cen z' ^ 2 ∂μ0 ≤ (B * CE) ^ 2 := by
    rw [hcen_sq_eq, ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hcen_abs z) 2
  -- conclude
  have hnorm_sq_le : ∫ z' : Phase, full z' ^ 2 ∂μ0 ≤
      (2 * (Craw / Real.sqrt d) ^ 2 + 2 * (B * CE) ^ 2) := by
    refine hfull_le.trans ?_
    have h1 := mul_le_mul_of_nonneg_left hraw_sq_le (by norm_num : (0 : ℝ) ≤ 2)
    have h2 := mul_le_mul_of_nonneg_left hcen_sq_le (by norm_num : (0 : ℝ) ≤ 2)
    linarith
  have hnorm_sq_le' : ∫ z' : Phase, full z' ^ 2 ∂μ0 ≤
      (Real.sqrt 2 * (Craw + B * CE) / Real.sqrt d) ^ 2 := by
    have hdpos : 0 < d := hd
    have hsdpos : 0 < Real.sqrt d := Real.sqrt_pos.mpr hdpos
    have h1 : 2 * (Craw / Real.sqrt d) ^ 2 = 2 * Craw ^ 2 / d := by
      field_simp [hsdpos.ne']
      rw [Real.sq_sqrt hd.le]
    rw [h1] at hnorm_sq_le
    have h2 : 2 * (B * CE) ^ 2 ≤ 2 * (B * CE) ^ 2 / d := by
      have hd_le1 : d ≤ 1 := le_of_lt hd1
      have h1d : 1 ≤ 1 / d := by
        rw [le_div_iff₀ hdpos]; linarith
      have hnonneg : 0 ≤ 2 * (B * CE) ^ 2 := by positivity
      calc 2 * (B * CE) ^ 2 = 2 * (B * CE) ^ 2 * 1 := (mul_one _).symm
        _ ≤ 2 * (B * CE) ^ 2 * (1 / d) := by
            exact mul_le_mul_of_nonneg_left h1d hnonneg
        _ = 2 * (B * CE) ^ 2 / d := by ring
    have hsum : 2 * Craw ^ 2 / d + 2 * (B * CE) ^ 2 / d =
        2 * (Craw ^ 2 + (B * CE) ^ 2) / d := by ring
    have htarget : (Real.sqrt 2 * (Craw + B * CE) / Real.sqrt d) ^ 2 =
        (Real.sqrt 2 * (Craw + B * CE)) ^ 2 / d := by
      rw [div_pow, Real.sq_sqrt hd.le]
    rw [htarget]
    have hsq2 : (Real.sqrt 2 * (Craw + B * CE)) ^ 2 =
        2 * (Craw + B * CE) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    rw [hsq2]
    have hCnonneg : 0 ≤ Craw := hCraw0
    have hBCnonneg : 0 ≤ B * CE := mul_nonneg hB0 hCE0
    have hcomb : Craw ^ 2 + (B * CE) ^ 2 ≤ (Craw + B * CE) ^ 2 := by
      nlinarith [mul_nonneg hCnonneg hBCnonneg]
    have hle_num : 2 * (Craw ^ 2 + (B * CE) ^ 2) ≤ 2 * (Craw + B * CE) ^ 2 := by linarith
    have step1 : 2 * Craw ^ 2 / d + 2 * (B * CE) ^ 2 ≤
        2 * Craw ^ 2 / d + 2 * (B * CE) ^ 2 / d := by linarith [h2]
    have step2 : 2 * Craw ^ 2 / d + 2 * (B * CE) ^ 2 / d ≤
        2 * (Craw + B * CE) ^ 2 / d := by
      rw [hsum]
      refine div_le_div_of_nonneg_right ?_ hd.le
      linarith
    calc ∫ z' : Phase, full z' ^ 2 ∂μ0
        ≤ 2 * Craw ^ 2 / d + 2 * (B * CE) ^ 2 := hnorm_sq_le
      _ ≤ 2 * Craw ^ 2 / d + 2 * (B * CE) ^ 2 / d := step1
      _ ≤ 2 * (Craw + B * CE) ^ 2 / d := step2
  refine (Real.sqrt_le_sqrt hnorm_sq_le').trans ?_
  have hRHS0 : 0 ≤ Real.sqrt 2 * (Craw + B * CE) / Real.sqrt d := by positivity
  rw [Real.sqrt_sq hRHS0]

/-- Fixed-basepoint one-particle visit bounds in terms of `relDistance`. -/
lemma fixed_z_visit_bounds
    (hbase : SoftProfileCoulomb T0 f) (hframe : SoftVlasovFrameFields T0 f Φ)
    (L : ℝ) (hL0 : 0 ≤ L)
    (hTaylor : ∀ r ∈ softTimeInterval T0, ∀ r' ∈ softTimeInterval T0,
      L * |r' - r| ^ 2 ≤ 1 →
        ∀ x v₁ v₂ : Pos,
          ‖position (Φ r' r (x, v₁)) - position (Φ r' r (x, v₂)) -
              (r' - r) • (v₁ - v₂)‖ ≤
            (L / 2) * |r' - r| ^ 3 * ‖v₁ - v₂‖) :
    ∃ Cb Cc Cr : ℝ, 0 ≤ Cb ∧ 0 ≤ Cc ∧ 0 ≤ Cr ∧
      (∀ r ∈ softTimeInterval T0, ∀ a : ℝ, 0 < a → ∀ z : Phase,
        (vlasovMeasure f 0) {z' : Phase | relDistance Φ r (z, z') ≤ a} ≤
          ENNReal.ofReal (Cb * a ^ 3)) ∧
      (∀ r ∈ softTimeInterval T0, ∀ r' ∈ softTimeInterval T0,
        ∀ a : ℝ, 0 < a → ∀ b : ℝ, 0 < b → ∀ z : Phase,
          (vlasovMeasure f 0) {z' : Phase |
              relDistance Φ r (z, z') ≤ a ∧ relDistance Φ r' (z, z') ≤ b} ≤
            ENNReal.ofReal (Cc * min (a ^ 3) (b ^ 3))) ∧
      (∀ r ∈ softTimeInterval T0, ∀ r' ∈ softTimeInterval T0,
        r ≠ r' → L * |r' - r| ^ 2 ≤ 1 →
        ∀ a : ℝ, 0 < a → a ≤ 1 → ∀ b : ℝ, 0 < b → b ≤ 1 → ∀ z : Phase,
          (vlasovMeasure f 0) {z' : Phase |
              relDistance Φ r (z, z') ≤ a ∧ relDistance Φ r' (z, z') ≤ b} ≤
            ENNReal.ofReal (Cr * (a ^ 3 * b ^ 3 / |r' - r| ^ 3))) := by
  obtain ⟨Cb, hCb0, hCb⟩ := svb_visit_bound_one_time hbase hframe
  obtain ⟨Cc, hCc0, hCc⟩ := svb_visit_bound_two_radius_cubes hbase hframe
  obtain ⟨Cr, hCr0, hCr⟩ := svb_visit_bound_two_radius_ratio hbase hframe L hL0 hTaylor
  refine ⟨Cb, Cc, Cr, hCb0, hCc0, hCr0, ?_, ?_, ?_⟩
  · intro r hr a ha z
    have hset : {z' : Phase | relDistance Φ r (z, z') ≤ a} =
        {z' : Phase | ‖position (Φ r 0 z') - position (Φ r 0 z)‖ ≤ a} := by
      ext z'
      simp [relDistance, relPosition, norm_sub_rev]
    rw [hset]
    exact hCb r hr a ha z
  · intro r hr r' hr' a ha b hb z
    have hset : {z' : Phase | relDistance Φ r (z, z') ≤ a ∧ relDistance Φ r' (z, z') ≤ b} =
        {z' : Phase | ‖position (Φ r 0 z') - position (Φ r 0 z)‖ ≤ a ∧
            ‖position (Φ r' 0 z') - position (Φ r' 0 z)‖ ≤ b} := by
      ext z'
      simp [relDistance, relPosition, norm_sub_rev]
    rw [hset]
    exact hCc r hr r' hr' a ha b hb z
  · intro r hr r' hr' hne hshort a ha ha1 b hb hb1 z
    have hset : {z' : Phase | relDistance Φ r (z, z') ≤ a ∧ relDistance Φ r' (z, z') ≤ b} =
        {z' : Phase | ‖position (Φ r 0 z') - position (Φ r 0 z)‖ ≤ a ∧
            ‖position (Φ r' 0 z') - position (Φ r' 0 z)‖ ≤ b} := by
      ext z'; simp [relDistance, relPosition, norm_sub_rev]
    rw [hset]
    exact hCr r hr r' hr' hne hshort a ha ha1 b hb hb1 z

lemma integral_section_indicator_eq {μ : Measure Phase} [IsFiniteMeasure μ]
    {S : Set (Phase × Phase)} (hS : MeasurableSet S) (z : Phase) :
    ∫ z' : Phase, Set.indicator S (fun _ => (1 : ℝ)) (z, z') ∂μ =
      μ.real {z' : Phase | (z, z') ∈ S} := by
  have hfun : (fun z' : Phase => Set.indicator S (fun _ => (1 : ℝ)) (z, z')) =
      Set.indicator {z' : Phase | (z, z') ∈ S} (fun _ => (1 : ℝ)) := by
    funext z'
    by_cases h : (z, z') ∈ S <;> simp [Set.indicator, h]
  rw [hfun]
  exact integral_indicator_one_eq μ ((measurable_const.prodMk measurable_id) hS)

lemma measureReal_le_of_le_ofReal {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {s : Set X} {C : ℝ} (hC0 : 0 ≤ C)
    (h : μ s ≤ ENNReal.ofReal C) : μ.real s ≤ C := by
  calc μ.real s = (μ s).toReal := rfl
    _ ≤ (ENNReal.ofReal C).toReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
    _ = C := ENNReal.toReal_ofReal hC0


end RieszChaos.ProofsB.SoftGrad
