module

public import RieszChaos.ProofsB.E3.SoftGradC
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
lemma relDistance_swap (Φ : ℝ → ℝ → Phase → Phase) (t : ℝ) (z z' : Phase) :
    relDistance Φ t (z, z') = relDistance Φ t (z', z) := by
  simp [relDistance, relPosition, norm_sub_rev]

lemma farSet_swap (Φ : ℝ → ℝ → Phase → Phase) (t : ℝ) (z z' : Phase) :
    ((z, z') ∈ {q : Phase × Phase | 1 < relDistance Φ t q}) ↔
      ((z', z) ∈ {q : Phase × Phase | 1 < relDistance Φ t q}) := by
  simp [relDistance_swap]

lemma shellSet_swap (Φ : ℝ → ℝ → Phase → Phase) (a t : ℝ) (z z' : Phase) :
    ((z, z') ∈ shellSet Φ a t) ↔ ((z', z) ∈ shellSet Φ a t) := by
  simp [shellSet, relDistance_swap]

/-- Row `L¹` bound of the regularised attraction kernel, in both phase
orientations, at a fixed first or second phase point. -/
lemma regRaw_rowL1_orient_le
    (hbase : SoftProfileCoulomb T0 f) (hframe : SoftVlasovFrameFields T0 f Φ)
    (hT0 : 0 < T0) {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    {R : ℝ} (hR0 : 0 < R) (hR1 : R < 1)
    (B : ℝ) (hB0 : 0 ≤ B)
    (hBscore : ∀ t ∈ softTimeInterval T0, ∀ z : Phase,
      ‖velocityScore f t z‖ ≤ B)
    (Cb : ℝ) (hCb0 : 0 ≤ Cb)
    (hCb : ∀ r ∈ softTimeInterval T0, ∀ a : ℝ, 0 < a → ∀ z : Phase,
      (vlasovMeasure f 0) {z' : Phase | relDistance Φ r (z, z') ≤ a} ≤
        ENNReal.ofReal (Cb * a ^ 3)) :
    ∀ r ∈ softTimeInterval T0, ∀ (b : Bool) (z : Phase),
      ∫ z' : Phase,
          |(if b then regRawPulledBackKernel χ R f Φ r z' z
            else regRawPulledBackKernel χ R f Φ r z z')| ∂(vlasovMeasure f 0) ≤
        B * (1 + 8 * Cb) := by
  classical
  set μ0 := vlasovMeasure f 0 with hμ0def
  haveI hprob0 : IsProbabilityMeasure μ0 :=
    svb_soft_isProbabilityMeasure_vlasovMeasure_zero hbase hT0.le
  set J : ℕ := dyadCutoffIndex R hR0 with hJdef
  have hJ : dyadRadius J ≤ R := dyadCutoffIndex_le R hR0
  have hJge : R < 2 * dyadRadius J := dyadCutoffIndex_ge R hR0 hR1
  set c : ℕ → ℝ := fun j => (4 : ℝ) ^ (j + 1)
  let far : ℝ → Phase × Phase → ℝ := fun t p =>
    Set.indicator {q : Phase × Phase | 1 < relDistance Φ t q} (fun _ => (1 : ℝ)) p
  let sh : ℝ → ℕ → Phase × Phase → ℝ := fun t j p =>
    Set.indicator (shellSet Φ (dyadRadius j) t) (fun _ => (1 : ℝ)) p
  let F : ℝ → Phase × Phase → ℝ := fun t p =>
    far t p + ∑ j ∈ Finset.range J, c j * sh t j p
  have hFsym : ∀ t ∈ softTimeInterval T0, ∀ z z' : Phase,
      F t (z, z') = F t (z', z) := by
    intro t ht z z'
    have hrel_sym := relDistance_swap Φ t z z'
    have hfar : far t (z, z') = far t (z', z) := by
      unfold far
      by_cases h : (z, z') ∈ {q : Phase × Phase | 1 < relDistance Φ t q}
      · have h' : (z', z) ∈ {q : Phase × Phase | 1 < relDistance Φ t q} :=
          (farSet_swap Φ t z z').mp h
        simp [Set.indicator, h, h']
      · have h' : (z', z) ∉ {q : Phase × Phase | 1 < relDistance Φ t q} :=
          fun hh => h ((farSet_swap Φ t z z').mpr hh)
        simp [Set.indicator, h, h']
    have hsh : ∀ j, sh t j (z, z') = sh t j (z', z) := by
      intro j
      unfold sh
      by_cases h : (z, z') ∈ shellSet Φ (dyadRadius j) t
      · have h' : (z', z) ∈ shellSet Φ (dyadRadius j) t :=
          (shellSet_swap Φ (dyadRadius j) t z z').mp h
        simp [Set.indicator, h, h']
      · have h' : (z', z) ∉ shellSet Φ (dyadRadius j) t :=
          fun hh => h ((shellSet_swap Φ (dyadRadius j) t z z').mpr hh)
        simp [Set.indicator, h, h']
    simp only [F]
    rw [hfar]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    rw [hsh j]
  have hfar_nn : ∀ t p, 0 ≤ far t p := fun t p => indicator_nonneg_real _
  have hsh_nn : ∀ t j p, 0 ≤ sh t j p := fun t j p => indicator_nonneg_real _
  have hF_nn : ∀ t p, 0 ≤ F t p := by
    intro t p
    exact add_nonneg (hfar_nn t p) (Finset.sum_nonneg fun j _ => mul_nonneg (by positivity) (hsh_nn t j p))
  -- integral of the majorant over the second variable at fixed first point
  have hF_int_le : ∀ r ∈ softTimeInterval T0, ∀ z : Phase,
      ∫ z' : Phase, F r (z, z') ∂μ0 ≤ 1 + 8 * Cb := by
    intro r hr z
    have hfar_meas : MeasurableSet {q : Phase × Phase | 1 < relDistance Φ r q} :=
      (relDistance_continuous_soft hframe hr).measurable measurableSet_Ioi
    have hsh_meas : ∀ j, MeasurableSet (shellSet Φ (dyadRadius j) r) :=
      fun j => measurableSet_shellSet_soft hframe hr _
    have hfar_int : ∫ z' : Phase, far r (z, z') ∂μ0 =
        μ0.real {z' : Phase | (z, z') ∈ {q : Phase × Phase | 1 < relDistance Φ r q}} :=
      integral_section_indicator_eq hfar_meas z
    have hsh_int : ∀ j, ∫ z' : Phase, sh r j (z, z') ∂μ0 =
        μ0.real {z' : Phase | (z, z') ∈ shellSet Φ (dyadRadius j) r} :=
      fun j => integral_section_indicator_eq (hsh_meas j) z
    have hfar_le : ∫ z' : Phase, far r (z, z') ∂μ0 ≤ 1 := by
      rw [hfar_int]
      have hle : μ0 {z' : Phase | (z, z') ∈ {q : Phase × Phase | 1 < relDistance Φ r q}} ≤ 1 := by
        rw [← measure_univ (μ := μ0)]
        exact measure_mono (Set.subset_univ _)
      calc μ0.real _ = (μ0 _).toReal := rfl
        _ ≤ (1 : ℝ≥0∞).toReal := ENNReal.toReal_mono ENNReal.one_ne_top hle
        _ = 1 := by simp
    have hsh_le : ∀ j, ∫ z' : Phase, sh r j (z, z') ∂μ0 ≤ Cb * (dyadRadius j) ^ 3 := by
      intro j
      rw [hsh_int j]
      have ha0 : 0 < dyadRadius j := dyadRadius_pos j
      have hmeas_le : μ0 {z' : Phase | (z, z') ∈ shellSet Φ (dyadRadius j) r} ≤
          ENNReal.ofReal (Cb * (dyadRadius j) ^ 3) := by
        refine (measure_mono ?_).trans (hCb r hr (dyadRadius j) ha0 z)
        intro z' hz
        exact hz.2
      exact measureReal_le_of_le_ofReal (by positivity) hmeas_le
    have hfar_m : Measurable (fun z' : Phase => far r (z, z')) :=
      measurable_const.indicator ((measurable_const.prodMk measurable_id) hfar_meas)
    have hsh_m : ∀ j, Measurable (fun z' : Phase => sh r j (z, z')) :=
      fun j => measurable_const.indicator ((measurable_const.prodMk measurable_id) (hsh_meas j))
    have hfar_intble : Integrable (fun z' : Phase => far r (z, z')) μ0 := by
      refine Integrable.of_bound hfar_m.aestronglyMeasurable 1 ?_
      filter_upwards with z'
      rw [Real.norm_eq_abs]
      have hnn := hfar_nn r (z, z')
      have hle1 : far r (z, z') ≤ 1 := by
        by_cases hz : (z, z') ∈ {q : Phase × Phase | 1 < relDistance Φ r q}
        · simp [far, Set.indicator_of_mem hz]
        · simp [far, Set.indicator_of_notMem hz]
      rwa [abs_of_nonneg hnn]
    have hsh_intble : ∀ j, Integrable (fun z' : Phase => c j * sh r j (z, z')) μ0 := by
      intro j
      refine Integrable.of_bound (measurable_const.mul (hsh_m j)).aestronglyMeasurable (c j) ?_
      filter_upwards with z'
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : 0 ≤ c j)]
      have hnn := hsh_nn r j (z, z')
      have hle1 : sh r j (z, z') ≤ 1 := by
        by_cases hz : (z, z') ∈ shellSet Φ (dyadRadius j) r
        · simp [sh, Set.indicator_of_mem hz]
        · simp [sh, Set.indicator_of_notMem hz]
      rw [abs_of_nonneg hnn]
      calc c j * sh r j (z, z') ≤ c j * 1 := mul_le_mul_of_nonneg_left hle1 (by positivity)
        _ = c j := mul_one _
    have hsum_intble : Integrable (fun z' : Phase =>
        ∑ j ∈ Finset.range J, c j * sh r j (z, z')) μ0 :=
      integrable_finsetSum (Finset.range J) (fun j _ => hsh_intble j)
    have hF_eq : ∫ z' : Phase, F r (z, z') ∂μ0 =
        (∫ z' : Phase, far r (z, z') ∂μ0) +
          ∑ j ∈ Finset.range J, c j * ∫ z' : Phase, sh r j (z, z') ∂μ0 := by
      have hfun : (fun z' : Phase => F r (z, z')) =
          fun z' => far r (z, z') + ∑ j ∈ Finset.range J, c j * sh r j (z, z') := rfl
      rw [hfun, integral_add hfar_intble hsum_intble,
        integral_finsetSum (Finset.range J) (fun j _ => hsh_intble j)]
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      exact integral_const_mul (c j) _
    have hsum_le : ∑ j ∈ Finset.range J, c j * ∫ z' : Phase, sh r j (z, z') ∂μ0 ≤ 8 * Cb := by
      have hterm : ∀ j ∈ Finset.range J,
          c j * ∫ z' : Phase, sh r j (z, z') ∂μ0 ≤ Cb * (4 * dyadRadius j) := by
        intro j _
        have hcj0 : 0 ≤ c j := by positivity
        calc c j * ∫ z' : Phase, sh r j (z, z') ∂μ0
            ≤ c j * (Cb * (dyadRadius j) ^ 3) :=
              mul_le_mul_of_nonneg_left (hsh_le j) hcj0
          _ = Cb * (c j * (dyadRadius j) ^ 3) := by ring
          _ = Cb * (4 * dyadRadius j) := by rw [svb_pow4_mul_dyad_cube j]
          _ = Cb * (4 * dyadRadius j) := rfl
          _ ≤ Cb * (4 * dyadRadius j) := le_rfl
      calc ∑ j ∈ Finset.range J, c j * ∫ z' : Phase, sh r j (z, z') ∂μ0
          ≤ ∑ j ∈ Finset.range J, Cb * (4 * dyadRadius j) :=
            Finset.sum_le_sum hterm
        _ = Cb * (4 * ∑ j ∈ Finset.range J, dyadRadius j) := by
            calc ∑ j ∈ Finset.range J, Cb * (4 * dyadRadius j)
                = ∑ j ∈ Finset.range J, Cb * 4 * dyadRadius j := by
                  apply Finset.sum_congr rfl; intro j _; ring
              _ = (Cb * 4) * ∑ j ∈ Finset.range J, dyadRadius j := by
                  rw [Finset.mul_sum]
              _ = Cb * (4 * ∑ j ∈ Finset.range J, dyadRadius j) := by ring
        _ ≤ Cb * (4 * 2) := by
            have hsum_range : ∑ j ∈ Finset.range J, dyadRadius j ≤ 2 := by
              have h := svb_sum_dyad_Ico_le 0 J
              have hIco : Finset.Ico 0 J = Finset.range J := by ext k; simp
              rw [hIco] at h
              simpa [dyadRadius] using h
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hsum_range (by norm_num : (0:ℝ) ≤ 4)) hCb0
        _ = 8 * Cb := by ring
    calc ∫ z' : Phase, F r (z, z') ∂μ0
        = (∫ z' : Phase, far r (z, z') ∂μ0) +
            ∑ j ∈ Finset.range J, c j * ∫ z' : Phase, sh r j (z, z') ∂μ0 := hF_eq
      _ ≤ 1 + 8 * Cb := add_le_add hfar_le hsum_le
  -- measurability of both orientations
  intro r hr b z
  have hrawF : ∀ z' : Phase,
      |(if b then regRawPulledBackKernel χ R f Φ r z' z
        else regRawPulledBackKernel χ R f Φ r z z')| ≤ B * F r (z, z') := by
    intro z'
    cases b with
    | false =>
        exact abs_regRaw_le_far_add_shells (f := f) (Φ := Φ) (χ := χ) hχ hR0 hJ hB0
          (fun z0 => hBscore r hr (Φ r 0 z0)) z z'
    | true =>
        have h := abs_regRaw_le_far_add_shells (f := f) (Φ := Φ) (χ := χ) hχ hR0 hJ hB0
          (fun z0 => hBscore r hr (Φ r 0 z0)) z' z
        change |regRawPulledBackKernel χ R f Φ r z' z| ≤ B * F r (z', z) at h
        rw [hFsym r hr z' z] at h
        exact h
  have hraw_meas : Measurable (fun z' : Phase =>
      (if b then regRawPulledBackKernel χ R f Φ r z' z
        else regRawPulledBackKernel χ R f Φ r z z')) := by
    have hm := regRaw_measurable_time (f := f) (Φ := Φ) hbase hframe hT0 hχ hR0 hr
    cases b with
    | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hzmap : Measurable (fun z' : Phase => (z, z')) :=
          measurable_const.prodMk measurable_id
        have hcomp := hm.comp hzmap
        have hfun : (fun z' : Phase => regRawPulledBackKernel χ R f Φ r z z') =
            fun z' => Function.uncurry (regRawPulledBackKernel χ R f Φ r) (z, z') := by
          funext z'; rfl
        rw [hfun]; exact hcomp
    | true =>
        simp only [↓reduceIte]
        have hzmap : Measurable (fun z' : Phase => (z', z)) :=
          measurable_id.prodMk measurable_const
        have hcomp := hm.comp hzmap
        have hfun : (fun z' : Phase => regRawPulledBackKernel χ R f Φ r z' z) =
            fun z' => Function.uncurry (regRawPulledBackKernel χ R f Φ r) (z', z) := by
          funext z'; rfl
        rw [hfun]; exact hcomp
  -- integrability and integral comparison with the majorant
  set Msum : ℝ := 1 + ∑ j ∈ Finset.range J, c j with hMsumdef
  have hMsum0 : 0 ≤ Msum := by
    have : 0 ≤ ∑ j ∈ Finset.range J, c j := Finset.sum_nonneg fun j _ => by positivity
    linarith
  have hF_le : ∀ z', F r (z,z') ≤ Msum := by
    intro z'
    have hfar1 : far r (z,z') ≤ 1 := by
      by_cases hz : (z, z') ∈ {q : Phase × Phase | 1 < relDistance Φ r q}
      · simp [far, Set.indicator_of_mem hz]
      · simp [far, Set.indicator_of_notMem hz]
    have hsum_le : ∑ j ∈ Finset.range J, c j * sh r j (z,z') ≤ ∑ j ∈ Finset.range J, c j := by
      refine Finset.sum_le_sum fun j _ => ?_
      have hsh1 : sh r j (z,z') ≤ 1 := by
        by_cases hz : (z, z') ∈ shellSet Φ (dyadRadius j) r
        · simp [sh, Set.indicator_of_mem hz]
        · simp [sh, Set.indicator_of_notMem hz]
      calc c j * sh r j (z,z') ≤ c j * 1 := mul_le_mul_of_nonneg_left hsh1 (by positivity)
        _ = c j := mul_one _
    linarith [hF_nn r (z,z')]
  have hF_meas : Measurable (fun z' : Phase => F r (z,z')) := by
    have hfar_meas : MeasurableSet {q : Phase × Phase | 1 < relDistance Φ r q} :=
      (relDistance_continuous_soft hframe hr).measurable measurableSet_Ioi
    have hsh_meas : ∀ j, MeasurableSet (shellSet Φ (dyadRadius j) r) :=
      fun j => measurableSet_shellSet_soft hframe hr _
    have hfar_m : Measurable (fun z' : Phase => far r (z,z')) :=
      measurable_const.indicator ((measurable_const.prodMk measurable_id) hfar_meas)
    have hsh_m : ∀ j, Measurable (fun z' : Phase => sh r j (z,z')) :=
      fun j => measurable_const.indicator ((measurable_const.prodMk measurable_id) (hsh_meas j))
    have hsum_m : Measurable (fun z' : Phase => ∑ j ∈ Finset.range J, c j * sh r j (z,z')) :=
      Finset.measurable_sum _ fun j _ => measurable_const.mul (hsh_m j)
    exact hfar_m.add hsum_m
  have hF_intble : Integrable (fun z' : Phase => F r (z,z')) μ0 := by
    refine Integrable.of_bound hF_meas.aestronglyMeasurable Msum ?_
    filter_upwards with z'
    rw [Real.norm_eq_abs, abs_of_nonneg (hF_nn r (z,z'))]
    exact hF_le z'
  have hraw_intble : Integrable (fun z' : Phase =>
      (if b then regRawPulledBackKernel χ R f Φ r z' z
        else regRawPulledBackKernel χ R f Φ r z z')) μ0 := by
    refine Integrable.of_bound hraw_meas.aestronglyMeasurable (B * Msum) ?_
    filter_upwards with z'
    rw [Real.norm_eq_abs]
    calc |(if b then regRawPulledBackKernel χ R f Φ r z' z
            else regRawPulledBackKernel χ R f Φ r z z')|
        ≤ B * F r (z,z') := hrawF z'
      _ ≤ B * Msum := mul_le_mul_of_nonneg_left (hF_le z') hB0
  have hmono : ∫ z' : Phase,
        |(if b then regRawPulledBackKernel χ R f Φ r z' z
          else regRawPulledBackKernel χ R f Φ r z z')| ∂μ0 ≤
      ∫ z' : Phase, B * F r (z,z') ∂μ0 := by
    refine integral_mono_ae hraw_intble.abs (hF_intble.const_mul B)
      (Filter.Eventually.of_forall fun z' => hrawF z')
  rw [integral_const_mul] at hmono
  calc ∫ z' : Phase,
        |(if b then regRawPulledBackKernel χ R f Φ r z' z
          else regRawPulledBackKernel χ R f Φ r z z')| ∂μ0
      ≤ B * ∫ z' : Phase, F r (z,z') ∂μ0 := hmono
    _ ≤ B * (1 + 8 * Cb) := mul_le_mul_of_nonneg_left (hF_int_le r hr z) hB0


end RieszChaos.ProofsB.SoftGrad
