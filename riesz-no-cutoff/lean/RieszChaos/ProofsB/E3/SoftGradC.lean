module

public import RieszChaos.ProofsB.E3.SoftGradB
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
/-- Fixed-basepoint cross-time pairing bound for the regularised attraction
kernel: for each fixed first phase variable `z`, the `L¹` inner product in
`z'` is `O(1/(R+|r-r'|))`. -/
lemma regRaw_cross_fixed_z_le
    (hbase : SoftProfileCoulomb T0 f) (hframe : SoftVlasovFrameFields T0 f Φ)
    (hT0 : 0 < T0) {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    {R : ℝ} (hR0 : 0 < R) (hR1 : R < 1)
    (B : ℝ) (hB0 : 0 ≤ B)
    (hBscore : ∀ t ∈ softTimeInterval T0, ∀ z : Phase,
      ‖velocityScore f t z‖ ≤ B)
    (L : ℝ) (hL0 : 0 ≤ L)
    (hTaylor : ∀ r ∈ softTimeInterval T0, ∀ r' ∈ softTimeInterval T0,
      L * |r' - r| ^ 2 ≤ 1 →
        ∀ x v₁ v₂ : Pos,
          ‖position (Φ r' r (x, v₁)) - position (Φ r' r (x, v₂)) -
              (r' - r) • (v₁ - v₂)‖ ≤
            (L / 2) * |r' - r| ^ 3 * ‖v₁ - v₂‖)
    (Cb Cc Cr : ℝ) (hCb0 : 0 ≤ Cb) (hCc0 : 0 ≤ Cc) (hCr0 : 0 ≤ Cr)
    (hCb : ∀ r ∈ softTimeInterval T0, ∀ a : ℝ, 0 < a → ∀ z : Phase,
      (vlasovMeasure f 0) {z' : Phase | relDistance Φ r (z, z') ≤ a} ≤
        ENNReal.ofReal (Cb * a ^ 3))
    (hCc : ∀ r ∈ softTimeInterval T0, ∀ r' ∈ softTimeInterval T0,
      ∀ a : ℝ, 0 < a → ∀ b : ℝ, 0 < b → ∀ z : Phase,
        (vlasovMeasure f 0) {z' : Phase |
            relDistance Φ r (z, z') ≤ a ∧ relDistance Φ r' (z, z') ≤ b} ≤
          ENNReal.ofReal (Cc * min (a ^ 3) (b ^ 3)))
    (hCr : ∀ r ∈ softTimeInterval T0, ∀ r' ∈ softTimeInterval T0,
      r ≠ r' → L * |r' - r| ^ 2 ≤ 1 →
      ∀ a : ℝ, 0 < a → a ≤ 1 → ∀ b : ℝ, 0 < b → b ≤ 1 → ∀ z : Phase,
        (vlasovMeasure f 0) {z' : Phase |
            relDistance Φ r (z, z') ≤ a ∧ relDistance Φ r' (z, z') ≤ b} ≤
          ENNReal.ofReal (Cr * (a ^ 3 * b ^ 3 / |r' - r| ^ 3))) :
    ∀ r ∈ softTimeInterval T0, ∀ r' ∈ softTimeInterval T0, r ≠ r' →
      L * |r - r'| ^ 2 ≤ 1 →
      ∀ (b1 b2 : Bool) (z : Phase),
        ∫ z' : Phase,
            |(if b1 then regRawPulledBackKernel χ R f Φ r z' z
              else regRawPulledBackKernel χ R f Φ r z z') *
             (if b2 then regRawPulledBackKernel χ R f Φ r' z' z
              else regRawPulledBackKernel χ R f Φ r' z z')| ∂(vlasovMeasure f 0) ≤
          B ^ 2 * (1 + T0) * (1 + 2576 * max Cb (max Cc Cr)) /
            (R + |r - r'|) := by
  classical
  set μ0 := vlasovMeasure f 0 with hμ0def
  haveI hprob0 : IsProbabilityMeasure μ0 :=
    svb_soft_isProbabilityMeasure_vlasovMeasure_zero hbase hT0.le
  have hJ := dyadCutoffIndex_le R hR0
  have hJge := dyadCutoffIndex_ge R hR0 hR1
  set J : ℕ := dyadCutoffIndex R hR0 with hJdef
  set CV : ℝ := max Cc Cr
  have hCV0 : 0 ≤ CV := le_trans hCc0 (le_max_left _ _)
  set C0 : ℝ := max Cb CV
  have hC00 : 0 ≤ C0 := le_trans hCb0 (le_max_left _ _)
  have hCb_le : Cb ≤ C0 := le_max_left _ _
  have hCcle : Cc ≤ C0 := le_trans (le_max_left _ _) (le_max_right _ _)
  have hCrle : Cr ≤ C0 := le_trans (le_max_right _ _) (le_max_right _ _)
  set c : ℕ → ℝ := fun j => (4 : ℝ) ^ (j + 1)
  let far : ℝ → Phase × Phase → ℝ := fun t p =>
    Set.indicator {q : Phase × Phase | 1 < relDistance Φ t q} (fun _ => (1 : ℝ)) p
  let sh : ℝ → ℕ → Phase × Phase → ℝ := fun t j p =>
    Set.indicator (shellSet Φ (dyadRadius j) t) (fun _ => (1 : ℝ)) p
  let F : ℝ → Phase × Phase → ℝ := fun t p =>
    far t p + ∑ j ∈ Finset.range J, c j * sh t j p
  have hF_nn : ∀ t p, 0 ≤ F t p := by
    intro t p
    have h1 : 0 ≤ far t p := indicator_nonneg_real _
    have h2 : 0 ≤ ∑ j ∈ Finset.range J, c j * sh t j p :=
      Finset.sum_nonneg fun j _ => mul_nonneg (by positivity) (indicator_nonneg_real _)
    linarith
  have hF_bound : ∀ t p, F t p ≤ 1 + ∑ j ∈ Finset.range J, c j := by
    intro t p
    have hfar1 : far t p ≤ 1 := by
      by_cases hp : p ∈ {q : Phase × Phase | 1 < relDistance Φ t q}
      · simp [far, Set.indicator_of_mem hp]
      · simp [far, Set.indicator_of_notMem hp]
    have hsum : ∑ j ∈ Finset.range J, c j * sh t j p ≤ ∑ j ∈ Finset.range J, c j := by
      refine Finset.sum_le_sum fun j _ => ?_
      have hj1 : sh t j p ≤ 1 := by
        by_cases hp : p ∈ shellSet Φ (dyadRadius j) t
        · simp [sh, Set.indicator_of_mem hp]
        · simp [sh, Set.indicator_of_notMem hp]
      calc c j * sh t j p ≤ c j * 1 :=
            mul_le_mul_of_nonneg_left hj1 (by positivity)
        _ = c j := mul_one _
    linarith
  set Msum : ℝ := 1 + ∑ j ∈ Finset.range J, c j
  have hMsum0 : 0 ≤ Msum := by
    have : 0 ≤ ∑ j ∈ Finset.range J, c j := Finset.sum_nonneg fun j _ => by positivity
    linarith
  -- measurability of far and shell sets at fixed times
  have hfar_meas : ∀ t ∈ softTimeInterval T0,
      MeasurableSet {q : Phase × Phase | 1 < relDistance Φ t q} := by
    intro t ht
    exact (relDistance_continuous_soft hframe ht).measurable measurableSet_Ioi
  have hsh_meas : ∀ t ∈ softTimeInterval T0, ∀ j : ℕ,
      MeasurableSet (shellSet Φ (dyadRadius j) t) := by
    intro t ht j
    exact measurableSet_shellSet_soft hframe ht (dyadRadius j)
  have hfar_fun_meas : ∀ t ∈ softTimeInterval T0, Measurable (far t) := by
    intro t ht
    exact measurable_const.indicator (hfar_meas t ht)
  have hsh_fun_meas : ∀ t ∈ softTimeInterval T0, ∀ j, Measurable (sh t j) := by
    intro t ht j
    exact measurable_const.indicator (hsh_meas t ht j)
  have hF_fun_meas : ∀ t ∈ softTimeInterval T0, Measurable (F t) := by
    intro t ht
    exact (hfar_fun_meas t ht).add
      (Finset.measurable_sum _ fun j _ => measurable_const.mul (hsh_fun_meas t ht j))
  -- concrete section bounds
  have hfar_sec_le : ∀ t ∈ softTimeInterval T0, ∀ z : Phase,
      μ0.real {z' : Phase | (z, z') ∈ {q : Phase × Phase | 1 < relDistance Φ t q}} ≤ 1 := by
    intro t ht z
    have hsub : {z' : Phase | (z, z') ∈ {q : Phase × Phase | 1 < relDistance Φ t q}} ⊆
        (Set.univ : Set Phase) := Set.subset_univ _
    have hle : μ0 {z' : Phase | (z, z') ∈ {q : Phase × Phase | 1 < relDistance Φ t q}} ≤ 1 := by
      rw [← measure_univ (μ := μ0)]
      exact measure_mono hsub
    calc μ0.real _ = (μ0 _).toReal := rfl
      _ ≤ (1 : ℝ≥0∞).toReal := ENNReal.toReal_mono ENNReal.one_ne_top hle
      _ = 1 := by simp
  have hsh_sec_le : ∀ t ∈ softTimeInterval T0, ∀ j : ℕ, ∀ z : Phase,
      μ0.real {z' : Phase | (z, z') ∈ shellSet Φ (dyadRadius j) t} ≤
        Cb * (dyadRadius j) ^ 3 := by
    intro t ht j z
    have ha0 : 0 < dyadRadius j := dyadRadius_pos j
    have hmeas_le : μ0 {z' : Phase | (z, z') ∈ shellSet Φ (dyadRadius j) t} ≤
        ENNReal.ofReal (Cb * (dyadRadius j) ^ 3) := by
      refine (measure_mono ?_).trans (hCb t ht (dyadRadius j) ha0 z)
      intro z' hz
      exact hz.2
    exact measureReal_le_of_le_ofReal (by positivity) hmeas_le
  have hinter_sec_le : ∀ t ∈ softTimeInterval T0, ∀ t' ∈ softTimeInterval T0,
      t ≠ t' → L * |t' - t| ^ 2 ≤ 1 → ∀ j k : ℕ, ∀ z : Phase,
      μ0.real {z' : Phase | (z, z') ∈ shellSet Φ (dyadRadius j) t ∩
          shellSet Φ (dyadRadius k) t'} ≤
        C0 * min ((dyadRadius j) ^ 3)
          (min ((dyadRadius k) ^ 3)
            ((dyadRadius j) ^ 3 * (dyadRadius k) ^ 3 / |t' - t| ^ 3)) := by
    intro t ht t' ht' hne hshort j k z
    set a := dyadRadius j
    set b := dyadRadius k
    have ha0 : 0 < a := dyadRadius_pos j
    have hb0 : 0 < b := dyadRadius_pos k
    have ha1 : a ≤ 1 := dyadRadius_le_one j
    have hb1 : b ≤ 1 := dyadRadius_le_one k
    set S : Set Phase := {z' : Phase | relDistance Φ t (z, z') ≤ a ∧
        relDistance Φ t' (z, z') ≤ b}
    have hsection_sub : {z' : Phase | (z, z') ∈ shellSet Φ a t ∩ shellSet Φ b t'} ⊆ S := by
      intro z' hz
      exact ⟨hz.1.2, hz.2.2⟩
    have hreal_cube : μ0.real {z' : Phase | (z, z') ∈ shellSet Φ a t ∩ shellSet Φ b t'} ≤
        Cc * min (a ^ 3) (b ^ 3) := by
      have hle : μ0 {z' : Phase | (z, z') ∈ shellSet Φ a t ∩ shellSet Φ b t'} ≤
          ENNReal.ofReal (Cc * min (a ^ 3) (b ^ 3)) := by
        refine (measure_mono hsection_sub).trans (hCc t ht t' ht' a ha0 b hb0 z)
      exact measureReal_le_of_le_ofReal (mul_nonneg hCc0 (le_min (by positivity) (by positivity))) hle
    have hreal_ratio : μ0.real {z' : Phase | (z, z') ∈ shellSet Φ a t ∩ shellSet Φ b t'} ≤
        Cr * (a ^ 3 * b ^ 3 / |t' - t| ^ 3) := by
      have hle : μ0 {z' : Phase | (z, z') ∈ shellSet Φ a t ∩ shellSet Φ b t'} ≤
          ENNReal.ofReal (Cr * (a ^ 3 * b ^ 3 / |t' - t| ^ 3)) := by
        refine (measure_mono hsection_sub).trans
          (hCr t ht t' ht' hne hshort a ha0 ha1 b hb0 hb1 z)
      exact measureReal_le_of_le_ofReal (by positivity) hle
    have hmin_le : min (Cc * min (a ^ 3) (b ^ 3))
        (Cr * (a ^ 3 * b ^ 3 / |t' - t| ^ 3)) ≤
        C0 * min (a ^ 3) (min (b ^ 3) (a ^ 3 * b ^ 3 / |t' - t| ^ 3)) := by
      rw [← min_assoc]
      rcases le_total (min (a ^ 3) (b ^ 3)) (a ^ 3 * b ^ 3 / |t' - t| ^ 3) with hle | hle
      · rw [min_eq_left hle]
        calc min (Cc * min (a ^ 3) (b ^ 3)) (Cr * (a ^ 3 * b ^ 3 / |t' - t| ^ 3))
            ≤ Cc * min (a ^ 3) (b ^ 3) := min_le_left _ _
          _ ≤ C0 * min (a ^ 3) (b ^ 3) :=
              mul_le_mul_of_nonneg_right hCcle (le_min (by positivity) (by positivity))
      · rw [min_eq_right hle]
        calc min (Cc * min (a ^ 3) (b ^ 3)) (Cr * (a ^ 3 * b ^ 3 / |t' - t| ^ 3))
            ≤ Cr * (a ^ 3 * b ^ 3 / |t' - t| ^ 3) := min_le_right _ _
          _ ≤ C0 * (a ^ 3 * b ^ 3 / |t' - t| ^ 3) :=
              mul_le_mul_of_nonneg_right hCrle (by positivity)
    exact le_trans (le_min hreal_cube hreal_ratio) hmin_le
  -- bound the integral of F r * F r'
  have hint_F_bound : ∀ r ∈ softTimeInterval T0, ∀ r' ∈ softTimeInterval T0,
      r ≠ r' → L * |r - r'| ^ 2 ≤ 1 → ∀ z : Phase,
      ∫ z' : Phase, F r (z, z') * F r' (z, z') ∂μ0 ≤
        1 + 16 * C0 + C0 * (1536 / (R + |r - r'|)) := by
    intro r hr r' hr' hne hshort z
    set hval : ℝ := |r - r'| with hhdef
    have hhpos : 0 < hval := abs_pos.mpr (sub_ne_zero.mpr hne)
    have hshort' : L * |r' - r| ^ 2 ≤ 1 := by
      have : |r' - r| = |r - r'| := abs_sub_comm _ _
      rw [this]
      exact hshort
    let farR : Phase → ℝ := fun z' => far r (z, z')
    let farR' : Phase → ℝ := fun z' => far r' (z, z')
    let GR : Phase → ℝ := fun z' => ∑ j ∈ Finset.range J, c j * sh r j (z, z')
    let GR' : Phase → ℝ := fun z' => ∑ j ∈ Finset.range J, c j * sh r' j (z, z')
    have hfarR_meas : Measurable farR :=
      (hfar_fun_meas r hr).comp (measurable_const.prodMk measurable_id)
    have hfarR'_meas : Measurable farR' :=
      (hfar_fun_meas r' hr').comp (measurable_const.prodMk measurable_id)
    have hshR_meas : ∀ j, Measurable (fun z' : Phase => sh r j (z, z')) :=
      fun j => (hsh_fun_meas r hr j).comp (measurable_const.prodMk measurable_id)
    have hshR'_meas : ∀ j, Measurable (fun z' : Phase => sh r' j (z, z')) :=
      fun j => (hsh_fun_meas r' hr' j).comp (measurable_const.prodMk measurable_id)
    have hGR_meas : Measurable GR :=
      Finset.measurable_sum _ fun j _ => measurable_const.mul (hshR_meas j)
    have hGR'_meas : Measurable GR' :=
      Finset.measurable_sum _ fun j _ => measurable_const.mul (hshR'_meas j)
    have hfarR_val : ∀ z', 0 ≤ farR z' ∧ farR z' ≤ 1 := by
      intro z'
      have hnn : 0 ≤ farR z' := indicator_nonneg_real _
      have hle1 : farR z' ≤ 1 := by
        by_cases hz : (z, z') ∈ {q : Phase × Phase | 1 < relDistance Φ r q}
        · simp [farR, far, Set.indicator_of_mem hz]
        · simp [farR, far, Set.indicator_of_notMem hz]
      exact ⟨hnn, hle1⟩
    have hfarR'_val : ∀ z', 0 ≤ farR' z' ∧ farR' z' ≤ 1 := by
      intro z'
      have hnn : 0 ≤ farR' z' := indicator_nonneg_real _
      have hle1 : farR' z' ≤ 1 := by
        by_cases hz : (z, z') ∈ {q : Phase × Phase | 1 < relDistance Φ r' q}
        · simp [farR', far, Set.indicator_of_mem hz]
        · simp [farR', far, Set.indicator_of_notMem hz]
      exact ⟨hnn, hle1⟩
    set Ssum : ℝ := ∑ j ∈ Finset.range J, c j
    have hSsum0 : 0 ≤ Ssum := Finset.sum_nonneg fun j _ => by positivity
    have hGR_val : ∀ z', 0 ≤ GR z' ∧ GR z' ≤ Ssum := by
      intro z'
      constructor
      · refine Finset.sum_nonneg fun j _ => mul_nonneg (by positivity) ?_
        exact indicator_nonneg_real _
      · refine Finset.sum_le_sum fun j _ => ?_
        have hj1 : sh r j (z, z') ≤ 1 := by
          by_cases hz : (z, z') ∈ shellSet Φ (dyadRadius j) r
          · simp [sh, Set.indicator_of_mem hz]
          · simp [sh, Set.indicator_of_notMem hz]
        calc c j * sh r j (z, z') ≤ c j * 1 :=
              mul_le_mul_of_nonneg_left hj1 (by positivity)
          _ = c j := mul_one _
    have hGR'_val : ∀ z', 0 ≤ GR' z' ∧ GR' z' ≤ Ssum := by
      intro z'
      constructor
      · refine Finset.sum_nonneg fun j _ => mul_nonneg (by positivity) ?_
        exact indicator_nonneg_real _
      · refine Finset.sum_le_sum fun j _ => ?_
        have hj1 : sh r' j (z, z') ≤ 1 := by
          by_cases hz : (z, z') ∈ shellSet Φ (dyadRadius j) r'
          · simp [sh, Set.indicator_of_mem hz]
          · simp [sh, Set.indicator_of_notMem hz]
        calc c j * sh r' j (z, z') ≤ c j * 1 :=
              mul_le_mul_of_nonneg_left hj1 (by positivity)
          _ = c j := mul_one _
    -- integrability helper
    have int_of_bound : ∀ (C : ℝ) {f : Phase → ℝ} (hm : Measurable f) (hC0 : 0 ≤ C)
        (hb : ∀ z', |f z'| ≤ C), Integrable f μ0 := by
      intro C f hm hC0 hb
      exact Integrable.of_bound hm.aestronglyMeasurable C
        (Filter.Eventually.of_forall fun z' => by rw [Real.norm_eq_abs]; exact hb z')
    have hfarR_int : Integrable farR μ0 :=
      int_of_bound 1 hfarR_meas (by norm_num) (fun z' => by
        have h := hfarR_val z'; rw [abs_of_nonneg h.1]; exact h.2)
    have hfarR'_int : Integrable farR' μ0 :=
      int_of_bound 1 hfarR'_meas (by norm_num) (fun z' => by
        have h := hfarR'_val z'; rw [abs_of_nonneg h.1]; exact h.2)
    have hGR_int : Integrable GR μ0 :=
      int_of_bound Ssum hGR_meas hSsum0 (fun z' => by
        have h := hGR_val z'; rw [abs_of_nonneg h.1]; exact h.2)
    have hGR'_int : Integrable GR' μ0 :=
      int_of_bound Ssum hGR'_meas hSsum0 (fun z' => by
        have h := hGR'_val z'; rw [abs_of_nonneg h.1]; exact h.2)
    have hsh_int : ∀ j : ℕ, Integrable (fun z' : Phase => sh r j (z, z')) μ0 := by
      intro j
      refine int_of_bound 1 (hshR_meas j) (by norm_num) fun z' => ?_
      have hnn : 0 ≤ sh r j (z, z') := indicator_nonneg_real _
      have hle1 : sh r j (z, z') ≤ 1 := by
        by_cases hz : (z, z') ∈ shellSet Φ (dyadRadius j) r
        · simp [sh, Set.indicator_of_mem hz]
        · simp [sh, Set.indicator_of_notMem hz]
      rw [abs_of_nonneg hnn]; exact hle1
    have hsh'_int : ∀ j : ℕ, Integrable (fun z' : Phase => sh r' j (z, z')) μ0 := by
      intro j
      refine int_of_bound 1 (hshR'_meas j) (by norm_num) fun z' => ?_
      have hnn : 0 ≤ sh r' j (z, z') := indicator_nonneg_real _
      have hle1 : sh r' j (z, z') ≤ 1 := by
        by_cases hz : (z, z') ∈ shellSet Φ (dyadRadius j) r'
        · simp [sh, Set.indicator_of_mem hz]
        · simp [sh, Set.indicator_of_notMem hz]
      rw [abs_of_nonneg hnn]; exact hle1
    have hF_eq_point : ∀ z', F r (z,z') * F r' (z,z') =
        farR z' * farR' z' + farR z' * GR' z' + GR z' * farR' z' + GR z' * GR' z' := by
      intro z'
      simp only [F, farR, farR', GR, GR']
      ring
    have hfar_far_eq : ∫ z' : Phase, farR z' * farR' z' ∂μ0 =
        ∫ z' : Phase, (Set.indicator {q : Phase × Phase | 1 < relDistance Φ r q}
          (fun _ => (1 : ℝ)) (z, z')) *
          (Set.indicator {q : Phase × Phase | 1 < relDistance Φ r' q}
          (fun _ => (1 : ℝ)) (z, z')) ∂μ0 := rfl
    have hint_far_far : ∫ z' : Phase, farR z' * farR' z' ∂μ0 ≤ 1 := by
      have hmeas_far : Measurable (fun z' : Phase => farR z' * farR' z') :=
        hfarR_meas.mul hfarR'_meas
      have hint : Integrable (fun z' : Phase => farR z' * farR' z') μ0 := by
        refine int_of_bound 1 hmeas_far (by norm_num) fun z' => ?_
        have h1 := hfarR_val z'
        have h2 := hfarR'_val z'
        rw [abs_of_nonneg (mul_nonneg h1.1 h2.1)]
        nlinarith [h1.1, h1.2, h2.1, h2.2]
      calc ∫ z' : Phase, farR z' * farR' z' ∂μ0
          ≤ ∫ _ : Phase, (1 : ℝ) ∂μ0 := by
            refine integral_mono_ae hint (integrable_const 1)
              (Filter.Eventually.of_forall fun z' => ?_)
            have h1 := hfarR_val z'
            have h2 := hfarR'_val z'
            nlinarith [h1.1, h1.2, h2.1, h2.2]
        _ = 1 := by simp [μ0]
    have hint_far_GR : ∫ z' : Phase, farR z' * GR' z' ∂μ0 ≤ 8 * C0 := by
      have hGR'_eq : GR' = fun z' => ∑ j ∈ Finset.range J, c j * sh r' j (z, z') := rfl
      have hprod_eq : (fun z' : Phase => farR z' * GR' z') =
          fun z' => ∑ j ∈ Finset.range J, c j * (farR z' * sh r' j (z, z')) := by
        funext z'
        rw [hGR'_eq]
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        ring
      have hint_terms : ∀ j ∈ Finset.range J,
          Integrable (fun z' : Phase => c j * (farR z' * sh r' j (z, z'))) μ0 := by
        intro j _
        refine int_of_bound (c j) ((hfarR_meas.mul (hshR'_meas j)).const_mul _) (by positivity) fun z' => ?_
        have h1 := hfarR_val z'
        have h2 := hsh'_int j -- bound 1
        have hsh_le : |sh r' j (z, z')| ≤ 1 := by
          have hnn : 0 ≤ sh r' j (z, z') := indicator_nonneg_real _
          have hle1 : sh r' j (z, z') ≤ 1 := by
            by_cases hz : (z, z') ∈ shellSet Φ (dyadRadius j) r'
            · simp [sh, Set.indicator_of_mem hz]
            · simp [sh, Set.indicator_of_notMem hz]
          rw [abs_of_nonneg hnn]; exact hle1
        rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ c j)]
        have hfar_abs : |farR z'| ≤ 1 := by
          rw [abs_of_nonneg h1.1]; exact h1.2
        have hsh_abs : |sh r' j (z, z')| ≤ 1 := hsh_le
        calc c j * (|farR z'| * |sh r' j (z, z')|)
            ≤ c j * (1 * 1) := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              exact mul_le_mul hfar_abs hsh_abs (abs_nonneg _) (by norm_num)
          _ = c j := by ring
      have hint_sum_eq : ∫ z' : Phase, (∑ j ∈ Finset.range J,
            c j * (farR z' * sh r' j (z, z'))) ∂μ0 =
          ∑ j ∈ Finset.range J,
            ∫ z' : Phase, c j * (farR z' * sh r' j (z, z')) ∂μ0 :=
        integral_finsetSum (Finset.range J) (fun j hj => hint_terms j hj)
      have hterm_le : ∀ j ∈ Finset.range J,
          ∫ z' : Phase, c j * (farR z' * sh r' j (z, z')) ∂μ0 ≤
            Cb * c j * (dyadRadius j) ^ 3 := by
        intro j _
        have hpt : ∀ z', c j * (farR z' * sh r' j (z, z')) ≤
            c j * sh r' j (z, z') := by
          intro z'
          have h1 := hfarR_val z'
          have hsh0 : 0 ≤ sh r' j (z, z') := indicator_nonneg_real _
          have := mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hsh0 h1.2) (by positivity : 0 ≤ c j)
          simpa [mul_assoc] using this
        have hle_int : ∫ z' : Phase, c j * (farR z' * sh r' j (z, z')) ∂μ0 ≤
            ∫ z' : Phase, c j * sh r' j (z, z') ∂μ0 := by
          refine integral_mono_ae (hint_terms j (by assumption)) ?_ (Filter.Eventually.of_forall hpt)
          refine int_of_bound (c j) ((hshR'_meas j).const_mul _) (by positivity) fun z' => ?_
          have hnn : 0 ≤ sh r' j (z, z') := indicator_nonneg_real _
          have hle1 : sh r' j (z, z') ≤ 1 := by
            by_cases hz : (z, z') ∈ shellSet Φ (dyadRadius j) r'
            · simp [sh, Set.indicator_of_mem hz]
            · simp [sh, Set.indicator_of_notMem hz]
          rw [abs_mul, abs_of_nonneg (by positivity), abs_of_nonneg hnn]
          calc c j * sh r' j (z, z') ≤ c j * 1 :=
                mul_le_mul_of_nonneg_left hle1 (by positivity)
            _ = c j := mul_one _
        have hconst_int : ∫ z' : Phase, c j * sh r' j (z, z') ∂μ0 =
            c j * ∫ z' : Phase, sh r' j (z, z') ∂μ0 :=
          integral_const_mul (c j) _
        have hshint_val : ∫ z' : Phase, sh r' j (z, z') ∂μ0 =
            μ0.real {z' : Phase | (z, z') ∈ shellSet Φ (dyadRadius j) r'} :=
          integral_section_indicator_eq (hsh_meas r' hr' j) z
        have hbound_sh := hsh_sec_le r' hr' j z
        have hcj0 : 0 ≤ c j := by positivity
        calc ∫ z' : Phase, c j * (farR z' * sh r' j (z, z')) ∂μ0
            ≤ ∫ z' : Phase, c j * sh r' j (z, z') ∂μ0 := hle_int
          _ = c j * μ0.real {z' : Phase | (z, z') ∈ shellSet Φ (dyadRadius j) r'} := by
              rw [hconst_int, hshint_val]
          _ ≤ c j * (Cb * (dyadRadius j) ^ 3) :=
              mul_le_mul_of_nonneg_left hbound_sh hcj0
          _ = Cb * c j * (dyadRadius j) ^ 3 := by ring
      have hsum_bound : ∑ j ∈ Finset.range J, Cb * c j * (dyadRadius j) ^ 3 ≤ 8 * Cb := by
        have hterm : ∀ j : ℕ, c j * (dyadRadius j) ^ 3 = 4 * dyadRadius j := by
          intro j
          have h := svb_pow4_mul_dyad_cube j
          calc c j * (dyadRadius j) ^ 3 = (4 : ℝ) ^ (j + 1) * (dyadRadius j) ^ 3 := rfl
            _ = 4 * dyadRadius j := h
        have hsum_eq : ∑ j ∈ Finset.range J, Cb * c j * (dyadRadius j) ^ 3 =
            Cb * ∑ j ∈ Finset.range J, 4 * dyadRadius j := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro j _
          rw [mul_assoc, hterm j]
        rw [hsum_eq]
        have hsum_range : ∑ j ∈ Finset.range J, dyadRadius j ≤ 2 := by
          have h := svb_sum_dyad_Ico_le 0 J
          have hIco : Finset.Ico 0 J = Finset.range J := by
            ext k; simp
          rw [hIco] at h
          simpa [dyadRadius] using h
        have hsum4 : ∑ j ∈ Finset.range J, 4 * dyadRadius j =
            4 * ∑ j ∈ Finset.range J, dyadRadius j := by rw [Finset.mul_sum]
        calc Cb * ∑ j ∈ Finset.range J, 4 * dyadRadius j
            = Cb * (4 * ∑ j ∈ Finset.range J, dyadRadius j) := by rw [hsum4]
          _ ≤ Cb * (4 * 2) := by
              have := mul_le_mul_of_nonneg_left hsum_range (by norm_num : (0:ℝ) ≤ 4)
              exact mul_le_mul_of_nonneg_left this hCb0
          _ = 8 * Cb := by ring
      calc ∫ z' : Phase, farR z' * GR' z' ∂μ0
          = ∫ z' : Phase, (∑ j ∈ Finset.range J,
              c j * (farR z' * sh r' j (z, z'))) ∂μ0 := by rw [hprod_eq]
        _ = ∑ j ∈ Finset.range J,
              ∫ z' : Phase, c j * (farR z' * sh r' j (z, z')) ∂μ0 := hint_sum_eq
        _ ≤ ∑ j ∈ Finset.range J, Cb * c j * (dyadRadius j) ^ 3 :=
              Finset.sum_le_sum hterm_le
        _ ≤ 8 * Cb := hsum_bound
        _ ≤ 8 * C0 := mul_le_mul_of_nonneg_left hCb_le (by norm_num)
    have hint_GR_far : ∫ z' : Phase, GR z' * farR' z' ∂μ0 ≤ 8 * C0 := by
      have hGR_eq : GR = fun z' => ∑ j ∈ Finset.range J, c j * sh r j (z, z') := rfl
      have hprod_eq : (fun z' : Phase => GR z' * farR' z') =
          fun z' => ∑ j ∈ Finset.range J, c j * (sh r j (z, z') * farR' z') := by
        funext z'
        rw [hGR_eq]
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro j _
        ring
      have hint_terms : ∀ j ∈ Finset.range J,
          Integrable (fun z' : Phase => c j * (sh r j (z, z') * farR' z')) μ0 := by
        intro j _
        refine int_of_bound (c j) (((hshR_meas j).mul hfarR'_meas).const_mul _) (by positivity) fun z' => ?_
        have h2 := hfarR'_val z'
        have hsh_abs : |sh r j (z, z')| ≤ 1 := by
          have hnn : 0 ≤ sh r j (z, z') := indicator_nonneg_real _
          have hle1 : sh r j (z, z') ≤ 1 := by
            by_cases hz : (z, z') ∈ shellSet Φ (dyadRadius j) r
            · simp [sh, Set.indicator_of_mem hz]
            · simp [sh, Set.indicator_of_notMem hz]
          rw [abs_of_nonneg hnn]; exact hle1
        have hfar_abs : |farR' z'| ≤ 1 := by rw [abs_of_nonneg h2.1]; exact h2.2
        rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ c j)]
        calc c j * (|sh r j (z, z')| * |farR' z'|)
            ≤ c j * (1 * 1) := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              exact mul_le_mul hsh_abs hfar_abs (abs_nonneg _) (by norm_num)
          _ = c j := by ring
      have hint_sum_eq : ∫ z' : Phase, (∑ j ∈ Finset.range J,
            c j * (sh r j (z, z') * farR' z')) ∂μ0 =
          ∑ j ∈ Finset.range J,
            ∫ z' : Phase, c j * (sh r j (z, z') * farR' z') ∂μ0 :=
        integral_finsetSum (Finset.range J) (fun j hj => hint_terms j hj)
      have hterm_le : ∀ j ∈ Finset.range J,
          ∫ z' : Phase, c j * (sh r j (z, z') * farR' z') ∂μ0 ≤
            Cb * c j * (dyadRadius j) ^ 3 := by
        intro j _
        have hint_sh : Integrable (fun z' : Phase => c j * sh r j (z, z')) μ0 := by
          refine int_of_bound (c j) ((hshR_meas j).const_mul _) (by positivity) fun z' => ?_
          have hnn : 0 ≤ sh r j (z, z') := indicator_nonneg_real _
          have hle1 : sh r j (z, z') ≤ 1 := by
            by_cases hz : (z, z') ∈ shellSet Φ (dyadRadius j) r
            · simp [sh, Set.indicator_of_mem hz]
            · simp [sh, Set.indicator_of_notMem hz]
          rw [abs_mul, abs_of_nonneg (by positivity), abs_of_nonneg hnn]
          calc c j * sh r j (z, z') ≤ c j * 1 := mul_le_mul_of_nonneg_left hle1 (by positivity)
            _ = c j := mul_one _
        have hle_int : ∫ z' : Phase, c j * (sh r j (z, z') * farR' z') ∂μ0 ≤
            ∫ z' : Phase, c j * sh r j (z, z') ∂μ0 := by
          refine integral_mono_ae (hint_terms j (by assumption)) hint_sh
            (Filter.Eventually.of_forall fun z' => ?_)
          have h2 := hfarR'_val z'
          have hsh0 : 0 ≤ sh r j (z, z') := indicator_nonneg_real _
          calc c j * (sh r j (z, z') * farR' z')
              ≤ c j * (sh r j (z, z') * 1) := by
                refine mul_le_mul_of_nonneg_left ?_ (by positivity)
                exact mul_le_mul_of_nonneg_left h2.2 hsh0
            _ = c j * sh r j (z, z') := by ring
        have hconst_int : ∫ z' : Phase, c j * sh r j (z, z') ∂μ0 =
            c j * ∫ z' : Phase, sh r j (z, z') ∂μ0 := integral_const_mul _ _
        have hshint_val : ∫ z' : Phase, sh r j (z, z') ∂μ0 =
            μ0.real {z' : Phase | (z, z') ∈ shellSet Φ (dyadRadius j) r} :=
          integral_section_indicator_eq (hsh_meas r hr j) z
        have hcj0 : 0 ≤ c j := by positivity
        calc ∫ z' : Phase, c j * (sh r j (z, z') * farR' z') ∂μ0
            ≤ ∫ z' : Phase, c j * sh r j (z, z') ∂μ0 := hle_int
          _ = c j * μ0.real {z' : Phase | (z, z') ∈ shellSet Φ (dyadRadius j) r} := by
              rw [hconst_int, hshint_val]
          _ ≤ c j * (Cb * (dyadRadius j) ^ 3) :=
              mul_le_mul_of_nonneg_left (hsh_sec_le r hr j z) hcj0
          _ = Cb * c j * (dyadRadius j) ^ 3 := by ring
      have hsum_bound : ∑ j ∈ Finset.range J, Cb * c j * (dyadRadius j) ^ 3 ≤ 8 * Cb := by
        have hterm : ∀ j : ℕ, c j * (dyadRadius j) ^ 3 = 4 * dyadRadius j := by
          intro j
          have h := svb_pow4_mul_dyad_cube j
          calc c j * (dyadRadius j) ^ 3 = (4 : ℝ) ^ (j + 1) * (dyadRadius j) ^ 3 := rfl
            _ = 4 * dyadRadius j := h
        have hsum_eq : ∑ j ∈ Finset.range J, Cb * c j * (dyadRadius j) ^ 3 =
            Cb * ∑ j ∈ Finset.range J, 4 * dyadRadius j := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro j _
          rw [mul_assoc, hterm j]
        rw [hsum_eq]
        have hsum_range : ∑ j ∈ Finset.range J, dyadRadius j ≤ 2 := by
          have h := svb_sum_dyad_Ico_le 0 J
          have hIco : Finset.Ico 0 J = Finset.range J := by
            ext k; simp
          rw [hIco] at h
          simpa [dyadRadius] using h
        have hsum4 : ∑ j ∈ Finset.range J, 4 * dyadRadius j =
            4 * ∑ j ∈ Finset.range J, dyadRadius j := by rw [Finset.mul_sum]
        calc Cb * ∑ j ∈ Finset.range J, 4 * dyadRadius j
            = Cb * (4 * ∑ j ∈ Finset.range J, dyadRadius j) := by rw [hsum4]
          _ ≤ Cb * (4 * 2) := by
              have := mul_le_mul_of_nonneg_left hsum_range (by norm_num : (0:ℝ) ≤ 4)
              exact mul_le_mul_of_nonneg_left this hCb0
          _ = 8 * Cb := by ring
      calc ∫ z' : Phase, GR z' * farR' z' ∂μ0
          = ∫ z' : Phase, (∑ j ∈ Finset.range J,
              c j * (sh r j (z, z') * farR' z')) ∂μ0 := by rw [hprod_eq]
        _ = ∑ j ∈ Finset.range J,
              ∫ z' : Phase, c j * (sh r j (z, z') * farR' z') ∂μ0 := hint_sum_eq
        _ ≤ ∑ j ∈ Finset.range J, Cb * c j * (dyadRadius j) ^ 3 :=
              Finset.sum_le_sum hterm_le
        _ ≤ 8 * Cb := hsum_bound
        _ ≤ 8 * C0 := mul_le_mul_of_nonneg_left hCb_le (by norm_num)
    have hint_GR_GR : ∫ z' : Phase, GR z' * GR' z' ∂μ0 ≤ C0 * (1536 / (R + hval)) := by
      have hGR_eq : GR = fun z' => ∑ j ∈ Finset.range J, c j * sh r j (z, z') := rfl
      have hGR'_eq : GR' = fun z' => ∑ j ∈ Finset.range J, c j * sh r' j (z, z') := rfl
      have hprod_eq : (fun z' : Phase => GR z' * GR' z') =
          fun z' => ∑ j ∈ Finset.range J, ∑ k ∈ Finset.range J,
            c j * c k * (sh r j (z, z') * sh r' k (z, z')) := by
        funext z'
        rw [hGR_eq, hGR'_eq, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro j _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k _
        ring
      have hint_terms : ∀ j ∈ Finset.range J, ∀ k ∈ Finset.range J,
          Integrable (fun z' : Phase =>
            c j * c k * (sh r j (z, z') * sh r' k (z, z'))) μ0 := by
        intro j _ k _
        refine int_of_bound (c j * c k) (((hshR_meas j).mul (hshR'_meas k)).const_mul _) (by positivity) fun z' => ?_
        have hsh1 : |sh r j (z, z')| ≤ 1 := by
          have hnn : 0 ≤ sh r j (z, z') := indicator_nonneg_real _
          have hle1 : sh r j (z, z') ≤ 1 := by
            by_cases hz : (z, z') ∈ shellSet Φ (dyadRadius j) r
            · simp [sh, Set.indicator_of_mem hz]
            · simp [sh, Set.indicator_of_notMem hz]
          rw [abs_of_nonneg hnn]; exact hle1
        have hsh2 : |sh r' k (z, z')| ≤ 1 := by
          have hnn : 0 ≤ sh r' k (z, z') := indicator_nonneg_real _
          have hle1 : sh r' k (z, z') ≤ 1 := by
            by_cases hz : (z, z') ∈ shellSet Φ (dyadRadius k) r'
            · simp [sh, Set.indicator_of_mem hz]
            · simp [sh, Set.indicator_of_notMem hz]
          rw [abs_of_nonneg hnn]; exact hle1
        rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ c j),
          abs_of_nonneg (by positivity : 0 ≤ c k)]
        calc c j * c k * (|sh r j (z, z')| * |sh r' k (z, z')|)
            ≤ c j * c k * (1 * 1) := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              exact mul_le_mul hsh1 hsh2 (abs_nonneg _) (by norm_num)
          _ = c j * c k := by ring
      have hinner_int : ∀ j ∈ Finset.range J,
          ∫ z' : Phase, (∑ k ∈ Finset.range J,
            c j * c k * (sh r j (z, z') * sh r' k (z, z'))) ∂μ0 =
          ∑ k ∈ Finset.range J, ∫ z' : Phase,
            c j * c k * (sh r j (z, z') * sh r' k (z, z')) ∂μ0 := by
        intro j hj
        exact integral_finsetSum (Finset.range J) (fun k hk => hint_terms j hj k hk)
      have houter_int : ∫ z' : Phase, (∑ j ∈ Finset.range J, ∑ k ∈ Finset.range J,
            c j * c k * (sh r j (z, z') * sh r' k (z, z'))) ∂μ0 =
          ∑ j ∈ Finset.range J, ∑ k ∈ Finset.range J,
            ∫ z' : Phase, c j * c k * (sh r j (z, z') * sh r' k (z, z')) ∂μ0 := by
        rw [integral_finsetSum (Finset.range J)]
        · apply Finset.sum_congr rfl
          intro j hj
          exact hinner_int j hj
        · intro j hj
          exact integrable_finsetSum (Finset.range J) (fun k hk => hint_terms j hj k hk)
      have hterm_le : ∀ j ∈ Finset.range J, ∀ k ∈ Finset.range J,
          ∫ z' : Phase, c j * c k * (sh r j (z, z') * sh r' k (z, z')) ∂μ0 ≤
            c j * c k * (C0 * min ((dyadRadius j) ^ 3)
              (min ((dyadRadius k) ^ 3)
                ((dyadRadius j) ^ 3 * (dyadRadius k) ^ 3 / |r' - r| ^ 3))) := by
        intro j hj k hk
        have hconst_int : ∫ z' : Phase, c j * c k *
              (sh r j (z, z') * sh r' k (z, z')) ∂μ0 =
            c j * c k * ∫ z' : Phase, (sh r j (z, z') * sh r' k (z, z')) ∂μ0 := by
          rw [integral_const_mul]
        have hprod_ind : ∫ z' : Phase, (sh r j (z, z') * sh r' k (z, z')) ∂μ0 =
            μ0.real {z' : Phase | (z, z') ∈ shellSet Φ (dyadRadius j) r ∩
              shellSet Φ (dyadRadius k) r'} := by
          have hfun : (fun z' : Phase => sh r j (z, z') * sh r' k (z, z')) =
              Set.indicator {z' : Phase | (z, z') ∈ shellSet Φ (dyadRadius j) r ∩
                shellSet Φ (dyadRadius k) r'} (fun _ => (1 : ℝ)) := by
            funext z'
            simp only [sh, Set.indicator]
            by_cases h1 : (z, z') ∈ shellSet Φ (dyadRadius j) r <;>
              by_cases h2 : (z, z') ∈ shellSet Φ (dyadRadius k) r' <;>
              simp [h1, h2, Set.mem_inter_iff]
          rw [hfun, integral_indicator_one_eq]
          exact ((measurable_const.prodMk measurable_id)
            ((hsh_meas r hr j).inter (hsh_meas r' hr' k)))
        have hle_sec := hinter_sec_le r hr r' hr' hne hshort' j k z
        have hcj0 : 0 ≤ c j * c k := by positivity
        calc ∫ z' : Phase, c j * c k * (sh r j (z, z') * sh r' k (z, z')) ∂μ0
            = c j * c k * μ0.real {z' : Phase | (z, z') ∈ shellSet Φ (dyadRadius j) r ∩
                shellSet Φ (dyadRadius k) r'} := by rw [hconst_int, hprod_ind]
          _ ≤ c j * c k * (C0 * min ((dyadRadius j) ^ 3)
                (min ((dyadRadius k) ^ 3)
                  ((dyadRadius j) ^ 3 * (dyadRadius k) ^ 3 / |r' - r| ^ 3))) :=
              mul_le_mul_of_nonneg_left hle_sec hcj0
      have hdouble : ∑ j ∈ Finset.range J, ∑ k ∈ Finset.range J,
            c j * c k * min ((dyadRadius j) ^ 3)
              (min ((dyadRadius k) ^ 3)
                ((dyadRadius j) ^ 3 * (dyadRadius k) ^ 3 / |r' - r| ^ 3)) ≤
            1536 / (R + |r' - r|) := by
        have hhpos_abs : 0 < |r' - r| := by rw [abs_sub_comm]; exact hhpos
        have h := svb_dyadic_double_sum_bound (d := R) (h := |r' - r|)
          hR0 hhpos_abs J hJ hJge
        have hLHS : ∑ j ∈ Finset.range J, ∑ k ∈ Finset.range J,
              c j * c k * min ((dyadRadius j) ^ 3)
                (min ((dyadRadius k) ^ 3)
                  ((dyadRadius j) ^ 3 * (dyadRadius k) ^ 3 / |r' - r| ^ 3)) =
            ∑ j ∈ Finset.range J, ∑ k ∈ Finset.range J,
              (4 : ℝ) ^ (j + 1) * ((4 : ℝ) ^ (k + 1) *
                min ((dyadRadius j) ^ 3)
                  (min ((dyadRadius k) ^ 3)
                    ((dyadRadius j) ^ 3 * (dyadRadius k) ^ 3 / |r' - r| ^ 3))) := by
          apply Finset.sum_congr rfl; intro j _
          apply Finset.sum_congr rfl; intro k _
          simp only [c]
          ring
        rw [hLHS]
        exact h
      calc ∫ z' : Phase, GR z' * GR' z' ∂μ0
          = ∫ z' : Phase, (∑ j ∈ Finset.range J, ∑ k ∈ Finset.range J,
              c j * c k * (sh r j (z, z') * sh r' k (z, z'))) ∂μ0 := by rw [hprod_eq]
        _ = ∑ j ∈ Finset.range J, ∑ k ∈ Finset.range J,
              ∫ z' : Phase, c j * c k * (sh r j (z, z') * sh r' k (z, z')) ∂μ0 :=
            houter_int
        _ ≤ ∑ j ∈ Finset.range J, ∑ k ∈ Finset.range J,
              c j * c k * (C0 * min ((dyadRadius j) ^ 3)
                (min ((dyadRadius k) ^ 3)
                  ((dyadRadius j) ^ 3 * (dyadRadius k) ^ 3 / |r' - r| ^ 3))) := by
            apply Finset.sum_le_sum; intro j hj
            apply Finset.sum_le_sum; intro k hk
            exact hterm_le j hj k hk
        _ = C0 * (∑ j ∈ Finset.range J, ∑ k ∈ Finset.range J,
              c j * c k * min ((dyadRadius j) ^ 3)
                (min ((dyadRadius k) ^ 3)
                  ((dyadRadius j) ^ 3 * (dyadRadius k) ^ 3 / |r' - r| ^ 3))) := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl; intro j _
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl; intro k _
            ring
        _ ≤ C0 * (1536 / (R + hval)) :=
            mul_le_mul_of_nonneg_left (by simpa [hval, abs_sub_comm] using hdouble) hC00
    -- combine the four pieces
    have hF_int_eq : ∫ z' : Phase, F r (z, z') * F r' (z, z') ∂μ0 =
        (∫ z' : Phase, farR z' * farR' z' ∂μ0) +
          (∫ z' : Phase, farR z' * GR' z' ∂μ0) +
          (∫ z' : Phase, GR z' * farR' z' ∂μ0) +
          (∫ z' : Phase, GR z' * GR' z' ∂μ0) := by
      have hcongr : ∫ z' : Phase, F r (z, z') * F r' (z, z') ∂μ0 =
          ∫ z' : Phase, (farR z' * farR' z' + farR z' * GR' z' +
            GR z' * farR' z' + GR z' * GR' z') ∂μ0 :=
        integral_congr_ae (Filter.Eventually.of_forall fun z' => hF_eq_point z')
      rw [hcongr]
      have hregroup : (fun z' : Phase => farR z' * farR' z' + farR z' * GR' z' +
            GR z' * farR' z' + GR z' * GR' z') =
          fun z' => (farR z' * farR' z' + farR z' * GR' z') +
            (GR z' * farR' z' + GR z' * GR' z') := by
        funext z'; ring
      rw [hregroup]
      have int1 : Integrable (fun z' : Phase => farR z' * farR' z') μ0 := by
        refine int_of_bound 1 (hfarR_meas.mul hfarR'_meas) (by norm_num) fun z' => ?_
        have h1 := hfarR_val z'; have h2 := hfarR'_val z'
        rw [abs_of_nonneg (mul_nonneg h1.1 h2.1)]
        nlinarith [h1.1, h1.2, h2.1, h2.2]
      have int2 : Integrable (fun z' : Phase => farR z' * GR' z') μ0 := by
        refine int_of_bound Ssum (hfarR_meas.mul hGR'_meas) hSsum0 (fun z' => ?_)
        have h1 := hfarR_val z'; have h2 := hGR'_val z'
        rw [abs_of_nonneg (mul_nonneg h1.1 h2.1)]
        calc farR z' * GR' z' ≤ 1 * Ssum :=
              mul_le_mul h1.2 h2.2 h2.1 (by norm_num)
          _ = Ssum := one_mul _
      have int3 : Integrable (fun z' : Phase => GR z' * farR' z') μ0 := by
        refine int_of_bound Ssum (hGR_meas.mul hfarR'_meas) hSsum0 (fun z' => ?_)
        have h1 := hGR_val z'; have h2 := hfarR'_val z'
        rw [abs_of_nonneg (mul_nonneg h1.1 h2.1)]
        calc GR z' * farR' z' ≤ Ssum * 1 :=
              mul_le_mul h1.2 h2.2 h2.1 hSsum0
          _ = Ssum := mul_one _
      have int4 : Integrable (fun z' : Phase => GR z' * GR' z') μ0 := by
        refine int_of_bound (Ssum ^ 2) (hGR_meas.mul hGR'_meas) (by positivity) (fun z' => ?_)
        have h1 := hGR_val z'; have h2 := hGR'_val z'
        rw [abs_of_nonneg (mul_nonneg h1.1 h2.1)]
        calc GR z' * GR' z' ≤ Ssum * Ssum :=
              mul_le_mul h1.2 h2.2 h2.1 hSsum0
          _ = Ssum ^ 2 := by ring
      have h12 : ∫ z' : Phase, (farR z' * farR' z' + farR z' * GR' z') ∂μ0 =
          ∫ z' : Phase, farR z' * farR' z' ∂μ0 +
            ∫ z' : Phase, farR z' * GR' z' ∂μ0 := integral_add int1 int2
      have h34 : ∫ z' : Phase, (GR z' * farR' z' + GR z' * GR' z') ∂μ0 =
          ∫ z' : Phase, GR z' * farR' z' ∂μ0 +
            ∫ z' : Phase, GR z' * GR' z' ∂μ0 := integral_add int3 int4
      have hrhs : (∫ z' : Phase, farR z' * farR' z' ∂μ0) +
            (∫ z' : Phase, farR z' * GR' z' ∂μ0) +
            (∫ z' : Phase, GR z' * farR' z' ∂μ0) +
            (∫ z' : Phase, GR z' * GR' z' ∂μ0) =
          ((∫ z' : Phase, farR z' * farR' z' ∂μ0) +
            (∫ z' : Phase, farR z' * GR' z' ∂μ0)) +
            ((∫ z' : Phase, GR z' * farR' z' ∂μ0) +
              (∫ z' : Phase, GR z' * GR' z' ∂μ0)) := by ring
      rw [hrhs, ← h12, ← h34]
      exact integral_add (int1.add int2) (int3.add int4)
    rw [hF_int_eq]
    have hsum_le : (∫ z' : Phase, farR z' * farR' z' ∂μ0) +
          (∫ z' : Phase, farR z' * GR' z' ∂μ0) +
          (∫ z' : Phase, GR z' * farR' z' ∂μ0) +
          (∫ z' : Phase, GR z' * GR' z' ∂μ0) ≤
        1 + 16 * C0 + C0 * (1536 / (R + hval)) := by
      have h1 := hint_far_far
      have h2 := hint_far_GR
      have h3 := hint_GR_far
      have h4 := hint_GR_GR
      have hval_eq : |r - r'| = hval := rfl
      linarith [h1, h2, h3, h4]
    simpa [hval] using hsum_le
  -- pointwise product estimate and final integration, for all orientations
  have int_of_bound' : ∀ (C : ℝ) {g : Phase → ℝ} (_hm : Measurable g) (_hC0 : 0 ≤ C)
      (_hb : ∀ z', |g z'| ≤ C), Integrable g μ0 := by
    intro C g hm hC0 hb
    exact Integrable.of_bound hm.aestronglyMeasurable C
      (Filter.Eventually.of_forall fun z' => by rw [Real.norm_eq_abs]; exact hb z')
  intro r hr r' hr' hne hshort b1 b2 z
  set hval : ℝ := |r - r'| with hhdef
  have hhpos : 0 < hval := abs_pos.mpr (sub_ne_zero.mpr hne)
  have hshort' : L * |r' - r| ^ 2 ≤ 1 := by
    rw [abs_sub_comm]; exact hshort
  -- symmetry of the geometric majorant `F`
  have hFsym : ∀ t ∈ softTimeInterval T0, ∀ z z' : Phase,
      F t (z, z') = F t (z', z) := by
    intro t ht z z'
    have hrel_sym : relDistance Φ t (z, z') = relDistance Φ t (z', z) := by
      simp [relDistance, relPosition, norm_sub_rev]
    have hfar : far t (z, z') = far t (z', z) := by
      unfold far
      by_cases h : 1 < relDistance Φ t (z, z')
      · have h' : 1 < relDistance Φ t (z', z) := by rwa [← hrel_sym]
        simp [Set.indicator, h, h']
      · have h' : ¬ 1 < relDistance Φ t (z', z) := by rwa [← hrel_sym]
        simp [Set.indicator, h, h']
    have hsh : ∀ j : ℕ, sh t j (z, z') = sh t j (z', z) := by
      intro j
      unfold sh shellSet
      by_cases h : dyadRadius j / 2 < relDistance Φ t (z, z') ∧
          relDistance Φ t (z, z') ≤ dyadRadius j
      · have h' : dyadRadius j / 2 < relDistance Φ t (z', z) ∧
            relDistance Φ t (z', z) ≤ dyadRadius j := by
          rw [← hrel_sym]; exact h
        simp [Set.indicator, h, h']
      · have h' : ¬ (dyadRadius j / 2 < relDistance Φ t (z', z) ∧
            relDistance Φ t (z', z) ≤ dyadRadius j) := by
          rw [← hrel_sym]; exact h
        simp [Set.indicator, h, h']
    simp only [F]
    rw [hfar]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    rw [hsh j]
  -- pointwise bounds for raw kernels in both orientations
  have hraw_ff : ∀ z', |regRawPulledBackKernel χ R f Φ r z z'| ≤ B * F r (z,z') := by
    intro z'
    exact abs_regRaw_le_far_add_shells (f := f) (Φ := Φ) (χ := χ) hχ hR0 hJ hB0
      (fun z0 => hBscore r hr (Φ r 0 z0)) z z'
  have hraw_bf : ∀ z', |regRawPulledBackKernel χ R f Φ r z' z| ≤ B * F r (z,z') := by
    intro z'
    have h := abs_regRaw_le_far_add_shells (f := f) (Φ := Φ) (χ := χ) hχ hR0 hJ hB0
      (fun z0 => hBscore r hr (Φ r 0 z0)) z' z
    change |regRawPulledBackKernel χ R f Φ r z' z| ≤ B * F r (z', z) at h
    rw [hFsym r hr z' z] at h
    exact h
  have hraw'_ff : ∀ z', |regRawPulledBackKernel χ R f Φ r' z z'| ≤ B * F r' (z,z') := by
    intro z'
    exact abs_regRaw_le_far_add_shells (f := f) (Φ := Φ) (χ := χ) hχ hR0 hJ hB0
      (fun z0 => hBscore r' hr' (Φ r' 0 z0)) z z'
  have hraw'_bf : ∀ z', |regRawPulledBackKernel χ R f Φ r' z' z| ≤ B * F r' (z,z') := by
    intro z'
    have h := abs_regRaw_le_far_add_shells (f := f) (Φ := Φ) (χ := χ) hχ hR0 hJ hB0
      (fun z0 => hBscore r' hr' (Φ r' 0 z0)) z' z
    change |regRawPulledBackKernel χ R f Φ r' z' z| ≤ B * F r' (z', z) at h
    rw [hFsym r' hr' z' z] at h
    exact h
  -- general majorant-pair estimate
  have bound_pair : ∀ (g h : Phase → ℝ),
      Measurable g → Measurable h →
      (∀ z', |g z'| ≤ B * F r (z,z')) →
      (∀ z', |h z'| ≤ B * F r' (z,z')) →
      ∫ z' : Phase, |g z' * h z'| ∂μ0 ≤
        B ^ 2 * (1 + T0) * (1 + 2576 * max Cb (max Cc Cr)) / (R + |r - r'|) := by
    intro g h hg_meas hh_meas hg_bound hh_bound
    have hprod_point : ∀ z', |g z' * h z'| ≤ B ^ 2 * (F r (z,z') * F r' (z,z')) := by
      intro z'
      rw [abs_mul]
      have h1 := hg_bound z'
      have h2 := hh_bound z'
      have hF1 : 0 ≤ B * F r (z,z') := mul_nonneg hB0 (hF_nn r (z,z'))
      calc |g z'| * |h z'| ≤ (B * F r (z,z')) * (B * F r' (z,z')) :=
            mul_le_mul h1 h2 (abs_nonneg _) hF1
        _ = B ^ 2 * (F r (z,z') * F r' (z,z')) := by ring
    have hint_gh : Integrable (fun z' : Phase => g z' * h z') μ0 := by
      refine int_of_bound' (B ^ 2 * Msum ^ 2) (hg_meas.mul hh_meas) (by positivity) fun z' => ?_
      have hF1 := hF_bound r (z,z')
      have hF2 := hF_bound r' (z,z')
      have hFnn1 := hF_nn r (z,z')
      have hFnn2 := hF_nn r' (z,z')
      have hprod := hprod_point z'
      have hprod' : |g z' * h z'| ≤ B ^ 2 * (Msum * Msum) := by
        refine hprod.trans ?_
        refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg B)
        exact mul_le_mul hF1 hF2 hFnn2 hMsum0
      have hMeq : B ^ 2 * Msum ^ 2 = B ^ 2 * (Msum * Msum) := by ring
      rw [hMeq]
      exact hprod'
    have hFprod_meas : Measurable (fun z' : Phase => F r (z,z') * F r' (z,z')) :=
      ((hF_fun_meas r hr).comp (measurable_const.prodMk measurable_id)).mul
        ((hF_fun_meas r' hr').comp (measurable_const.prodMk measurable_id))
    have hint_Fprod : Integrable (fun z' : Phase => F r (z,z') * F r' (z,z')) μ0 := by
      refine int_of_bound' (Msum ^ 2) hFprod_meas (by positivity) fun z' => ?_
      have h1 := hF_bound r (z,z'); have h2 := hF_bound r' (z,z')
      have hnn1 := hF_nn r (z,z'); have hnn2 := hF_nn r' (z,z')
      rw [abs_of_nonneg (mul_nonneg hnn1 hnn2)]
      calc F r (z,z') * F r' (z,z') ≤ Msum * Msum := mul_le_mul h1 h2 hnn2 hMsum0
        _ = Msum ^ 2 := by ring
    have hint_gh_le : ∫ z' : Phase, |g z' * h z'| ∂μ0 ≤
        B ^ 2 * ∫ z' : Phase, F r (z,z') * F r' (z,z') ∂μ0 := by
      have hmono : ∫ z' : Phase, |g z' * h z'| ∂μ0 ≤
          ∫ z' : Phase, B ^ 2 * (F r (z,z') * F r' (z,z')) ∂μ0 := by
        refine integral_mono_ae (hint_gh.abs) (hint_Fprod.const_mul (B ^ 2))
          (Filter.Eventually.of_forall fun z' => hprod_point z')
      rwa [integral_const_mul] at hmono
    have hint_Fb := hint_F_bound r hr r' hr' hne hshort z
    refine hint_gh_le.trans ?_
    have hstep : B ^ 2 * ∫ z' : Phase, F r (z,z') * F r' (z,z') ∂μ0 ≤
        B ^ 2 * (1 + T0) * (1 + 2576 * C0) / (R + |r - r'|) := by
      have hh_le : |r - r'| ≤ T0 := by
        rw [abs_le]
        constructor <;> linarith [hr.1, hr.2, hr'.1, hr'.2]
      have hRh : 0 < R + |r - r'| := by linarith [hR0, abs_nonneg (r - r')]
      have hR_le : R ≤ 1 := le_of_lt hR1
      have hRhT : R + |r - r'| ≤ 1 + T0 := by linarith
      have hK : 1 + 16 * C0 + C0 * (1536 / (R + |r - r'|)) ≤
          (1 + T0) * (1 + 2576 * C0) / (R + |r - r'|) := by
        rw [le_div_iff₀ hRh]
        have h1 : (1 + 16 * C0) * (R + |r - r'|) ≤ (1 + 16 * C0) * (1 + T0) :=
          mul_le_mul_of_nonneg_left hRhT (by positivity)
        have h2 : C0 * (1536 / (R + |r - r'|)) * (R + |r - r'|) = 1536 * C0 := by
          field_simp [hRh.ne']
        have h3 : (1 + 16 * C0) * (1 + T0) + 1536 * C0 ≤
            (1 + T0) * (1 + 2576 * C0) := by
          have hT0nn : 0 ≤ T0 := le_of_lt hT0
          nlinarith [hC00, hT0nn]
        calc (1 + 16 * C0 + C0 * (1536 / (R + |r - r'|))) * (R + |r - r'|)
            = (1 + 16 * C0) * (R + |r - r'|) +
                C0 * (1536 / (R + |r - r'|)) * (R + |r - r'|) := by ring
          _ ≤ (1 + 16 * C0) * (1 + T0) + 1536 * C0 := by
              rw [h2]; exact add_le_add h1 le_rfl
          _ ≤ (1 + T0) * (1 + 2576 * C0) := h3
      calc B ^ 2 * ∫ z' : Phase, F r (z, z') * F r' (z, z') ∂μ0
          ≤ B ^ 2 * (1 + 16 * C0 + C0 * (1536 / (R + |r - r'|))) :=
            mul_le_mul_of_nonneg_left hint_Fb (sq_nonneg B)
        _ ≤ B ^ 2 * ((1 + T0) * (1 + 2576 * C0) / (R + |r - r'|)) :=
            mul_le_mul_of_nonneg_left hK (sq_nonneg B)
        _ = B ^ 2 * (1 + T0) * (1 + 2576 * C0) / (R + |r - r'|) := by ring
    simpa [C0, CV] using hstep
  -- assign measurability and apply to the requested orientations
  have hraw_ff_meas : Measurable (fun z' : Phase =>
      regRawPulledBackKernel χ R f Φ r z z') := by
    have hm := regRaw_measurable_time (f := f) (Φ := Φ) hbase hframe hT0 hχ hR0 hr
    have hzmap : Measurable (fun z' : Phase => (z, z')) := measurable_const.prodMk measurable_id
    have hcomp : Measurable (fun z' : Phase =>
        Function.uncurry (regRawPulledBackKernel χ R f Φ r) (z, z')) := hm.comp hzmap
    have hfun : (fun z' : Phase => regRawPulledBackKernel χ R f Φ r z z') =
        fun z' => Function.uncurry (regRawPulledBackKernel χ R f Φ r) (z, z') := by
      funext z'; rfl
    rw [hfun]; exact hcomp
  have hraw_bf_meas : Measurable (fun z' : Phase =>
      regRawPulledBackKernel χ R f Φ r z' z) := by
    have hm := regRaw_measurable_time (f := f) (Φ := Φ) hbase hframe hT0 hχ hR0 hr
    have hzmap : Measurable (fun z' : Phase => (z', z)) := measurable_id.prodMk measurable_const
    have hcomp : Measurable (fun z' : Phase =>
        Function.uncurry (regRawPulledBackKernel χ R f Φ r) (z', z)) := hm.comp hzmap
    have hfun : (fun z' : Phase => regRawPulledBackKernel χ R f Φ r z' z) =
        fun z' => Function.uncurry (regRawPulledBackKernel χ R f Φ r) (z', z) := by
      funext z'; rfl
    rw [hfun]; exact hcomp
  have hraw'_ff_meas : Measurable (fun z' : Phase =>
      regRawPulledBackKernel χ R f Φ r' z z') := by
    have hm := regRaw_measurable_time (f := f) (Φ := Φ) hbase hframe hT0 hχ hR0 hr'
    have hzmap : Measurable (fun z' : Phase => (z, z')) := measurable_const.prodMk measurable_id
    have hcomp : Measurable (fun z' : Phase =>
        Function.uncurry (regRawPulledBackKernel χ R f Φ r') (z, z')) := hm.comp hzmap
    have hfun : (fun z' : Phase => regRawPulledBackKernel χ R f Φ r' z z') =
        fun z' => Function.uncurry (regRawPulledBackKernel χ R f Φ r') (z, z') := by
      funext z'; rfl
    rw [hfun]; exact hcomp
  have hraw'_bf_meas : Measurable (fun z' : Phase =>
      regRawPulledBackKernel χ R f Φ r' z' z) := by
    have hm := regRaw_measurable_time (f := f) (Φ := Φ) hbase hframe hT0 hχ hR0 hr'
    have hzmap : Measurable (fun z' : Phase => (z', z)) := measurable_id.prodMk measurable_const
    have hcomp : Measurable (fun z' : Phase =>
        Function.uncurry (regRawPulledBackKernel χ R f Φ r') (z', z)) := hm.comp hzmap
    have hfun : (fun z' : Phase => regRawPulledBackKernel χ R f Φ r' z' z) =
        fun z' => Function.uncurry (regRawPulledBackKernel χ R f Φ r') (z', z) := by
      funext z'; rfl
    rw [hfun]; exact hcomp
  cases b1 <;> cases b2
  · exact bound_pair _ _ hraw_ff_meas hraw'_ff_meas hraw_ff hraw'_ff
  · exact bound_pair _ _ hraw_ff_meas hraw'_bf_meas hraw_ff hraw'_bf
  · exact bound_pair _ _ hraw_bf_meas hraw'_ff_meas hraw_bf hraw'_ff
  · exact bound_pair _ _ hraw_bf_meas hraw'_bf_meas hraw_bf hraw'_bf


end RieszChaos.ProofsB.SoftGrad
