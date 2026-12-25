module

public import RieszChaos.ProofsB.E3Grad.M5LogBoundsCore

public import RieszChaos.ProofsB.E3Grad.M5ShellMain
public import RieszChaos.ProofsB.TailLocalization
public import RieszChaos.ProofsB.SoftPositivity
public import RieszChaos.ProofsB.SoftVlasovFrameCore
public import Mathlib.MeasureTheory.Group.Integral
public import RieszChaos.ProofsB.E3.SchurAux

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
set_option linter.unnecessarySimpa false
set_option linter.style.haveILetI false

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology Interval InnerProduct InnerProductSpace ENNReal NNReal

namespace RieszChaos.ProofsB.E3

open RieszChaos RieszChaos.Proofs RieszChaos.ProofsB
open RieszChaos.ProofsB.M6

variable {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}

set_option maxHeartbeats 790000 in
lemma secDeriv_lintegral_log_bound (hb : ExactCoulombBase σ T0 χ f)
    (hΦ : IsSoftVlasovFrameOn T0 f Φ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (d : ℝ), 0 < d → d < 1 →
      ∀ (v : ℝ), v ∈ softTimeInterval T0 → ∀ z : Phase,
        ∫⁻ w : Phase, ENNReal.ofReal
            ‖secDeriv (fun w u => regularisedPulledBackKernel 2 χ d f Φ v w u) w z‖
          ∂(vlasovMeasure f 0) ≤
          ENNReal.ofReal (C * (1 + Real.log (1 / d))) := by
  classical
  have hf : SoftProfileCoulomb T0 f := hb.limiting
  have hT0 : 0 < T0 := hb.hT0
  have hχ : SmoothCutoff χ := hb.cutoff
  have hframe : SoftVlasovFrameFields T0 f Φ := m6_frameFields hΦ
  haveI hprob : IsProbabilityMeasure (vlasovMeasure f 0) :=
    ecm1_isProbabilityMeasure_vlasovMeasure_zero hf hT0
  obtain ⟨Cb, hCb0, hCb⟩ := visit_one_time_data hb hΦ
  obtain ⟨Cb2, hCb20, hCbshell⟩ := measure_shell_le_visit hb hΦ
  obtain ⟨M2, hM20, hM2⟩ := regRaw_snd_fderiv_shell_le hb hΦ
  obtain ⟨Cg, Cf, hCg0, hCf0, hglobal, hfar⟩ :=
    regRaw_snd_fderiv_global_and_far_le hb hΦ
  let C : ℝ := Cg * Cb + 3 * M2 * Cb2 + Cf
  have hC0 : 0 ≤ C := by positivity
  refine ⟨C, hC0, fun d hd0 hd1 v hv z => ?_⟩
  set J : ℕ := dyadCutoffIndex d hd0 with hJdef
  have hJle : dyadRadius J ≤ d := dyadCutoffIndex_le d hd0
  have hJge : d < 2 * dyadRadius J := dyadCutoffIndex_ge d hd0 hd1
  have hJlog : ((J : ℕ) : ℝ) ≤ 3 * (1 + Real.log (1 / d)) :=
    dyadCutoffIndex_log_bound hd0 hd1
  have hJpos : 0 < J := by
    rcases Nat.eq_zero_or_pos J with h0 | hpos
    · rw [h0] at hJle
      simp [dyadRadius] at hJle
      linarith
    · exact hpos
  have hlogd0 : 0 ≤ Real.log (1 / d) := by
    apply Real.log_nonneg
    rw [le_div_iff₀ hd0]; linarith
  have h1log0 : 0 ≤ 1 + Real.log (1 / d) := by linarith
  -- measurable sets
  let NearSet : Set Phase := {w : Phase | relDistance Φ v (w, z) ≤ d}
  let FarSet : Set Phase := {w : Phase | 1 < relDistance Φ v (w, z)}
  have hrel_cont : Continuous (fun w : Phase => relDistance Φ v (w, z)) := by
    have hc := relDistance_continuous_soft hframe hv
    exact hc.comp (continuous_id.prodMk continuous_const)
  have hNearMeas : MeasurableSet NearSet :=
    hrel_cont.measurable measurableSet_Iic
  have hFarMeas : MeasurableSet FarSet :=
    hrel_cont.measurable measurableSet_Ioi
  have hShellMeas : ∀ j : ℕ,
      MeasurableSet {w : Phase | (w, z) ∈ shellSet Φ (dyadRadius j) v} := by
    intro j
    exact (measurableSet_shellSet_soft hframe hv (dyadRadius j)).preimage
      (measurable_id.prodMk measurable_const)
  let T1 : Phase → ENNReal := fun w =>
    ENNReal.ofReal (Cg / d ^ 3) * NearSet.indicator (fun _ => (1 : ENNReal)) w
  let T2 : Phase → ENNReal := fun w => ∑ j ∈ Finset.range J,
    ENNReal.ofReal (M2 * (dyadRadius j) ^ (-3 : ℝ)) *
      ({w : Phase | (w, z) ∈ shellSet Φ (dyadRadius j) v}).indicator
        (fun _ => (1 : ENNReal)) w
  let T3 : Phase → ENNReal := fun w =>
    ENNReal.ofReal Cf * FarSet.indicator (fun _ => (1 : ENNReal)) w
  have hT1meas : Measurable T1 := by
    exact measurable_const.mul (measurable_const.indicator hNearMeas)
  have hT3meas : Measurable T3 := by
    exact measurable_const.mul (measurable_const.indicator hFarMeas)
  have hT2meas : Measurable T2 := by
    refine Finset.measurable_sum _ fun j _ => ?_
    exact measurable_const.mul (measurable_const.indicator (hShellMeas j))
  have hpt : ∀ w : Phase,
      ENNReal.ofReal
          ‖secDeriv (fun w u => regularisedPulledBackKernel 2 χ d f Φ v w u) w z‖ ≤
        T1 w + T2 w + T3 w := by
    intro w
    have hsec_eq : secDeriv
        (fun w u => regularisedPulledBackKernel 2 χ d f Φ v w u) w z =
        fderiv ℝ (fun u : Phase => regRawPulledBackKernel χ d f Φ v w u) z :=
      secDeriv_regularisedPulledBack_eq hb hΦ hd0 hv w z
    rw [hsec_eq]
    have hT1nn : 0 ≤ T1 w := by positivity
    have hT2nn : 0 ≤ T2 w := by
      refine Finset.sum_nonneg fun j _ => zero_le
    have hT3nn : 0 ≤ T3 w := by positivity
    by_cases hrel_d : relDistance Φ v (w, z) ≤ d
    · have hwNear : w ∈ NearSet := hrel_d
      have hb := hglobal d hd0 hd1 v hv z w
      have h1 : T1 w = ENNReal.ofReal (Cg / d ^ 3) := by
        dsimp only [T1]; rw [Set.indicator_of_mem hwNear, mul_one]
      calc ENNReal.ofReal
            ‖fderiv ℝ (fun u : Phase => regRawPulledBackKernel χ d f Φ v w u) z‖
          ≤ ENNReal.ofReal (Cg / d ^ 3) := ENNReal.ofReal_le_ofReal hb
        _ = T1 w := h1.symm
        _ ≤ T1 w + T2 w := le_add_of_nonneg_right hT2nn
        _ ≤ T1 w + T2 w + T3 w := le_add_of_nonneg_right hT3nn
    · by_cases hrel_1 : relDistance Φ v (w, z) ≤ 1
      · have hJt : dyadRadius J < relDistance Φ v (w, z) :=
          lt_of_le_of_lt hJle (lt_of_not_ge hrel_d)
        obtain ⟨j, hjJ, hlow, hhigh⟩ := exists_dyadic_shell hJt hrel_1
        have hjle : dyadRadius j ≥ dyadRadius (J - 1) := by
          have : j ≤ J - 1 := by omega
          exact dyadRadius_anti this
        have hJsub : 2 * dyadRadius J = dyadRadius (J - 1) := by
          have h := dyadRadius_succ (J - 1)
          have hEq : J - 1 + 1 = J := by omega
          rw [hEq] at h
          rw [h]
          ring
        have hdj_gt : d < dyadRadius j := by
          have h1 : d < 2 * dyadRadius J := hJge
          rw [hJsub] at h1
          exact lt_of_lt_of_le h1 hjle
        have hshell_mem : (w, z) ∈ shellSet Φ (dyadRadius j) v := by
          refine ⟨?_, hhigh⟩
          rw [← dyadRadius_succ j]
          exact hlow
        have hshell_swap : (z, w) ∈ shellSet Φ (dyadRadius j) v :=
          (SoftGrad.shellSet_swap Φ (dyadRadius j) v w z).mp hshell_mem
        have hb := hM2 d (dyadRadius j) hd0 hd1 (dyadRadius_pos j)
          hdj_gt.le (dyadRadius_le_one j) v hv z w hshell_swap
        have hterm_bound : ENNReal.ofReal
            ‖fderiv ℝ (fun u : Phase => regRawPulledBackKernel χ d f Φ v w u) z‖ ≤
            ENNReal.ofReal (M2 * (dyadRadius j) ^ (-3 : ℝ)) *
              ({w' : Phase | (w', z) ∈ shellSet Φ (dyadRadius j) v}).indicator
                (fun _ => (1 : ENNReal)) w := by
          rw [Set.indicator_of_mem (show w ∈ {w' : Phase |
            (w', z) ∈ shellSet Φ (dyadRadius j) v} from hshell_mem), mul_one]
          exact ENNReal.ofReal_le_ofReal hb
        have hmem_range : j ∈ Finset.range J := Finset.mem_range.mpr hjJ
        have hsingle : ENNReal.ofReal (M2 * (dyadRadius j) ^ (-3 : ℝ)) *
            ({w' : Phase | (w', z) ∈ shellSet Φ (dyadRadius j) v}).indicator
              (fun _ => (1 : ENNReal)) w ≤ T2 w := by
          dsimp only [T2]
          refine Finset.single_le_sum (f := fun j => ENNReal.ofReal
            (M2 * (dyadRadius j) ^ (-3 : ℝ)) *
              ({w' : Phase | (w', z) ∈ shellSet Φ (dyadRadius j) v}).indicator
                (fun _ => (1 : ENNReal)) w)
            (fun j _ => zero_le) hmem_range
        exact hterm_bound.trans (hsingle.trans (by
          calc T2 w ≤ T1 w + T2 w := le_add_of_nonneg_left hT1nn
            _ ≤ T1 w + T2 w + T3 w := le_add_of_nonneg_right hT3nn))
      · have hfar_rel : 1 < relDistance Φ v (w, z) := lt_of_not_ge hrel_1
        have hwFar : w ∈ FarSet := hfar_rel
        have hswap_rel : 1 < relDistance Φ v (z, w) := by
          rwa [SoftGrad.relDistance_swap Φ v z w]
        have hb := hfar d hd0 hd1 v hv z w hswap_rel
        have h3 : T3 w = ENNReal.ofReal Cf := by
          dsimp only [T3]; rw [Set.indicator_of_mem hwFar, mul_one]
        rw [h3]
        calc ENNReal.ofReal
              ‖fderiv ℝ (fun u : Phase => regRawPulledBackKernel χ d f Φ v w u) z‖
            ≤ ENNReal.ofReal Cf := ENNReal.ofReal_le_ofReal hb
          _ ≤ T1 w + T2 w + ENNReal.ofReal Cf :=
              le_add_of_nonneg_left (add_nonneg hT1nn hT2nn)
  have hmono : ∫⁻ w : Phase, ENNReal.ofReal
        ‖secDeriv (fun w u => regularisedPulledBackKernel 2 χ d f Φ v w u) w z‖
        ∂(vlasovMeasure f 0) ≤ ∫⁻ w : Phase, (T1 w + T2 w + T3 w)
        ∂(vlasovMeasure f 0) := lintegral_mono hpt
  have hT1_int : ∫⁻ w : Phase, T1 w ∂(vlasovMeasure f 0) =
      ENNReal.ofReal (Cg / d ^ 3) * (vlasovMeasure f 0) NearSet := by
    dsimp only [T1]
    rw [lintegral_const_mul _ (measurable_const.indicator hNearMeas)]
    rw [lintegral_indicator_const hNearMeas 1]
    simp
  have hT3_int : ∫⁻ w : Phase, T3 w ∂(vlasovMeasure f 0) =
      ENNReal.ofReal Cf * (vlasovMeasure f 0) FarSet := by
    dsimp only [T3]
    rw [lintegral_const_mul _ (measurable_const.indicator hFarMeas)]
    rw [lintegral_indicator_const hFarMeas 1]
    simp
  have hT2_int : ∫⁻ w : Phase, T2 w ∂(vlasovMeasure f 0) =
      ∑ j ∈ Finset.range J, ENNReal.ofReal (M2 * (dyadRadius j) ^ (-3 : ℝ)) *
        (vlasovMeasure f 0) {w : Phase | (w, z) ∈ shellSet Φ (dyadRadius j) v} := by
    dsimp only [T2]
    rw [SoftGrad.lintegral_finset_sum_eq (Finset.range J)]
    · refine Finset.sum_congr rfl fun j hj => ?_
      rw [lintegral_const_mul _ (measurable_const.indicator (hShellMeas j))]
      rw [lintegral_indicator_const (hShellMeas j) 1]
      simp
    · intro j hj
      exact measurable_const.mul (measurable_const.indicator (hShellMeas j))
  have hsum_int : ∫⁻ w : Phase, (T1 w + T2 w + T3 w) ∂(vlasovMeasure f 0) =
      ∫⁻ w : Phase, T1 w ∂(vlasovMeasure f 0) +
        ∫⁻ w : Phase, T2 w ∂(vlasovMeasure f 0) +
        ∫⁻ w : Phase, T3 w ∂(vlasovMeasure f 0) := by
    have h1 : (fun w : Phase => T1 w + T2 w + T3 w) =
        fun w : Phase => T1 w + (T2 w + T3 w) := by
      funext w; rw [add_assoc]
    rw [h1, lintegral_add_left hT1meas, lintegral_add_left hT2meas, add_assoc]
  have hT1_le : ENNReal.ofReal (Cg / d ^ 3) * (vlasovMeasure f 0) NearSet ≤
      ENNReal.ofReal (Cg * Cb) := by
    have hmeasN : (vlasovMeasure f 0) NearSet ≤ ENNReal.ofReal (Cb * d ^ 3) := hCb v hv d hd0 z
    calc ENNReal.ofReal (Cg / d ^ 3) * (vlasovMeasure f 0) NearSet
        ≤ ENNReal.ofReal (Cg / d ^ 3) * ENNReal.ofReal (Cb * d ^ 3) := by gcongr
      _ = ENNReal.ofReal ((Cg / d ^ 3) * (Cb * d ^ 3)) :=
          (ENNReal.ofReal_mul (by positivity)).symm
      _ = ENNReal.ofReal (Cg * Cb) := by
          congr 1
          field_simp [hd0.ne']
  have hT2_le : ∫⁻ w : Phase, T2 w ∂(vlasovMeasure f 0) ≤
      ENNReal.ofReal (((J : ℕ) : ℝ) * (M2 * Cb2)) := by
    rw [hT2_int]
    have hterm : ∀ j ∈ Finset.range J,
        ENNReal.ofReal (M2 * (dyadRadius j) ^ (-3 : ℝ)) *
          (vlasovMeasure f 0) {w : Phase | (w, z) ∈ shellSet Φ (dyadRadius j) v} ≤
          ENNReal.ofReal (M2 * Cb2) := by
      intro j hj
      have haj : 0 < dyadRadius j := dyadRadius_pos j
      have hmeasj := hCbshell (dyadRadius j) haj v hv z
      calc ENNReal.ofReal (M2 * (dyadRadius j) ^ (-3 : ℝ)) *
            (vlasovMeasure f 0) {w : Phase | (w, z) ∈ shellSet Φ (dyadRadius j) v}
          ≤ ENNReal.ofReal (M2 * (dyadRadius j) ^ (-3 : ℝ)) *
              ENNReal.ofReal (Cb2 * (dyadRadius j) ^ 3) := by gcongr
        _ = ENNReal.ofReal ((M2 * (dyadRadius j) ^ (-3 : ℝ)) *
              (Cb2 * (dyadRadius j) ^ 3)) :=
            (ENNReal.ofReal_mul (by positivity)).symm
        _ = ENNReal.ofReal (M2 * Cb2) := by
            congr 1
            have hpow : (dyadRadius j) ^ (-3 : ℝ) * (dyadRadius j) ^ 3 = 1 := by
              rw [← Real.rpow_natCast (dyadRadius j) 3, ← Real.rpow_add haj]
              have h0 : (-3 : ℝ) + ((3 : ℕ) : ℝ) = 0 := by norm_num
              rw [h0, Real.rpow_zero]
            calc (M2 * (dyadRadius j) ^ (-3 : ℝ)) * (Cb2 * (dyadRadius j) ^ 3)
                = M2 * Cb2 * ((dyadRadius j) ^ (-3 : ℝ) * (dyadRadius j) ^ 3) := by ring
              _ = M2 * Cb2 := by rw [hpow]; ring
    calc ∑ j ∈ Finset.range J, ENNReal.ofReal (M2 * (dyadRadius j) ^ (-3 : ℝ)) *
            (vlasovMeasure f 0) {w : Phase | (w, z) ∈ shellSet Φ (dyadRadius j) v}
        ≤ ∑ j ∈ Finset.range J, ENNReal.ofReal (M2 * Cb2) :=
          Finset.sum_le_sum hterm
      _ = ENNReal.ofReal (((J : ℕ) : ℝ) * (M2 * Cb2)) := by
          rw [← SoftGrad.ofReal_finset_sum_eq (Finset.range J)
            (fun _ => M2 * Cb2) (fun _ _ => by positivity)]
          congr 1
          simp [Finset.sum_const, nsmul_eq_mul]
  have hT3_le : ENNReal.ofReal Cf * (vlasovMeasure f 0) FarSet ≤
      ENNReal.ofReal Cf := by
    have hmeasF : (vlasovMeasure f 0) FarSet ≤ ENNReal.ofReal 1 := by
      have h := measure_mono (μ := vlasovMeasure f 0) (Set.subset_univ FarSet)
      simpa using h
    calc ENNReal.ofReal Cf * (vlasovMeasure f 0) FarSet
        ≤ ENNReal.ofReal Cf * ENNReal.ofReal 1 := by gcongr
      _ = ENNReal.ofReal Cf := by rw [ENNReal.ofReal_one, mul_one]
  have hreal : Cg * Cb + ((J : ℕ) : ℝ) * (M2 * Cb2) + Cf ≤
      C * (1 + Real.log (1 / d)) := by
    have hJb : ((J : ℕ) : ℝ) * (M2 * Cb2) ≤
        (3 * (1 + Real.log (1 / d))) * (M2 * Cb2) :=
      mul_le_mul_of_nonneg_right hJlog (mul_nonneg hM20 hCb20)
    have hA1 : Cg * Cb ≤ Cg * Cb * (1 + Real.log (1 / d)) := by
      have hnn : 0 ≤ Cg * Cb * Real.log (1 / d) :=
        mul_nonneg (mul_nonneg hCg0 hCb0) hlogd0
      nlinarith
    have hA2 : Cf ≤ Cf * (1 + Real.log (1 / d)) := by
      have hnn : 0 ≤ Cf * Real.log (1 / d) := mul_nonneg hCf0 hlogd0
      nlinarith
    have hJb2 : ((J : ℕ) : ℝ) * (M2 * Cb2) ≤
        3 * (M2 * Cb2) * (1 + Real.log (1 / d)) := by
      calc ((J : ℕ) : ℝ) * (M2 * Cb2)
          ≤ (3 * (1 + Real.log (1 / d))) * (M2 * Cb2) := hJb
        _ = 3 * (M2 * Cb2) * (1 + Real.log (1 / d)) := by ring
    dsimp only [C]
    nlinarith [hA1, hA2, hJb2]
  have hcombine :
      ENNReal.ofReal (Cg * Cb) + ENNReal.ofReal (((J : ℕ) : ℝ) * (M2 * Cb2)) +
        ENNReal.ofReal Cf ≤ ENNReal.ofReal (C * (1 + Real.log (1 / d))) := by
    have hsum1 : ENNReal.ofReal (Cg * Cb) + ENNReal.ofReal (((J : ℕ) : ℝ) * (M2 * Cb2)) =
        ENNReal.ofReal (Cg * Cb + ((J : ℕ) : ℝ) * (M2 * Cb2)) :=
      (ENNReal.ofReal_add (by positivity) (by positivity)).symm
    have hsum2 : ENNReal.ofReal (Cg * Cb + ((J : ℕ) : ℝ) * (M2 * Cb2)) +
        ENNReal.ofReal Cf =
        ENNReal.ofReal (Cg * Cb + ((J : ℕ) : ℝ) * (M2 * Cb2) + Cf) :=
      (ENNReal.ofReal_add
        (by positivity : 0 ≤ Cg * Cb + ((J : ℕ) : ℝ) * (M2 * Cb2)) hCf0).symm
    rw [hsum1, hsum2]
    exact ENNReal.ofReal_le_ofReal hreal
  calc ∫⁻ w : Phase, ENNReal.ofReal
        ‖secDeriv (fun w u => regularisedPulledBackKernel 2 χ d f Φ v w u) w z‖
        ∂(vlasovMeasure f 0)
      ≤ ∫⁻ w : Phase, (T1 w + T2 w + T3 w) ∂(vlasovMeasure f 0) := hmono
    _ = ∫⁻ w : Phase, T1 w ∂(vlasovMeasure f 0) +
          ∫⁻ w : Phase, T2 w ∂(vlasovMeasure f 0) +
          ∫⁻ w : Phase, T3 w ∂(vlasovMeasure f 0) := hsum_int
    _ ≤ ENNReal.ofReal (Cg * Cb) + ENNReal.ofReal (((J : ℕ) : ℝ) * (M2 * Cb2)) +
          ENNReal.ofReal Cf := by
        rw [hT1_int, hT3_int]
        refine add_le_add (add_le_add hT1_le hT2_le) hT3_le
    _ ≤ ENNReal.ofReal (C * (1 + Real.log (1 / d))) := hcombine
set_option maxHeartbeats 790000 in
lemma regKernel_fderiv_inv_cube_le (hχ : SmoothCutoff χ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (d : ℝ), 0 < d → ∀ y : Pos, d ≤ ‖y‖ →
      ‖fderiv ℝ (regularisedKernel 2 χ d) y‖ ≤ C * ‖y‖ ^ (-3 : ℝ) := by
  obtain ⟨D, hD0, hD⟩ := m4_regKernel_fderiv_bound_exp (χ := χ) hχ
  refine ⟨max 2 (8 * D), by positivity, fun d hd0 y hdy => ?_⟩
  have hypos : 0 < ‖y‖ := lt_of_lt_of_le hd0 hdy
  have hyne : y ≠ 0 := by
    intro h; rw [h, norm_zero] at hypos; exact lt_irrefl 0 hypos
  by_cases hfar : 2 * d < ‖y‖
  · have hopen : {z : Pos | 2 * d < ‖z‖} ∈ 𝓝 y :=
      (isOpen_lt continuous_const continuous_norm).mem_nhds hfar
    have hev : regularisedKernel 2 χ d =ᶠ[𝓝 y] rieszKernel 2 := by
      filter_upwards [hopen] with z hz
      exact rk_regKernel_eq_riesz_of_two_mul_le hχ hd0 hz.le
    rw [hev.fderiv_eq]
    have h1 : ‖fderiv ℝ (rieszKernel 2) y‖ ≤ 2 * ‖y‖ ^ (-3 : ℝ) := by
      have h := RieszChaos.Geometry.norm_fderiv_rieszKernel_le_of_one_le (α := 2)
        (by norm_num) hyne
      have hr : ‖y‖ ^ (-(1 + (2 : ℝ))) = ‖y‖ ^ (-3 : ℝ) := by norm_num
      rwa [hr] at h
    calc ‖fderiv ℝ (rieszKernel 2) y‖ ≤ 2 * ‖y‖ ^ (-3 : ℝ) := h1
      _ ≤ max 2 (8 * D) * ‖y‖ ^ (-3 : ℝ) := by
          have hpow0 : 0 ≤ ‖y‖ ^ (-3 : ℝ) := Real.rpow_nonneg hypos.le _
          gcongr
          exact le_max_left _ _
  · have hdle : ‖y‖ ≤ 2 * d := le_of_not_gt hfar
    have hglobal := hD d hd0 y
    have hcube_le : ‖y‖ ^ 3 / 8 ≤ d ^ 3 := by
      have h1 : ‖y‖ / 2 ≤ d := by linarith
      have h2 : (‖y‖ / 2) ^ 3 ≤ d ^ 3 :=
        pow_le_pow_left₀ (by positivity : 0 ≤ ‖y‖ / 2) h1 3
      have he : (‖y‖ / 2) ^ 3 = ‖y‖ ^ 3 / 8 := by ring
      rwa [he] at h2
    have hy3pos : 0 < ‖y‖ ^ 3 := by positivity
    have hyrpow : ‖y‖ ^ (-3 : ℝ) = (‖y‖ ^ 3)⁻¹ := by
      rw [show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg hypos.le,
        Real.rpow_natCast]
    have hinv : (1 : ℝ) / d ^ 3 ≤ 8 * ‖y‖ ^ (-3 : ℝ) := by
      rw [hyrpow, one_div]
      have hrew : 8 * (‖y‖ ^ 3)⁻¹ = (‖y‖ ^ 3 / 8)⁻¹ := by
        field_simp
      rw [hrew]
      exact inv_anti₀ (by positivity : 0 < ‖y‖ ^ 3 / 8) hcube_le
    calc ‖fderiv ℝ (regularisedKernel 2 χ d) y‖ ≤ D / d ^ 3 := hglobal
      _ = D * (1 / d ^ 3) := by ring
      _ ≤ D * (8 * ‖y‖ ^ (-3 : ℝ)) := by
          exact mul_le_mul_of_nonneg_left hinv hD0
      _ = 8 * D * ‖y‖ ^ (-3 : ℝ) := by ring
      _ ≤ max 2 (8 * D) * ‖y‖ ^ (-3 : ℝ) := by
          have hpow0 : 0 ≤ ‖y‖ ^ (-3 : ℝ) := Real.rpow_nonneg hypos.le _
          gcongr
          exact le_max_right _ _
lemma volume_real_closedBall_pos (x : Pos) {r : ℝ} (hr : 0 ≤ r) :
    (volume : Measure Pos).real (Metric.closedBall x r) = 4 * Real.pi / 3 * r ^ 3 := by
  have h := Measure.addHaar_closedBall (volume : Measure Pos) x hr
  rw [finrank_euclideanSpace_fin] at h
  rw [Measure.real, h, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
  have h1 : ((volume : Measure Pos) (Metric.ball (0 : Pos) 1)).toReal = 4 * Real.pi / 3 := by
    have h2 := pos_volume_ball_one
    rw [Measure.real] at h2
    exact h2
  rw [h1]
  ring

lemma volume_closedBall_ne_top_pos (x : Pos) {r : ℝ} (hr : 0 ≤ r) :
    (volume : Measure Pos) (Metric.closedBall x r) ≠ ⊤ := by
  have h := Measure.addHaar_closedBall (volume : Measure Pos) x hr
  rw [finrank_euclideanSpace_fin] at h
  rw [h]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top measure_ball_lt_top.ne

lemma integral_annulus_shifted_inv_cube {x : Pos} {d : ℝ} (hd0 : 0 < d) (hd1 : d < 1) :
    (∫ y : Pos, Set.indicator {y : Pos | d ≤ ‖x - y‖ ∧ ‖x - y‖ ≤ 1}
      (fun y => ‖x - y‖ ^ (-3 : ℝ)) y) = 4 * Real.pi * Real.log (1 / d) := by
  let s : Set Pos := {z : Pos | d ≤ ‖z‖ ∧ ‖z‖ ≤ 1}
  have hsmeas : MeasurableSet s := by
    have : s = (fun z : Pos => ‖z‖) ⁻¹' Set.Icc d 1 := rfl
    rw [this]
    exact measurableSet_Icc.preimage continuous_norm.measurable
  let g : Pos → ℝ := fun z => Set.indicator s (fun z => ‖z‖ ^ (-3 : ℝ)) z
  have hfun : (fun y : Pos => Set.indicator {y : Pos | d ≤ ‖x - y‖ ∧ ‖x - y‖ ≤ 1}
        (fun y => ‖x - y‖ ^ (-3 : ℝ)) y) = fun y : Pos => g (x - y) := by
    funext y
    dsimp only [g]
    have hnorm : ‖x - y‖ = ‖y - x‖ := norm_sub_rev x y
    by_cases hy : d ≤ ‖x - y‖ ∧ ‖x - y‖ ≤ 1
    · have hymem : x - y ∈ s := hy
      rw [Set.indicator_of_mem hy, Set.indicator_of_mem hymem]
    · have hymem : x - y ∉ s := hy
      rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hymem]
  rw [hfun]
  have htrans : (fun y : Pos => g (x - y)) = fun y : Pos => g (y - x) := by
    funext y
    dsimp only [g]
    have hnorm : ‖x - y‖ = ‖y - x‖ := norm_sub_rev x y
    by_cases h : d ≤ ‖x - y‖ ∧ ‖x - y‖ ≤ 1
    · have hm1 : x - y ∈ s := h
      have hm2 : y - x ∈ s := by simpa [s, hnorm] using h
      rw [Set.indicator_of_mem hm1, Set.indicator_of_mem hm2]
      simp [hnorm]
    · have hm1 : x - y ∉ s := h
      have hm2 : y - x ∉ s := by simpa [s, hnorm] using h
      rw [Set.indicator_of_notMem hm1, Set.indicator_of_notMem hm2]
  rw [htrans, integral_sub_right_eq_self g x]
  have hgint : ∫ y : Pos, g y =
      ∫ y : Pos in {z : Pos | d ≤ ‖z‖ ∧ ‖z‖ ≤ 1}, ‖y‖ ^ (-3 : ℝ) := by
    dsimp only [g, s]
    rw [integral_indicator hsmeas]
  rw [hgint]
  exact radial_annulus_integral_inv_cube hd0 hd1

end RieszChaos.ProofsB.E3
