module

public import RieszChaos.ProofsB.GenMeasure

/-!
# Generic two-time and expected-field estimates

Reference-law parametric versions of the pathwise-comparison time integrals
from `PathwiseComparisonMeasure` and `PathwiseComparisonEstimate`.
-/

set_option linter.style.haveILetI false

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology InnerProductSpace RealInnerProductSpace ENNReal BigOperators Matrix.Norms.L2Operator

namespace RieszChaos.ProofsB

open RieszChaos

noncomputable section

variable {T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}

lemma m3p_pathVN_integral_bound_gen (hbase : PathLossProfile T f) {N : ℕ} (hN : 2 ≤ N)
    {S : ℝ → Config N → Config N} (hS : IsRieszParticleFlow 2 S)
    {t τ γ : ℝ} (ht0 : 0 < t) (htT : t ≤ T) (hτ0 : 0 ≤ τ) (hτt : τ ≤ t)
    {W : Phase → ℝ} (hWc : Continuous W) (hWnn : ∀ z : Phase, 0 ≤ W z)
    {ref : PathLossReference}
    {Z0 : Config N} (hfree : IsCollisionFree Z0)
    (hH : pathVN S f W ref t Z0 ≤ γ * Real.log (N : ℝ)) :
    ∫ s in (0 : ℝ)..τ, (pathReferenceRatio S f W ref s Z0) ^ 2
      ≤ t * (N : ℝ) ^ (2 * γ) := by
  let R : ℝ → ℝ := fun s => pathReferenceRatio S f W ref s Z0
  let I : ℝ → ℝ := fun u => ∫ s in Set.Ioc (0 : ℝ) u, (R s) ^ 2 ∂(volume : Measure ℝ)
  have hRcont : ContinuousOn R (profileTimeInterval T) :=
    continuousOn_pathReferenceRatio_of_profile (ref := ref) hbase
      hWc hWnn hN hS hfree
  have hR2cont : ContinuousOn (fun s => (R s) ^ 2) (profileTimeInterval T) :=
    hRcont.pow 2
  have hsub_t : Set.Ioc (0 : ℝ) t ⊆ profileTimeInterval T := by
    intro s hs
    exact ⟨le_of_lt hs.1, by linarith [hs.2, htT, hbase.hT]⟩
  have hsub_τ : Set.Ioc (0 : ℝ) τ ⊆ profileTimeInterval T := by
    intro s hs
    exact ⟨le_of_lt hs.1, by linarith [hs.2, hτt, htT, hbase.hT]⟩
  have hint_t : IntegrableOn (fun s => (R s) ^ 2) (Set.Ioc (0 : ℝ) t) (volume : Measure ℝ) := by
    have hIc : IntegrableOn (fun s => (R s) ^ 2) (Set.Icc (0 : ℝ) t) (volume : Measure ℝ) :=
      (hR2cont.mono (by
        intro s hs
        exact ⟨hs.1, by linarith [hs.2, htT, hbase.hT]⟩)).integrableOn_Icc
    exact hIc.mono_set Set.Ioc_subset_Icc_self
  have hint_τ : IntegrableOn (fun s => (R s) ^ 2) (Set.Ioc (0 : ℝ) τ) (volume : Measure ℝ) := by
    have hIc : IntegrableOn (fun s => (R s) ^ 2) (Set.Icc (0 : ℝ) τ) (volume : Measure ℝ) :=
      (hR2cont.mono (by
        intro s hs
        exact ⟨hs.1, by linarith [hs.2, hτt, htT, hbase.hT]⟩)).integrableOn_Icc
    exact hIc.mono_set Set.Ioc_subset_Icc_self
  have hI_nonneg : 0 ≤ I t := by
    dsimp [I]
    refine setIntegral_nonneg measurableSet_Ioc ?_
    intro s hs
    exact sq_nonneg _
  have hIτ_nonneg : 0 ≤ I τ := by
    dsimp [I]
    refine setIntegral_nonneg measurableSet_Ioc ?_
    intro s hs
    exact sq_nonneg _
  have hmono : I τ ≤ I t := by
    dsimp [I]
    refine setIntegral_mono_set hint_t ?_ ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      exact sq_nonneg _
    · exact Filter.Eventually.of_forall fun s hs => ⟨hs.1, le_trans hs.2 hτt⟩
  have hnotmem : Z0 ∉ collisionSet N :=
    (isCollisionFree_iff_not_mem_collisionSet Z0).mp hfree
  have hVN : pathVN S f W ref t Z0 =
      (1 / 2 : ℝ) * Real.log ((1 / t) * I t) := by
    unfold pathVN
    simp only [hnotmem, ite_false, I, R]
  let A : ℝ := (1 / t) * I t
  have hA_eq : A = (1 / t) * I t := rfl
  have hlog : Real.log A ≤ 2 * γ * Real.log (N : ℝ) := by
    have := hH
    rw [hVN] at this
    dsimp [A]
    linarith
  have hA_nonneg : 0 ≤ A := by
    dsimp [A]
    exact mul_nonneg (one_div_nonneg.mpr ht0.le) hI_nonneg
  have hexp : Real.exp (2 * γ * Real.log (N : ℝ)) = (N : ℝ) ^ (2 * γ) := by
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
    rw [Real.rpow_def_of_pos hNpos]
    congr 1
    ring
  have hI_le : I t ≤ t * (N : ℝ) ^ (2 * γ) := by
    by_cases hA0 : A = 0
    · have hIt0 : I t = 0 := by
        have hmul : (1 / t) * I t = 0 := by simpa [A] using hA0
        rcases mul_eq_zero.mp hmul with h | h
        · exact absurd h (by positivity)
        · exact h
      rw [hIt0]
      have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
      exact mul_nonneg ht0.le (Real.rpow_nonneg hNpos.le _)
    · have hApos : 0 < A := lt_of_le_of_ne hA_nonneg (Ne.symm hA0)
      have hAle : A ≤ (N : ℝ) ^ (2 * γ) := by
        have := (Real.log_le_iff_le_exp hApos).mp hlog
        rwa [hexp] at this
      have hIt : I t = t * A := by
        dsimp [A]
        field_simp [ht0.ne']
      rw [hIt]
      exact mul_le_mul_of_nonneg_left hAle ht0.le
  have hconv : ∫ s in (0 : ℝ)..τ, (R s) ^ 2
      = ∫ s in Set.Ioc (0 : ℝ) τ, (R s) ^ 2 ∂(volume : Measure ℝ) :=
    intervalIntegral.integral_of_le hτ0
  rw [hconv]
  exact hmono.trans hI_le

lemma m3p_E_integral_bound_gen
    (hbase : PathLossProfile T f)
    {N : ℕ} (hN : 2 ≤ N) {S : ℝ → Config N → Config N} (hS : IsRieszParticleFlow 2 S)
    {t τ γ : ℝ} (ht0 : 0 < t) (htT : t ≤ T) (hτ0 : 0 ≤ τ) (hτt : τ ≤ t)
    {W : Phase → ℝ} (hWc : Continuous W) (hWnn : ∀ z : Phase, 0 ≤ W z)
    {ref : PathLossReference}
    {H : Set (Config N)} (hHmeas : MeasurableSet H)
    (hHsub : H ⊆ {Z0 : Config N |
      pathVN S f W ref t Z0 ≤ γ * Real.log (N : ℝ)}) :
    (∫⁻ s in Set.Ioc 0 τ,
      ∫⁻ Z0, Set.indicator H (fun _ => (1 : ℝ≥0∞)) Z0 *
        ENNReal.ofReal
          ((pathReferenceRatio S f W ref s Z0) ^ 2)
        ∂(initialProductLaw (f 0) N) ∂(volume : Measure ℝ))
      ≤ ENNReal.ofReal (t * (N : ℝ) ^ (2 * γ)) := by
  classical
  let μ0 := initialProductLaw (f 0) N
  haveI hμ0prob : IsProbabilityMeasure μ0 :=
    isProbabilityMeasure_initialProductLaw_of_pathLossProfile hbase N
  haveI hμ0fin : IsFiniteMeasure μ0 := ⟨by rw [measure_univ]; exact ENNReal.one_lt_top⟩
  haveI hνfin : IsFiniteMeasure ((volume : Measure ℝ).restrict (Set.Ioc 0 τ)) := by
    constructor
    rw [Measure.restrict_apply_univ, Real.volume_Ioc]
    exact ENNReal.ofReal_lt_top
  let hInd : Config N → ℝ≥0∞ := Set.indicator H (fun _ => 1)
  have hInd_meas : Measurable hInd := measurable_const.indicator hHmeas
  have hcoll := initialProductLaw_collisionSet_eq_zero_of_profile hbase N
  let Rpath : ℝ → Config N → ℝ := fun s Z0 =>
    pathReferenceRatio S f W ref s Z0
  let FE : ℝ × Config N → ℝ≥0∞ := fun p =>
    hInd p.2 * ENNReal.ofReal ((refPathRatioJoint (T := T) (f := f) S W ref p) ^ 2)
  have hPRmeas : Measurable (refPathRatioJoint (T := T) (f := f) S W ref) :=
    measurable_refPathRatioJoint (T := T) (f := f) hbase hWc hS ref
  have hFE_meas : Measurable FE := by
    refine (hInd_meas.comp measurable_snd).mul ?_
    exact ENNReal.measurable_ofReal.comp (hPRmeas.pow measurable_const)
  have hsec_eq : ∀ s ∈ Set.Ioc 0 τ,
      (∫⁻ Z0, FE (s, Z0) ∂μ0)
        = ∫⁻ Z0, hInd Z0 * ENNReal.ofReal ((Rpath s Z0) ^ 2) ∂μ0 := by
    intro s hs
    refine lintegral_congr_ae ?_
    filter_upwards [compl_mem_ae_iff.mpr hcoll] with Z0 hZ0
    have hmem : s ∈ Set.Ioc 0 (T + 1) :=
      ⟨hs.1, by linarith [hs.2, hτt, htT, hbase.hT]⟩
    have hPRval : refPathRatioJoint (T := T) (f := f) S W ref (s, Z0)
        = pathReferenceRatio S f W ref s Z0 := by
      dsimp [refPathRatioJoint]
      rw [if_pos hmem]
      have hfm : m3pFlowMod S s Z0 = S s Z0 := by
        dsimp [m3pFlowMod]
        rw [if_neg hZ0]
      unfold pathReferenceRatio
      rw [hfm]
    dsimp [FE, Rpath]
    rw [hPRval]
  have hinner_le : ∀ᵐ Z0 ∂μ0,
      (∫⁻ s in Set.Ioc 0 τ, FE (s, Z0) ∂(volume : Measure ℝ))
        ≤ ENNReal.ofReal (t * (N : ℝ) ^ (2 * γ)) * hInd Z0 := by
    filter_upwards [compl_mem_ae_iff.mpr hcoll] with Z0 hZ0
    have hfree : IsCollisionFree Z0 :=
      (isCollisionFree_iff_not_mem_collisionSet Z0).mpr hZ0
    by_cases hZH : Z0 ∈ H
    · have hHle : pathVN S f W ref t Z0 ≤ γ * Real.log (N : ℝ) :=
        hHsub hZH
      have hV := m3p_pathVN_integral_bound_gen hbase hN hS ht0 htT hτ0 hτt hWc hWnn (ref := ref) hfree hHle
      have hcont : ContinuousOn (fun s : ℝ => (Rpath s Z0) ^ 2) (profileTimeInterval T) :=
        (continuousOn_pathReferenceRatio_of_profile (ref := ref) hbase
          hWc hWnn hN hS hfree).pow 2
      have hIcc : ContinuousOn (fun s : ℝ => (Rpath s Z0) ^ 2) (Set.Icc 0 τ) :=
        hcont.mono (by
          intro s hs
          exact ⟨hs.1, by linarith [hs.2, hτt, htT, hbase.hT]⟩)
      have hint : IntegrableOn (fun s : ℝ => (Rpath s Z0) ^ 2) (Set.Ioc 0 τ)
          (volume : Measure ℝ) := by
        have hIc : IntegrableOn (fun s : ℝ => (Rpath s Z0) ^ 2) (Set.Icc 0 τ)
            (volume : Measure ℝ) := hIcc.integrableOn_Icc
        exact hIc.mono_set Set.Ioc_subset_Icc_self
      have hof : ENNReal.ofReal (∫ s in (0 : ℝ)..τ, (Rpath s Z0) ^ 2)
          = ∫⁻ s in Set.Ioc 0 τ, ENNReal.ofReal ((Rpath s Z0) ^ 2)
              ∂(volume : Measure ℝ) :=
        m3p_ofReal_interval_eq_lintegral hτ0 hint
          (Filter.Eventually.of_forall fun s => sq_nonneg _)
      have hop : ∫⁻ s in Set.Ioc 0 τ, ENNReal.ofReal ((Rpath s Z0) ^ 2)
            ∂(volume : Measure ℝ)
          = ENNReal.ofReal (∫ s in (0 : ℝ)..τ, (Rpath s Z0) ^ 2) := hof.symm
      have hmeas_s : AEMeasurable (fun s : ℝ => ENNReal.ofReal ((Rpath s Z0) ^ 2))
          ((volume : Measure ℝ).restrict (Set.Ioc 0 τ)) := by
        have hm : Measurable (fun s : ℝ =>
            ENNReal.ofReal ((refPathRatioJoint (T := T) (f := f) S W ref (s, Z0)) ^ 2)) := by
          have hpair : Measurable (fun s : ℝ => (s, Z0)) :=
            Measurable.prodMk measurable_id measurable_const
          exact ENNReal.measurable_ofReal.comp
            ((hPRmeas.pow measurable_const).comp hpair)
        refine hm.aemeasurable.congr ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
        have hmem : s ∈ Set.Ioc 0 (T + 1) :=
          ⟨hs.1, by linarith [hs.2, hτt, htT, hbase.hT]⟩
        have hPRval : refPathRatioJoint (T := T) (f := f) S W ref (s, Z0)
            = pathReferenceRatio S f W ref s Z0 := by
          dsimp [refPathRatioJoint]
          rw [if_pos hmem]
          have hfm : m3pFlowMod S s Z0 = S s Z0 := by
            dsimp [m3pFlowMod]
            rw [if_neg hZ0]
          unfold pathReferenceRatio
          rw [hfm]
        rw [hPRval]
      have hsec_eq' : ∀ s ∈ Set.Ioc 0 τ, FE (s, Z0) =
          hInd Z0 * ENNReal.ofReal ((Rpath s Z0) ^ 2) := by
        intro s hs
        have hmem : s ∈ Set.Ioc 0 (T + 1) :=
          ⟨hs.1, by linarith [hs.2, hτt, htT, hbase.hT]⟩
        have hPRval : refPathRatioJoint (T := T) (f := f) S W ref (s, Z0)
            = pathReferenceRatio S f W ref s Z0 := by
          dsimp [refPathRatioJoint]
          rw [if_pos hmem]
          have hfm : m3pFlowMod S s Z0 = S s Z0 := by
            dsimp [m3pFlowMod]
            rw [if_neg hZ0]
          unfold pathReferenceRatio
          rw [hfm]
        dsimp [FE, Rpath]
        rw [hPRval]
      have hsec_int : (∫⁻ s in Set.Ioc 0 τ, FE (s, Z0) ∂(volume : Measure ℝ))
          = hInd Z0 * ∫⁻ s in Set.Ioc 0 τ, ENNReal.ofReal ((Rpath s Z0) ^ 2)
              ∂(volume : Measure ℝ) := by
        have hcongr : (∫⁻ s in Set.Ioc 0 τ, FE (s, Z0) ∂(volume : Measure ℝ))
            = ∫⁻ s in Set.Ioc 0 τ,
                hInd Z0 * ENNReal.ofReal ((Rpath s Z0) ^ 2) ∂(volume : Measure ℝ) := by
          refine lintegral_congr_ae ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
          exact hsec_eq' s hs
        rw [hcongr]
        exact lintegral_const_mul'' (hInd Z0) hmeas_s
      have hle : ∫⁻ s in Set.Ioc 0 τ, ENNReal.ofReal ((Rpath s Z0) ^ 2)
            ∂(volume : Measure ℝ)
          ≤ ENNReal.ofReal (t * (N : ℝ) ^ (2 * γ)) := by
        rw [hop]
        exact ENNReal.ofReal_le_ofReal hV
      have hh : hInd Z0 = 1 := by dsimp [hInd]; exact Set.indicator_of_mem hZH _
      rw [hsec_int, hh, one_mul, mul_one]
      exact hle
    · have hh0 : hInd Z0 = 0 := by dsimp [hInd]; exact Set.indicator_of_notMem hZH _
      have hzero : (∫⁻ s in Set.Ioc 0 τ, FE (s, Z0) ∂(volume : Measure ℝ)) = 0 := by
        have hfun : (fun s : ℝ => FE (s, Z0)) = fun _ => 0 := by
          funext s; dsimp [FE]; rw [hh0]; simp
        rw [hfun]; simp
      rw [hzero, hh0, mul_zero]
  -- Tonelli and integrate
  have hE_eq : ∀ s ∈ Set.Ioc 0 τ,
      (∫⁻ Z0, hInd Z0 * ENNReal.ofReal
        ((pathReferenceRatio S f W ref s Z0) ^ 2) ∂μ0)
        = ∫⁻ Z0, FE (s, Z0) ∂μ0 := fun s hs => (hsec_eq s hs).symm
  have hswap :
      (∫⁻ s in Set.Ioc 0 τ, ∫⁻ Z0, FE (s, Z0) ∂μ0 ∂(volume : Measure ℝ))
        = ∫⁻ Z0, ∫⁻ s in Set.Ioc 0 τ, FE (s, Z0) ∂(volume : Measure ℝ) ∂μ0 := by
    have h1 := lintegral_prod_symm FE hFE_meas.aemeasurable
      (μ := (volume : Measure ℝ).restrict (Set.Ioc 0 τ)) (ν := μ0)
    have h2 := lintegral_prod FE hFE_meas.aemeasurable
      (μ := (volume : Measure ℝ).restrict (Set.Ioc 0 τ)) (ν := μ0)
    rw [← h1, ← h2]
  calc (∫⁻ s in Set.Ioc 0 τ,
        ∫⁻ Z0, hInd Z0 * ENNReal.ofReal
          ((pathReferenceRatio S f W ref s Z0) ^ 2) ∂μ0 ∂volume)
      = ∫⁻ s in Set.Ioc 0 τ, ∫⁻ Z0, FE (s, Z0) ∂μ0 ∂(volume : Measure ℝ) := by
          refine lintegral_congr_ae ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
          exact hE_eq s hs
    _ = ∫⁻ Z0, ∫⁻ s in Set.Ioc 0 τ, FE (s, Z0) ∂(volume : Measure ℝ) ∂μ0 := hswap
    _ ≤ ∫⁻ Z0, ENNReal.ofReal (t * (N : ℝ) ^ (2 * γ)) * hInd Z0 ∂μ0 :=
          lintegral_mono_ae hinner_le
    _ = ENNReal.ofReal (t * (N : ℝ) ^ (2 * γ)) *
          ∫⁻ Z0, hInd Z0 ∂μ0 := by
          rw [lintegral_const_mul'' _ hInd_meas.aemeasurable]
    _ ≤ ENNReal.ofReal (t * (N : ℝ) ^ (2 * γ)) * 1 := by
          refine mul_le_mul_right ?_ _
          have h1 : ∫⁻ Z0, hInd Z0 ∂μ0 = μ0 H := by
            dsimp [hInd]
            rw [lintegral_indicator hHmeas]
            simp [setLIntegral_one]
          rw [h1]
          calc μ0 H ≤ μ0 Set.univ := measure_mono (Set.subset_univ H)
            _ = 1 := measure_univ
    _ = ENNReal.ofReal (t * (N : ℝ) ^ (2 * γ)) := mul_one _

lemma m3p_lintegral_sum_time_bound_gen
    (hbase : PathLossProfile T f) (hframe : IsVlasovFrame 2 T f Φ)
    {N : ℕ} (hN : 2 ≤ N) {S : ℝ → Config N → Config N} (hS : IsRieszParticleFlow 2 S)
    {t τ γ : ℝ} (ht0 : 0 < t) (htT : t ≤ T) (hτ0 : 0 ≤ τ) (hτt : τ ≤ t)
    {W : Phase → ℝ} (hWc : Continuous W) (hWnn : ∀ z : Phase, 0 ≤ W z)
    {ref : PathLossReference}
    {l : ℕ} {atest : Fin l → ℝ → Phase → ℝ}
    (ha : ∀ b : Fin l, IsBackwardTest 2 T f Φ (atest b))
    {M : ℕ} (hM : 1 ≤ M)
    (hA : ∀ b : Fin l, ∀ s ∈ Set.Icc (0 : ℝ) T,
      IsCbOneBound (atest b s) ((M : ℝ) ^ 4))
    {Cf : ℝ} (hCf0 : 0 ≤ Cf)
    (hfield : ∀ b : Fin l, ∀ s ∈ Set.Icc (0 : ℝ) T,
      let Q := referenceLaw f W N ref s
      let g : Config N → ℝ := fun z =>
        pathLossTruncatedTransportField T S Φ (atest b) M s z
      Integrable (fun z => |g z| ^ (3 / 2 : ℝ)) Q ∧
      configLpNorm Q (3 / 2 : ℝ) g ≤ Cf * (M : ℝ) ^ 4 * (N : ℝ) ^ (-(1 / 6 : ℝ)) *
        (Real.log (N : ℝ)) ^ (2 / 3 : ℝ)) :
    (∫⁻ Z0, Set.indicator {Z0 : Config N |
        pathVN S f W ref t Z0 ≤ γ * Real.log (N : ℝ)}
        (fun _ => (1 : ℝ≥0∞)) Z0 *
      ENNReal.ofReal (∑ b : Fin l, ∫ s in (0 : ℝ)..τ,
        |pathLossTruncatedTransportField T S Φ (atest b) M s (S s Z0)|)
      ∂(initialProductLaw (f 0) N))
    ≤ ENNReal.ofReal (Cf * (l : ℝ) * (M : ℝ) ^ 4 * t *
        (N : ℝ) ^ (-(1 / 6 : ℝ) + 2 * γ / 3) *
        (Real.log (N : ℝ)) ^ (2 / 3 : ℝ)) := by
  classical
  let μ0 := initialProductLaw (f 0) N
  haveI hμ0prob : IsProbabilityMeasure μ0 :=
    isProbabilityMeasure_initialProductLaw_of_pathLossProfile hbase N
  haveI hμ0fin : IsFiniteMeasure μ0 := ⟨by rw [measure_univ]; exact ENNReal.one_lt_top⟩
  haveI hνfin : IsFiniteMeasure ((volume : Measure ℝ).restrict (Set.Ioc 0 τ)) := by
    constructor
    rw [Measure.restrict_apply_univ, Real.volume_Ioc]
    exact ENNReal.ofReal_lt_top
  let H : Set (Config N) := {Z0 : Config N |
    pathVN S f W ref t Z0 ≤ γ * Real.log (N : ℝ)}
  have hHmeas : MeasurableSet H :=
    measurableSet_le (measurable_pathVN_of_profile hbase hWc
      hWnn hN hS htT) measurable_const
  let hInd : Config N → ℝ≥0∞ := Set.indicator H (fun _ => 1)
  let ν : Measure ℝ := (volume : Measure ℝ).restrict (Set.Ioc 0 τ)
  let β : ℝ := Cf * (M : ℝ) ^ 4 * (N : ℝ) ^ (-(1 / 6 : ℝ)) *
    (Real.log (N : ℝ)) ^ (2 / 3 : ℝ)
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hlogN_nn : 0 ≤ Real.log (N : ℝ) := by
    refine Real.log_nonneg ?_
    exact_mod_cast (show 1 ≤ N by omega)
  have hM4_nn : 0 ≤ (M : ℝ) ^ 4 := pow_nonneg (Nat.cast_nonneg M) 4
  have hβ0 : 0 ≤ β := by
    dsimp [β]
    have h1 : 0 ≤ (N : ℝ) ^ (-(1 / 6 : ℝ)) := Real.rpow_nonneg hNpos.le _
    have h2 : 0 ≤ (Real.log (N : ℝ)) ^ (2 / 3 : ℝ) :=
      Real.rpow_nonneg hlogN_nn _
    positivity
  -- integrability and value of `E(s)`
  let Rj : ℝ × Config N → ℝ≥0∞ := fun p =>
    hInd p.2 * ENNReal.ofReal ((refPathRatioJoint (T := T) (f := f) S W ref p) ^ 2)
  have hPRmeas : Measurable (refPathRatioJoint (T := T) (f := f) S W ref) :=
    measurable_refPathRatioJoint (T := T) (f := f) hbase hWc hS ref
  have hInd_meas : Measurable hInd := measurable_const.indicator hHmeas
  have hRj_meas : Measurable Rj := by
    refine (hInd_meas.comp measurable_snd).mul ?_
    exact ENNReal.measurable_ofReal.comp (hPRmeas.pow measurable_const)
  have hEm_meas : Measurable (fun s : ℝ => ∫⁻ Z0, Rj (s, Z0) ∂μ0) :=
    hRj_meas.lintegral_prod_right'
  -- `E(s)` as defined in the statement
  let E : ℝ → ℝ≥0∞ := fun s =>
    ∫⁻ Z0, hInd Z0 * ENNReal.ofReal
      ((pathReferenceRatio S f W ref s Z0) ^ 2) ∂μ0
  have hcoll := initialProductLaw_collisionSet_eq_zero_of_profile hbase N
  have hE_eq : ∀ s ∈ Set.Ioc 0 τ, E s = ∫⁻ Z0, Rj (s, Z0) ∂μ0 := by
    intro s hs
    refine lintegral_congr_ae ?_
    filter_upwards [compl_mem_ae_iff.mpr hcoll] with Z0 hZ0
    have hmem : s ∈ Set.Ioc 0 (T + 1) :=
      ⟨hs.1, by linarith [hs.2, hτt, htT, hbase.hT]⟩
    have hPRval : refPathRatioJoint (T := T) (f := f) S W ref (s, Z0)
        = pathReferenceRatio S f W ref s Z0 := by
      dsimp [refPathRatioJoint]
      rw [if_pos hmem]
      have hfm : m3pFlowMod S s Z0 = S s Z0 := by
        dsimp [m3pFlowMod]
        rw [if_neg hZ0]
      unfold pathReferenceRatio
      rw [hfm]
    dsimp [Rj, E]
    rw [hPRval]
  have hE_ae_meas : AEMeasurable E ν := by
    refine hEm_meas.aemeasurable.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    exact (hE_eq s hs).symm
  -- per-b bound
  have hper : ∀ b : Fin l,
      (∫⁻ s in Set.Ioc 0 τ,
        ∫⁻ Z0, hInd Z0 * ENNReal.ofReal
          |pathLossTruncatedTransportField T S Φ (atest b) M s (S s Z0)|
          ∂μ0 ∂(volume : Measure ℝ))
        ≤ ENNReal.ofReal (Cf * (M : ℝ) ^ 4 * t *
            (N : ℝ) ^ (-(1 / 6 : ℝ) + 2 * γ / 3) *
            (Real.log (N : ℝ)) ^ (2 / 3 : ℝ)) := by
    intro b
    have hpoint : ∀ s ∈ Set.Ioc 0 τ,
        (∫⁻ Z0, hInd Z0 * ENNReal.ofReal
          |pathLossTruncatedTransportField T S Φ (atest b) M s (S s Z0)| ∂μ0)
          ≤ ENNReal.ofReal β * E s ^ (1 / 3 : ℝ) := by
      intro s hs
      have hsIcc : s ∈ Set.Icc (0 : ℝ) T :=
        ⟨le_of_lt hs.1, le_trans hs.2 (le_trans hτt htT)⟩
      have hsprof : s ∈ profileTimeInterval T :=
        ⟨hsIcc.1, by linarith [hsIcc.2, hbase.hT]⟩
      obtain ⟨hint, hnorm⟩ := hfield b s hsIcc
      let Q := referenceLaw f W N ref s
      let g : Config N → ℝ := fun z =>
        pathLossTruncatedTransportField T S Φ (atest b) M s z
      have hnorm' : configLpNorm Q (3 / 2 : ℝ) g ≤ β := by
        dsimp [β, Q, g]
        exact hnorm
      have hβ3 : (∫ Z : Config N, |g Z| ^ (3 / 2 : ℝ) ∂Q) ≤ β ^ (3 / 2 : ℝ) := by
        have h1 := m3p_configLpNorm_rpow_eq Q (p := (3 / 2 : ℝ)) (by norm_num) g
        rw [← h1]
        exact Real.rpow_le_rpow (m3p_configLpNorm_nonneg Q _ g) hnorm' (by norm_num)
      have hholder := m3p_holder_fixed_s_gen (hbase := hbase) (hS := hS) (hN := hN) hsprof hWc hWnn (ref := ref) hHmeas
        hβ0 hint hβ3
      -- `m3p_holder_fixed_s` uses `initialProductLaw`, matching `μ0`
      simpa [H, hInd, E, Q, g, μ0] using hholder
    calc (∫⁻ s in Set.Ioc 0 τ,
          ∫⁻ Z0, hInd Z0 * ENNReal.ofReal
            |pathLossTruncatedTransportField T S Φ (atest b) M s (S s Z0)|
            ∂μ0 ∂(volume : Measure ℝ))
        ≤ ∫⁻ s in Set.Ioc 0 τ, ENNReal.ofReal β * E s ^ (1 / 3 : ℝ)
            ∂(volume : Measure ℝ) := by
          refine lintegral_mono_ae ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
          exact hpoint s hs
      _ = ENNReal.ofReal β *
            ∫⁻ s in Set.Ioc 0 τ, E s ^ (1 / 3 : ℝ)
              ∂(volume : Measure ℝ) := by
          rw [lintegral_const_mul'' _ (hE_ae_meas.pow_const _)]
      _ ≤ ENNReal.ofReal β *
            ((∫⁻ s in Set.Ioc 0 τ, E s ∂(volume : Measure ℝ)) ^ (1 / 3 : ℝ) *
              ENNReal.ofReal (τ ^ (2 / 3 : ℝ))) := by
          exact mul_le_mul_right (m3p_time_holder hτ0 hE_ae_meas) (ENNReal.ofReal β)
      _ ≤ ENNReal.ofReal β *
            ((ENNReal.ofReal (t * (N : ℝ) ^ (2 * γ))) ^ (1 / 3 : ℝ) *
              ENNReal.ofReal (τ ^ (2 / 3 : ℝ))) := by
          have hEbound := m3p_E_integral_bound_gen hbase hN hS ht0 htT hτ0 hτt hWc hWnn (ref := ref)
            hHmeas (le_rfl : H ⊆ H)
          have hpow : (∫⁻ s in Set.Ioc 0 τ, E s ∂(volume : Measure ℝ)) ^ (1 / 3 : ℝ)
              ≤ (ENNReal.ofReal (t * (N : ℝ) ^ (2 * γ))) ^ (1 / 3 : ℝ) := by
            exact ENNReal.rpow_le_rpow hEbound (by norm_num)
          exact mul_le_mul_right (mul_le_mul_left hpow _) (ENNReal.ofReal β)
      _ = ENNReal.ofReal (β * ((t * (N : ℝ) ^ (2 * γ)) ^ (1 / 3 : ℝ) *
            τ ^ (2 / 3 : ℝ))) := by
          have htN_nn : 0 ≤ t * (N : ℝ) ^ (2 * γ) :=
            mul_nonneg ht0.le (Real.rpow_nonneg hNpos.le _)
          have h1 : (ENNReal.ofReal (t * (N : ℝ) ^ (2 * γ))) ^ (1 / 3 : ℝ)
              = ENNReal.ofReal ((t * (N : ℝ) ^ (2 * γ)) ^ (1 / 3 : ℝ)) :=
            ENNReal.ofReal_rpow_of_nonneg htN_nn (by norm_num)
          rw [h1, ← ENNReal.ofReal_mul (Real.rpow_nonneg htN_nn _),
            ← ENNReal.ofReal_mul hβ0]
      _ ≤ ENNReal.ofReal (Cf * (M : ℝ) ^ 4 * t *
            (N : ℝ) ^ (-(1 / 6 : ℝ) + 2 * γ / 3) *
            (Real.log (N : ℝ)) ^ (2 / 3 : ℝ)) := by
          refine ENNReal.ofReal_le_ofReal ?_
          dsimp [β]
          have ht13_nn : 0 ≤ t ^ (1 / 3 : ℝ) := Real.rpow_nonneg ht0.le _
          have hNexp_nn : 0 ≤ (N : ℝ) ^ (2 * γ) := Real.rpow_nonneg hNpos.le _
          have hsplit1 : (t * (N : ℝ) ^ (2 * γ)) ^ (1 / 3 : ℝ)
              = t ^ (1 / 3 : ℝ) * (N : ℝ) ^ (2 * γ / 3) := by
            rw [Real.mul_rpow ht0.le hNexp_nn]
            congr 1
            rw [← Real.rpow_mul hNpos.le]
            ring_nf
          have hτval : τ ^ (2 / 3 : ℝ) ≤ t ^ (2 / 3 : ℝ) :=
            Real.rpow_le_rpow hτ0 hτt (by norm_num)
          have htval : t ^ (1 / 3 : ℝ) * t ^ (2 / 3 : ℝ) = t := by
            rw [← Real.rpow_add ht0]
            norm_num
          have hNadd : (N : ℝ) ^ (-(1 / 6 : ℝ)) * (N : ℝ) ^ (2 * γ / 3)
              = (N : ℝ) ^ (-(1 / 6 : ℝ) + 2 * γ / 3) := by
            rw [← Real.rpow_add hNpos]
          have hstep : (t * (N : ℝ) ^ (2 * γ)) ^ (1 / 3 : ℝ) * τ ^ (2 / 3 : ℝ)
              ≤ t * (N : ℝ) ^ (2 * γ / 3) := by
            rw [hsplit1]
            calc t ^ (1 / 3 : ℝ) * (N : ℝ) ^ (2 * γ / 3) * τ ^ (2 / 3 : ℝ)
                = (t ^ (1 / 3 : ℝ) * τ ^ (2 / 3 : ℝ)) * (N : ℝ) ^ (2 * γ / 3) := by ring
              _ ≤ (t ^ (1 / 3 : ℝ) * t ^ (2 / 3 : ℝ)) * (N : ℝ) ^ (2 * γ / 3) := by
                  refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hNpos.le _)
                  exact mul_le_mul_of_nonneg_left hτval ht13_nn
              _ = t * (N : ℝ) ^ (2 * γ / 3) := by rw [htval]
          calc Cf * (M : ℝ) ^ 4 * (N : ℝ) ^ (-(1 / 6 : ℝ)) *
                (Real.log (N : ℝ)) ^ (2 / 3 : ℝ) *
                ((t * (N : ℝ) ^ (2 * γ)) ^ (1 / 3 : ℝ) * τ ^ (2 / 3 : ℝ))
              ≤ Cf * (M : ℝ) ^ 4 * (N : ℝ) ^ (-(1 / 6 : ℝ)) *
                (Real.log (N : ℝ)) ^ (2 / 3 : ℝ) *
                (t * (N : ℝ) ^ (2 * γ / 3)) := by
                  refine mul_le_mul_of_nonneg_left hstep ?_
                  positivity
            _ = Cf * (M : ℝ) ^ 4 * t *
                ((N : ℝ) ^ (-(1 / 6 : ℝ)) * (N : ℝ) ^ (2 * γ / 3)) *
                (Real.log (N : ℝ)) ^ (2 / 3 : ℝ) := by ring
            _ = Cf * (M : ℝ) ^ 4 * t *
                (N : ℝ) ^ (-(1 / 6 : ℝ) + 2 * γ / 3) *
                (Real.log (N : ℝ)) ^ (2 / 3 : ℝ) := by rw [hNadd]
  -- sum over `b`
  calc (∫⁻ Z0, Set.indicator H (fun _ => (1 : ℝ≥0∞)) Z0 *
        ENNReal.ofReal (∑ b : Fin l, ∫ s in (0 : ℝ)..τ,
          |pathLossTruncatedTransportField T S Φ (atest b) M s (S s Z0)|)
        ∂μ0)
      = ∑ b : Fin l, ∫⁻ s in Set.Ioc 0 τ,
          ∫⁻ Z0, hInd Z0 * ENNReal.ofReal
            |pathLossTruncatedTransportField T S Φ (atest b) M s (S s Z0)|
            ∂μ0 ∂(volume : Measure ℝ) :=
        m3p_lintegral_time_swap hbase hframe hN hS hτ0 (le_trans hτt htT)
          hHmeas ha hM hA
    _ ≤ ∑ _b : Fin l, ENNReal.ofReal (Cf * (M : ℝ) ^ 4 * t *
          (N : ℝ) ^ (-(1 / 6 : ℝ) + 2 * γ / 3) *
          (Real.log (N : ℝ)) ^ (2 / 3 : ℝ)) :=
        Finset.sum_le_sum fun b _ => hper b
    _ = ENNReal.ofReal ((l : ℝ) * (Cf * (M : ℝ) ^ 4 * t *
          (N : ℝ) ^ (-(1 / 6 : ℝ) + 2 * γ / 3) *
          (Real.log (N : ℝ)) ^ (2 / 3 : ℝ))) := by
        have hnn : 0 ≤ Cf * (M : ℝ) ^ 4 * t *
            (N : ℝ) ^ (-(1 / 6 : ℝ) + 2 * γ / 3) *
            (Real.log (N : ℝ)) ^ (2 / 3 : ℝ) := by
          have h1 : 0 ≤ (N : ℝ) ^ (-(1 / 6 : ℝ) + 2 * γ / 3) :=
            Real.rpow_nonneg hNpos.le _
          have h2 : 0 ≤ (Real.log (N : ℝ)) ^ (2 / 3 : ℝ) :=
            Real.rpow_nonneg hlogN_nn _
          positivity
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg l), mul_comm]
    _ = ENNReal.ofReal (Cf * (l : ℝ) * (M : ℝ) ^ 4 * t *
          (N : ℝ) ^ (-(1 / 6 : ℝ) + 2 * γ / 3) *
          (Real.log (N : ℝ)) ^ (2 / 3 : ℝ)) := by
        congr 1
        ring

end

end RieszChaos.ProofsB
