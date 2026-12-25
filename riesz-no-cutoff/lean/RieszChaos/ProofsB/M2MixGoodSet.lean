module

public import RieszChaos.ProofsB.M2MixPredicates
public import RieszChaos.ProofsB.PathwiseComparisonGoodSet

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology InnerProduct InnerProductSpace BigOperators ENNReal

namespace RieszChaos.ProofsB.Mixture

open RieszChaos RieszChaos.Proofs RieszChaos.ProofsB

variable {T : ℝ} {f : ℝ → Phase → ℝ}


open RieszChaos RieszChaos.Proofs

variable {T : ℝ} {f : ℝ → Phase → ℝ}

lemma m2mix_frozen_lintegral_bound
    [IsFiniteMeasure (vlasovMeasure f 0)]
    (hbase : PathLossProfile T f) {Φ : ℝ → ℝ → Phase → Phase}
    (hframe : IsVlasovFrame 2 T f Φ)
    {W : Phase → ℝ} {Mbound : ℝ} (hW : IsReferenceMixtureDensity W Mbound)
    {N : ℕ} (hN : 2 ≤ N) {S : ℝ → Config N → Config N} (hS : IsRieszParticleFlow 2 S)
    {t τ : ℝ} (m : ℕ → ℕ) {C3 γ Cb : ℝ}
    (ht0 : 0 < t) (htT : t ≤ T) (hτ0 : 0 ≤ τ) (hτt : τ ≤ t)
    {l : ℕ} (F : GaussPLTestFamily (vlasovMeasure f 0) m C3 N l)
    {atest : Fin l → ℝ → Phase → ℝ}
    (hback : ∀ b : Fin l, IsBackwardTest 2 T f Φ (atest b) ∧
      atest b τ = F.φ b ∧
      ∀ s ∈ profileTimeInterval T,
        IsCbOneBound (atest b s) (Cb * (m N : ℝ) ^ 4))
    {M : ℕ} (hM1 : 1 ≤ M)
    (hA_M : ∀ b : Fin l, ∀ s ∈ Set.Icc (0 : ℝ) T,
      IsCbOneBound (atest b s) ((M : ℝ) ^ 4))
    {Cf : ℝ} (hCf0 : 0 ≤ Cf)
    (hfield : ∀ b : Fin l, ∀ s ∈ Set.Icc (0 : ℝ) T,
      let Q := referenceLaw f W N .mixture s
      let g : Config N → ℝ := fun z =>
        pathLossTruncatedTransportField T S Φ (atest b) M s z
      Integrable (fun z => |g z| ^ (3 / 2 : ℝ)) Q ∧
      configLpNorm Q (3 / 2 : ℝ) g ≤ Cf * (M : ℝ) ^ 4 * (N : ℝ) ^ (-(1 / 6 : ℝ)) *
        (Real.log (N : ℝ)) ^ (2 / 3 : ℝ))
    {Csep : ℝ} (hCsep0 : 0 ≤ Csep)
    (hsepBound : ∀ t' : ℝ, 0 < t' → t' ≤ T →
      (initialProductLaw (f 0) N).real
        {Z0 : Config N | ∃ s : ℝ, s ∈ Set.Icc 0 t' ∧
          ¬ minSeparationAtLeast ((N : ℝ) ^ (-(3 : ℝ))) (S s Z0)} ≤
        Csep / (N : ℝ)) :
    (∫⁻ Z0 : Config N,
      Set.indicator {Z0 : Config N |
        pathVN S f W .mixture t Z0 ≤ γ * Real.log (N : ℝ)}
        (fun _ => (1 : ℝ≥0∞)) Z0 *
      ENNReal.ofReal
        (∑ b : Fin l,
          |gaussPLVectorX Φ τ (F.φ) (S τ Z0) b -
            empiricalField (fun z : Phase => atest b 0 z) Z0|)
      ∂(initialProductLaw (f 0) N))
      ≤ ENNReal.ofReal
          (Cf * (l : ℝ) * (M : ℝ) ^ 4 * t *
            (N : ℝ) ^ (-(1 / 6 : ℝ) + 2 * γ / 3) *
            (Real.log (N : ℝ)) ^ (2 / 3 : ℝ)) +
        ENNReal.ofReal
          ((l : ℝ) * Real.sqrt (N : ℝ) *
            (max C3 0 * ((m N : ℕ) : ℝ) ^ 6 + max Cb 0 * ((m N : ℕ) : ℝ) ^ 4) *
            (Csep / (N : ℝ))) := by
  classical
  let μ0 := initialProductLaw (f 0) N
  haveI hμ0prob : IsProbabilityMeasure μ0 :=
    isProbabilityMeasure_initialProductLaw_of_pathLossProfile hbase N
  haveI hμ0fin : IsFiniteMeasure μ0 := ⟨by rw [measure_univ]; exact ENNReal.one_lt_top⟩
  let H : Set (Config N) := {Z0 : Config N |
    pathVN S f W .mixture t Z0 ≤ γ * Real.log (N : ℝ)}
  have hHmeas : MeasurableSet H :=
    measurableSet_le (measurable_pathVN_of_profile hbase hW.continuous
      hW.nonneg hN hS htT) measurable_const
  let Bcrude : ℝ := (l : ℝ) * Real.sqrt (N : ℝ) *
    (max C3 0 * ((m N : ℕ) : ℝ) ^ 6 + max Cb 0 * ((m N : ℕ) : ℝ) ^ 4)
  have hBcrude0 : 0 ≤ Bcrude := by
    dsimp [Bcrude]
    have h1 : 0 ≤ (l : ℝ) := Nat.cast_nonneg l
    have h2 : 0 ≤ Real.sqrt (N : ℝ) := Real.sqrt_nonneg _
    have h3 : 0 ≤ max C3 0 * ((m N : ℕ) : ℝ) ^ 6 :=
      mul_nonneg (le_max_right _ _) (pow_nonneg (Nat.cast_nonneg _) 6)
    have h4 : 0 ≤ max Cb 0 * ((m N : ℕ) : ℝ) ^ 4 :=
      mul_nonneg (le_max_right _ _) (pow_nonneg (Nat.cast_nonneg _) 4)
    positivity
  let BadSet : Set (Config N) :=
    {Z0 : Config N | ∃ s : ℝ, s ∈ Set.Icc 0 t ∧
      ¬ minSeparationAtLeast ((N : ℝ) ^ (-(3 : ℝ))) (S s Z0)}
  let Tset : Set (Config N) := toMeasurable μ0 BadSet
  have hTmeas : MeasurableSet Tset := measurableSet_toMeasurable μ0 BadSet
  have hsubBad : BadSet ⊆ Tset := subset_toMeasurable μ0 BadSet
  have hTmeasure : μ0 Tset = μ0 BadSet := measure_toMeasurable BadSet
  have hBadFin : μ0 BadSet < (⊤ : ℝ≥0∞) := by
    have hle : μ0 BadSet ≤ μ0 Set.univ := measure_mono (Set.subset_univ _)
    rw [measure_univ] at hle
    exact lt_of_le_of_lt hle ENNReal.one_lt_top
  have hT_le : μ0 Tset ≤ ENNReal.ofReal (Csep / (N : ℝ)) := by
    rw [hTmeasure]
    have hreal := hsepBound t ht0 htT
    have hμeq : μ0 BadSet = ENNReal.ofReal (μ0.real BadSet) := by
      rw [measureReal_def]
      exact (ENNReal.ofReal_toReal hBadFin.ne).symm
    rw [hμeq]
    exact ENNReal.ofReal_le_ofReal hreal
  let Ffrozen : Config N → ℝ := fun Z0 =>
    if Z0 ∈ H then
      ∑ b : Fin l,
        |gaussPLVectorX Φ τ (F.φ) (S τ Z0) b -
          empiricalField (fun z : Phase => atest b 0 z) Z0|
    else 0
  let Fgood : Config N → ℝ := fun Z0 =>
    if Z0 ∈ H then
      if (∀ s ∈ Set.Icc (0 : ℝ) τ,
          minSeparationAtLeast ((N : ℝ) ^ (-(3 : ℝ))) (S s Z0)) then
        ∑ b : Fin l,
          |gaussPLVectorX Φ τ (F.φ) (S τ Z0) b -
            empiricalField (fun z : Phase => atest b 0 z) Z0|
      else 0
    else 0
  have h_eq_compl : ∀ Z0 : Config N, Z0 ∈ Tsetᶜ → Ffrozen Z0 = Fgood Z0 := by
    intro Z0 hZ0
    have hnotT : Z0 ∉ Tset := hZ0
    have hSepT : ∀ s ∈ Set.Icc (0 : ℝ) t,
        minSeparationAtLeast ((N : ℝ) ^ (-(3 : ℝ))) (S s Z0) := by
      intro s hs
      by_contra hns
      exact hnotT (hsubBad ⟨s, hs, hns⟩)
    have hSepτ : ∀ s ∈ Set.Icc (0 : ℝ) τ,
        minSeparationAtLeast ((N : ℝ) ^ (-(3 : ℝ))) (S s Z0) :=
      fun s hs => hSepT s ⟨hs.1, le_trans hs.2 hτt⟩
    by_cases hZH : Z0 ∈ H
    · simp only [Ffrozen, Fgood, if_pos hZH, if_pos hSepτ]
    · have hnot : ¬ Z0 ∈ H := hZH
      simp only [Ffrozen, Fgood, if_neg hnot]
  have h_bound_T : ∀ Z0 : Config N, Z0 ∈ Tset → Ffrozen Z0 ≤ Bcrude := by
    let Sfam : (k : ℕ) → ℝ → Config k → Config k := fun k =>
      if h : k = N then h ▸ S else fun _ Z => Z
    have hSfamN : IsRieszParticleFlow 2 (Sfam N) := by
      have hEq : Sfam N = S := by
        dsimp [Sfam]
        simp
      rw [hEq]
      exact hS
    intro Z0 hZ0
    by_cases hZH : Z0 ∈ H
    · have hF : Ffrozen Z0 =
          ∑ b : Fin l,
            |gaussPLVectorX Φ τ (F.φ) (S τ Z0) b -
              empiricalField (fun z : Phase => atest b 0 z) Z0| := by
        simp only [Ffrozen, if_pos hZH]
      rw [hF]
      have hcrude := m3_crude_sum_bound (Φ := Φ) hbase hframe hN
        (S := Sfam) hSfamN (_γ := γ) F hback Z0
      have hSval : Sfam N = S := by dsimp [Sfam]; simp
      simpa only [Bcrude, hSval, mul_assoc] using hcrude
    · have hF : Ffrozen Z0 = 0 := by simp only [Ffrozen, if_neg hZH]
      rw [hF]
      exact hBcrude0
  -- identify the indicator form with `Ffrozen`
  have hind_eq : (∫⁻ Z0 : Config N,
      Set.indicator H (fun _ => (1 : ℝ≥0∞)) Z0 *
        ENNReal.ofReal
          (∑ b : Fin l,
            |gaussPLVectorX Φ τ (F.φ) (S τ Z0) b -
              empiricalField (fun z : Phase => atest b 0 z) Z0|)
        ∂μ0)
      = ∫⁻ Z0 : Config N, ENNReal.ofReal (Ffrozen Z0) ∂μ0 := by
    refine lintegral_congr fun Z0 => ?_
    by_cases hZH : Z0 ∈ H
    · simp only [Set.indicator_of_mem hZH, one_mul, Ffrozen, if_pos hZH]
    · simp only [Set.indicator_of_notMem hZH, zero_mul, Ffrozen, if_neg hZH,
        ENNReal.ofReal_zero]
  rw [hind_eq]
  -- split the lintegral over the measurable set `Tset`
  have hsplit := lintegral_add_compl (μ := μ0)
    (fun Z0 : Config N => ENNReal.ofReal (Ffrozen Z0)) hTmeas
  rw [← hsplit]
  have hterm_T : (∫⁻ Z0 in Tset, ENNReal.ofReal (Ffrozen Z0) ∂μ0)
      ≤ ENNReal.ofReal (Bcrude * (Csep / (N : ℝ))) := by
    calc (∫⁻ Z0 in Tset, ENNReal.ofReal (Ffrozen Z0) ∂μ0)
        ≤ ∫⁻ Z0 in Tset, ENNReal.ofReal Bcrude ∂μ0 := by
          refine lintegral_mono_ae ?_
          filter_upwards [ae_restrict_mem hTmeas] with Z0 hZ0
          exact ENNReal.ofReal_le_ofReal (h_bound_T Z0 hZ0)
      _ = ENNReal.ofReal Bcrude * μ0 Tset := by rw [setLIntegral_const]
      _ ≤ ENNReal.ofReal Bcrude * ENNReal.ofReal (Csep / (N : ℝ)) :=
          mul_le_mul_right hT_le _
      _ = ENNReal.ofReal (Bcrude * (Csep / (N : ℝ))) := by
          rw [← ENNReal.ofReal_mul hBcrude0]
  have hterm_compl : (∫⁻ Z0 in Tsetᶜ, ENNReal.ofReal (Ffrozen Z0) ∂μ0)
      ≤ ENNReal.ofReal
          (Cf * (l : ℝ) * (M : ℝ) ^ 4 * t *
            (N : ℝ) ^ (-(1 / 6 : ℝ) + 2 * γ / 3) *
            (Real.log (N : ℝ)) ^ (2 / 3 : ℝ)) := by
    calc (∫⁻ Z0 in Tsetᶜ, ENNReal.ofReal (Ffrozen Z0) ∂μ0)
        = ∫⁻ Z0 in Tsetᶜ, ENNReal.ofReal (Fgood Z0) ∂μ0 := by
          refine lintegral_congr_ae ?_
          filter_upwards [ae_restrict_mem hTmeas.compl] with Z0 hZ0
          rw [h_eq_compl Z0 hZ0]
      _ ≤ ∫⁻ Z0, ENNReal.ofReal (Fgood Z0) ∂μ0 := by
          rw [← lintegral_indicator hTmeas.compl (fun Z0 => ENNReal.ofReal (Fgood Z0))]
          refine lintegral_mono fun Z0 => ?_
          by_cases hZ : Z0 ∈ Tsetᶜ
          · rw [Set.indicator_of_mem hZ]
          · rw [Set.indicator_of_notMem hZ]
            simp
      _ ≤ ENNReal.ofReal
            (Cf * (l : ℝ) * (M : ℝ) ^ 4 * t *
              (N : ℝ) ^ (-(1 / 6 : ℝ) + 2 * γ / 3) *
              (Real.log (N : ℝ)) ^ (2 / 3 : ℝ)) :=
          m2mix_goodSet_lintegral_bound (γ := γ) hbase hframe hW hN hS m
            (C3 := C3) (Cb := Cb) ht0 htT hτ0 hτt F hback hM1 hA_M hCf0 hfield
  have hCsepN_nn : 0 ≤ Csep / (N : ℝ) := by
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
    positivity
  have hBfin_nn : 0 ≤ Bcrude * (Csep / (N : ℝ)) := mul_nonneg hBcrude0 hCsepN_nn
  have hRHS_nn : 0 ≤ Cf * (l : ℝ) * (M : ℝ) ^ 4 * t *
      (N : ℝ) ^ (-(1 / 6 : ℝ) + 2 * γ / 3) *
      (Real.log (N : ℝ)) ^ (2 / 3 : ℝ) := by
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
    have hlogN_nn : 0 ≤ Real.log (N : ℝ) := by
      refine Real.log_nonneg ?_
      exact_mod_cast (show 1 ≤ N by omega)
    have h1 : 0 ≤ (N : ℝ) ^ (-(1 / 6 : ℝ) + 2 * γ / 3) :=
      Real.rpow_nonneg hNpos.le _
    have h2 : 0 ≤ (Real.log (N : ℝ)) ^ (2 / 3 : ℝ) := Real.rpow_nonneg hlogN_nn _
    positivity
  calc (∫⁻ Z0 in Tset, ENNReal.ofReal (Ffrozen Z0) ∂μ0) +
        (∫⁻ Z0 in Tsetᶜ, ENNReal.ofReal (Ffrozen Z0) ∂μ0)
      ≤ ENNReal.ofReal (Bcrude * (Csep / (N : ℝ))) +
          ENNReal.ofReal
            (Cf * (l : ℝ) * (M : ℝ) ^ 4 * t *
              (N : ℝ) ^ (-(1 / 6 : ℝ) + 2 * γ / 3) *
              (Real.log (N : ℝ)) ^ (2 / 3 : ℝ)) :=
        add_le_add hterm_T hterm_compl
    _ = ENNReal.ofReal
          (Cf * (l : ℝ) * (M : ℝ) ^ 4 * t *
            (N : ℝ) ^ (-(1 / 6 : ℝ) + 2 * γ / 3) *
            (Real.log (N : ℝ)) ^ (2 / 3 : ℝ)) +
          ENNReal.ofReal (Bcrude * (Csep / (N : ℝ))) := by rw [add_comm]
    _ = ENNReal.ofReal
          (Cf * (l : ℝ) * (M : ℝ) ^ 4 * t *
            (N : ℝ) ^ (-(1 / 6 : ℝ) + 2 * γ / 3) *
            (Real.log (N : ℝ)) ^ (2 / 3 : ℝ) +
            Bcrude * (Csep / (N : ℝ))) := by
        rw [ENNReal.ofReal_add hRHS_nn hBfin_nn]
    _ = ENNReal.ofReal
          (Cf * (l : ℝ) * (M : ℝ) ^ 4 * t *
            (N : ℝ) ^ (-(1 / 6 : ℝ) + 2 * γ / 3) *
            (Real.log (N : ℝ)) ^ (2 / 3 : ℝ)) +
          ENNReal.ofReal
            ((l : ℝ) * Real.sqrt (N : ℝ) *
              (max C3 0 * ((m N : ℕ) : ℝ) ^ 6 + max Cb 0 * ((m N : ℕ) : ℝ) ^ 4) *
              (Csep / (N : ℝ))) := by
        rw [ENNReal.ofReal_add hRHS_nn hBfin_nn]


/-- Corrected combined comparison bound: the literal frozen
`GaussianPathwiseComparisonBound` is strengthened by (i) the family-size
bound `l ≤ C6 (m N)^6`, (ii) the profile/frame data in the theorem
hypotheses, and (iii) the explicit small-time arithmetic hypothesis
`(m N)^2 N^{-1/2} ≤ t N^{-1/6+2γ/3} (log N)^{2/3}` which dominates the
bad-separation term `C (m N)^12 N^{-1/2}`.  The separation indicator is
not needed in the integrand once the bad term is controlled by this
arithmetic condition. -/
def MixturePathwiseComparisonBoundCorrected
    [IsFiniteMeasure (vlasovMeasure f 0)]
    (Φ : ℝ → ℝ → Phase → Phase) (W : Phase → ℝ) (m : ℕ → ℕ)
    (C3 γ Cb C6 : ℝ) : Prop := by
  classical
  exact ∃ C : ℝ, 0 ≤ C ∧
    ∀ (S : (N : ℕ) → ℝ → Config N → Config N),
      (∀ N : ℕ, IsRieszParticleFlow 2 (S N)) →
    ∀ (N : ℕ), 2 ≤ N → ∀ (t : ℝ), 0 < t → t ≤ T →
    ∀ (τ : ℝ), t / 2 ≤ τ → τ ≤ t →
    ∀ (l : ℕ) (F : GaussPLTestFamily (vlasovMeasure f 0) m C3 N l),
    ∀ (atest : Fin l → ℝ → Phase → ℝ),
      (∀ b : Fin l, IsBackwardTest 2 T f Φ (atest b) ∧
        atest b τ = F.φ b ∧
        ∀ s ∈ profileTimeInterval T,
          IsCbOneBound (atest b s) (Cb * (m N : ℝ) ^ 4)) →
      (l : ℝ) ≤ C6 * (m N : ℝ) ^ 6 →
      (∫ Z0 : Config N,
          (if pathVN (S N) f W .mixture t Z0 ≤ γ * Real.log (N : ℝ)
            then ∑ b : Fin l,
              |gaussPLVectorX Φ τ (F.φ) (S N τ Z0) b -
                empiricalField (fun z : Phase => atest b 0 z) Z0|
            else 0) ∂(initialProductLaw (f 0) N)) ≤
        C * t * ((m N : ℕ) : ℝ) ^ 10 *
          (N : ℝ) ^ (-(1 / 6 : ℝ) + 2 * γ / 3) *
          (Real.log (N : ℝ)) ^ (2 / 3 : ℝ)

theorem m2mix_pathwiseComparison_of_profile_of_smallTime
    [IsFiniteMeasure (vlasovMeasure f 0)]
    (hbase : PathLossProfile T f) {Φ : ℝ → ℝ → Phase → Phase}
    (hframe : IsVlasovFrame 2 T f Φ)
    {W : Phase → ℝ} {Mbound : ℝ} (hMbound : 0 < Mbound)
    (hW : IsReferenceMixtureDensity W Mbound)
    (m : ℕ → ℕ) (C3 γ Cb C6 : ℝ)
    (hsmall : ∀ (N : ℕ) (t : ℝ), 2 ≤ N → 0 < t → t ≤ T →
      ((m N : ℕ) : ℝ) ^ 2 * (N : ℝ) ^ (-(1 / 2 : ℝ)) ≤
        t * (N : ℝ) ^ (-(1 / 6 : ℝ) + 2 * γ / 3) *
          (Real.log (N : ℝ)) ^ (2 / 3 : ℝ)) :
    MixturePathwiseComparisonBoundCorrected (T := T) (f := f) Φ W m C3 γ Cb C6 := by
  classical
  obtain ⟨Cf, hCf0, hCf⟩ := pathLoss_eq_field_truncated_p32_closed hbase hframe Mbound hMbound
  obtain ⟨Csep, hCsep0, hCsep⟩ :=
    gaussianSeparationEvent_of_profile (T := T) hbase T
  let K : ℕ := Nat.ceil (max Cb 0 + 1)
  have hK1 : 0 < K := by
    have hle : max Cb 0 + 1 ≤ (K : ℝ) := Nat.le_ceil _
    have hpos : (0 : ℝ) < max Cb 0 + 1 := by positivity
    have hKR : (0 : ℝ) < (K : ℝ) := lt_of_lt_of_le hpos hle
    exact_mod_cast hKR
  have hK1le : 1 ≤ K := hK1
  have hCbK4 : Cb ≤ (K : ℝ) ^ 4 := by
    have hle : max Cb 0 + 1 ≤ (K : ℝ) := Nat.le_ceil _
    have hCb_le : Cb ≤ (K : ℝ) := by
      have h1 : Cb ≤ max Cb 0 := le_max_left _ _
      linarith
    have hKge1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK1le
    have hKle : (K : ℝ) ≤ (K : ℝ) ^ 4 := by
      have hpow : (K : ℝ) ^ 1 ≤ (K : ℝ) ^ 4 :=
        pow_le_pow_right₀ hKge1 (by norm_num)
      simpa using hpow
    exact le_trans hCb_le hKle
  let Cg : ℝ := Cf * (K : ℝ) ^ 4 * max C6 0
  let Cbad0 : ℝ := max C6 0 * (max C3 0 + max Cb 0) * Csep
  let Cconst : ℝ := Cg + Cbad0
  have hCg0 : 0 ≤ Cg := by
    dsimp [Cg]
    have h1 : 0 ≤ (K : ℝ) ^ 4 := pow_nonneg (Nat.cast_nonneg K) 4
    have h2 : 0 ≤ max C6 0 := le_max_right _ _
    positivity
  have hCbad00 : 0 ≤ Cbad0 := by
    dsimp [Cbad0]
    have h1 : 0 ≤ max C6 0 := le_max_right _ _
    have h2 : 0 ≤ max C3 0 + max Cb 0 := by
      have := le_max_right C3 0
      have := le_max_right Cb 0
      positivity
    positivity
  have hCconst0 : 0 ≤ Cconst := add_nonneg hCg0 hCbad00
  refine ⟨Cconst, hCconst0, ?_⟩
  intro S hS N hN t ht0 htT τ hτhalf hτt l F atest hback hl
  have hτ0 : 0 ≤ τ := le_trans (by linarith : 0 ≤ t / 2) hτhalf
  have hτT : τ ≤ T := le_trans hτt htT
  let μ0 := initialProductLaw (f 0) N
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hlogN_nn : 0 ≤ Real.log (N : ℝ) := by
    refine Real.log_nonneg ?_
    exact_mod_cast (show 1 ≤ N by omega)
  let Wt : ℝ := t * ((m N : ℕ) : ℝ) ^ 10 *
    (N : ℝ) ^ (-(1 / 6 : ℝ) + 2 * γ / 3) *
    (Real.log (N : ℝ)) ^ (2 / 3 : ℝ)
  have hW_nn : 0 ≤ Wt := by
    dsimp [Wt]
    have h1 : 0 ≤ (N : ℝ) ^ (-(1 / 6 : ℝ) + 2 * γ / 3) :=
      Real.rpow_nonneg hNpos.le _
    have h2 : 0 ≤ (Real.log (N : ℝ)) ^ (2 / 3 : ℝ) :=
      Real.rpow_nonneg hlogN_nn _
    have h3 : 0 ≤ ((m N : ℕ) : ℝ) ^ 10 := pow_nonneg (Nat.cast_nonneg _) 10
    positivity
  have hRHS_nn : 0 ≤ Cconst * Wt := mul_nonneg hCconst0 hW_nn
  have hRHS'_nn : 0 ≤ Cconst * t * ((m N : ℕ) : ℝ) ^ 10 *
      (N : ℝ) ^ (-(1 / 6 : ℝ) + 2 * γ / 3) *
      (Real.log (N : ℝ)) ^ (2 / 3 : ℝ) := by
    simpa only [Wt, mul_assoc] using hRHS_nn
  by_cases hl0 : l = 0
  · subst hl0
    have hzero : ∀ Z0 : Config N,
        (if pathVN (S N) f W .mixture t Z0 ≤ γ * Real.log (N : ℝ)
          then
            ∑ b : Fin 0,
              |gaussPLVectorX Φ τ (F.φ) (S N τ Z0) b -
                empiricalField (fun z : Phase => atest b 0 z) Z0|
          else 0) = 0 := by
      intro Z0
      by_cases hH : pathVN (S N) f W .mixture t Z0 ≤ γ * Real.log (N : ℝ)
      · simp [hH]
      · simp [hH]
    have hres := m3p_integral_le_of_pointwise_zero (μ := μ0) hzero hRHS'_nn
    simpa [μ0] using hres
  · have hlpos : 0 < (l : ℝ) := by
      have : 1 ≤ l := Nat.one_le_iff_ne_zero.mpr hl0
      exact_mod_cast this
    have hmN0 : m N ≠ 0 := by
      intro h0
      have hle : (l : ℝ) ≤ C6 * ((0 : ℕ) : ℝ) ^ 6 := by
        simpa [h0] using hl
      have : (l : ℝ) ≤ 0 := by simpa using hle
      linarith
    have hmN1 : 1 ≤ m N := Nat.one_le_iff_ne_zero.mpr hmN0
    have hC6pos : 0 < C6 := by
      have hmNposR : (0 : ℝ) < ((m N : ℕ) : ℝ) := by
        exact_mod_cast (Nat.pos_of_ne_zero hmN0)
      have hpow : 0 < ((m N : ℕ) : ℝ) ^ 6 := pow_pos hmNposR 6
      by_contra hnot
      have hC6le : C6 ≤ 0 := le_of_not_gt hnot
      have hmul : C6 * ((m N : ℕ) : ℝ) ^ 6 ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hC6le (pow_nonneg hmNposR.le 6)
      linarith
    by_cases hCbpos : 0 < Cb
    · -- main case
      let M : ℕ := K * m N
      have hM1 : 1 ≤ M := by
        have : 0 < M := Nat.mul_pos hK1 (Nat.pos_of_ne_zero hmN0)
        omega
      have hA_M : ∀ b : Fin l, ∀ s ∈ Set.Icc (0 : ℝ) T,
          IsCbOneBound (atest b s) ((M : ℝ) ^ 4) := by
        intro b s hs
        have hsprof : s ∈ profileTimeInterval T :=
          ⟨hs.1, by linarith [hs.2, hbase.hT]⟩
        have hb := (hback b).2.2 s hsprof
        refine m3p_isCbOneBound_mono hb ?_
        have hMcast : (M : ℝ) = (K : ℝ) * ((m N : ℕ) : ℝ) := by simp [M]
        rw [hMcast, mul_pow]
        refine mul_le_mul_of_nonneg_right hCbK4 ?_
        exact pow_nonneg (Nat.cast_nonneg _) 4
      have hfield : ∀ b : Fin l, ∀ s ∈ Set.Icc (0 : ℝ) T,
          let Q := referenceLaw f W N .mixture s
          let g : Config N → ℝ := fun z =>
            pathLossTruncatedTransportField T (S N) Φ (atest b) M s z
          Integrable (fun z => |g z| ^ (3 / 2 : ℝ)) Q ∧
          configLpNorm Q (3 / 2 : ℝ) g ≤ Cf * (M : ℝ) ^ 4 * (N : ℝ) ^ (-(1 / 6 : ℝ)) *
            (Real.log (N : ℝ)) ^ (2 / 3 : ℝ) := by
        intro b s hs
        obtain ⟨hint, hnorm⟩ := hCf .mixture W (fun _ => hW) N hN (S N) (hS N) s hs
          (atest b) (hback b).1 M hM1 (hA_M b s hs)
        exact ⟨hint, hnorm⟩
      -- frozen lintegral bound
      have hfrozen := m2mix_frozen_lintegral_bound (γ := γ) hbase hframe hW hN (hS N) m
        (C3 := C3) (Cb := Cb) ht0 htT hτ0 hτt F hback hM1 hA_M hCf0 hfield
        hCsep0 (fun t' ht' ht'T => hCsep S hS N hN t' ht' ht'T)
      let AbsSum : Config N → ℝ := fun Z0 =>
        ∑ b : Fin l,
          |gaussPLVectorX Φ τ (F.φ) (S N τ Z0) b -
            empiricalField (fun z : Phase => atest b 0 z) Z0|
      let Ffrozen : Config N → ℝ := fun Z0 =>
        if pathVN (S N) f W .mixture t Z0 ≤ γ * Real.log (N : ℝ)
        then AbsSum Z0 else 0
      let RHSg : ℝ := Cf * (l : ℝ) * (M : ℝ) ^ 4 * t *
        (N : ℝ) ^ (-(1 / 6 : ℝ) + 2 * γ / 3) *
        (Real.log (N : ℝ)) ^ (2 / 3 : ℝ)
      let Tbad : ℝ := (l : ℝ) * Real.sqrt (N : ℝ) *
        (max C3 0 * ((m N : ℕ) : ℝ) ^ 6 + max Cb 0 * ((m N : ℕ) : ℝ) ^ 4) *
        (Csep / (N : ℝ))
      have hRHSg_nn : 0 ≤ RHSg := by
        dsimp [RHSg]
        have h1 : 0 ≤ (N : ℝ) ^ (-(1 / 6 : ℝ) + 2 * γ / 3) :=
          Real.rpow_nonneg hNpos.le _
        have h2 : 0 ≤ (Real.log (N : ℝ)) ^ (2 / 3 : ℝ) :=
          Real.rpow_nonneg hlogN_nn _
        positivity
      have hTbad_nn : 0 ≤ Tbad := by
        dsimp [Tbad]
        have h1 : 0 ≤ (l : ℝ) := Nat.cast_nonneg l
        have h2 : 0 ≤ Real.sqrt (N : ℝ) := Real.sqrt_nonneg _
        have h3 : 0 ≤ max C3 0 * ((m N : ℕ) : ℝ) ^ 6 :=
          mul_nonneg (le_max_right _ _) (pow_nonneg (Nat.cast_nonneg _) 6)
        have h4 : 0 ≤ max Cb 0 * ((m N : ℕ) : ℝ) ^ 4 :=
          mul_nonneg (le_max_right _ _) (pow_nonneg (Nat.cast_nonneg _) 4)
        have h5 : 0 ≤ Csep / (N : ℝ) := by positivity
        positivity
      have hneg_eq : (∫⁻ Z0 : Config N, ENNReal.ofReal (Ffrozen Z0) ∂μ0)
          = ∫⁻ Z0 : Config N,
              Set.indicator {Z0 : Config N |
                pathVN (S N) f W .mixture t Z0 ≤ γ * Real.log (N : ℝ)}
                (fun _ => (1 : ℝ≥0∞)) Z0 *
              ENNReal.ofReal (AbsSum Z0) ∂μ0 := by
        refine lintegral_congr fun Z0 => ?_
        by_cases hH : pathVN (S N) f W .mixture t Z0 ≤ γ * Real.log (N : ℝ)
        · simp only [Ffrozen, if_pos hH, Set.indicator_of_mem (show Z0 ∈
            {Z0 : Config N | pathVN (S N) f W .mixture t Z0 ≤ γ * Real.log (N : ℝ)}
            from hH), one_mul]
        · have hnot : ¬ Z0 ∈ {Z0 : Config N |
              pathVN (S N) f W .mixture t Z0 ≤ γ * Real.log (N : ℝ)} := hH
          simp only [Ffrozen, if_neg hH, Set.indicator_of_notMem hnot, zero_mul,
            ENNReal.ofReal_zero]
      have hlin : (∫⁻ Z0 : Config N, ENNReal.ofReal (Ffrozen Z0) ∂μ0)
          ≤ ENNReal.ofReal (RHSg + Tbad) := by
        rw [hneg_eq]
        refine le_trans hfrozen ?_
        rw [ENNReal.ofReal_add hRHSg_nn hTbad_nn]
      have hFnn : ∀ Z0 : Config N, 0 ≤ Ffrozen Z0 := by
        intro Z0
        by_cases hH : pathVN (S N) f W .mixture t Z0 ≤ γ * Real.log (N : ℝ)
        · simp only [Ffrozen, if_pos hH]
          exact Finset.sum_nonneg fun b _ => abs_nonneg _
        · simp only [Ffrozen, if_neg hH]
          exact le_rfl
      have hreal := m3p_integral_le_of_lintegral hFnn (add_nonneg hRHSg_nn hTbad_nn) hlin
      -- bound the two real terms
      have hM4eq : (M : ℝ) ^ 4 = (K : ℝ) ^ 4 * ((m N : ℕ) : ℝ) ^ 4 := by
        have hMcast : (M : ℝ) = (K : ℝ) * ((m N : ℕ) : ℝ) := by simp [M]
        rw [hMcast, mul_pow]
      have hlM : (l : ℝ) * (M : ℝ) ^ 4 ≤ max C6 0 * (K : ℝ) ^ 4 * ((m N : ℕ) : ℝ) ^ 10 := by
        have hmN6_nn : 0 ≤ ((m N : ℕ) : ℝ) ^ 6 := pow_nonneg (Nat.cast_nonneg _) 6
        have hmN4_nn : 0 ≤ ((m N : ℕ) : ℝ) ^ 4 := pow_nonneg (Nat.cast_nonneg _) 4
        have hl' : (l : ℝ) ≤ max C6 0 * ((m N : ℕ) : ℝ) ^ 6 := by
          refine le_trans hl ?_
          exact mul_le_mul_of_nonneg_right (le_max_left C6 0) hmN6_nn
        have hstep := mul_le_mul hl' (le_refl ((M : ℝ) ^ 4)) (pow_nonneg (Nat.cast_nonneg _) 4)
          (mul_nonneg (le_max_right C6 0) hmN6_nn)
        rw [hM4eq] at hstep ⊢
        calc (l : ℝ) * ((K : ℝ) ^ 4 * ((m N : ℕ) : ℝ) ^ 4)
            ≤ (max C6 0 * ((m N : ℕ) : ℝ) ^ 6) * ((K : ℝ) ^ 4 * ((m N : ℕ) : ℝ) ^ 4) := hstep
          _ = max C6 0 * (K : ℝ) ^ 4 * ((m N : ℕ) : ℝ) ^ 10 := by ring
      have hgood_le : RHSg ≤ Cg * Wt := by
        have hbase_le : Cf * (l : ℝ) * (M : ℝ) ^ 4 ≤ Cg * ((m N : ℕ) : ℝ) ^ 10 := by
          dsimp [Cg]
          calc Cf * (l : ℝ) * (M : ℝ) ^ 4
              = Cf * ((l : ℝ) * (M : ℝ) ^ 4) := by ring
            _ ≤ Cf * (max C6 0 * (K : ℝ) ^ 4 * ((m N : ℕ) : ℝ) ^ 10) :=
                mul_le_mul_of_nonneg_left hlM hCf0
            _ = Cf * (K : ℝ) ^ 4 * max C6 0 * ((m N : ℕ) : ℝ) ^ 10 := by ring
        have hweights_nn : 0 ≤ t * (N : ℝ) ^ (-(1 / 6 : ℝ) + 2 * γ / 3) *
            (Real.log (N : ℝ)) ^ (2 / 3 : ℝ) := by
          have h1 : 0 ≤ (N : ℝ) ^ (-(1 / 6 : ℝ) + 2 * γ / 3) :=
            Real.rpow_nonneg hNpos.le _
          have h2 : 0 ≤ (Real.log (N : ℝ)) ^ (2 / 3 : ℝ) :=
            Real.rpow_nonneg hlogN_nn _
          positivity
        dsimp [RHSg, Wt]
        calc Cf * (l : ℝ) * (M : ℝ) ^ 4 * t *
              (N : ℝ) ^ (-(1 / 6 : ℝ) + 2 * γ / 3) *
              (Real.log (N : ℝ)) ^ (2 / 3 : ℝ)
            = (Cf * (l : ℝ) * (M : ℝ) ^ 4) *
                (t * (N : ℝ) ^ (-(1 / 6 : ℝ) + 2 * γ / 3) *
                  (Real.log (N : ℝ)) ^ (2 / 3 : ℝ)) := by ring
          _ ≤ (Cg * ((m N : ℕ) : ℝ) ^ 10) *
                (t * (N : ℝ) ^ (-(1 / 6 : ℝ) + 2 * γ / 3) *
                  (Real.log (N : ℝ)) ^ (2 / 3 : ℝ)) :=
                mul_le_mul_of_nonneg_right hbase_le hweights_nn
          _ = Cg * (t * ((m N : ℕ) : ℝ) ^ 10 *
                (N : ℝ) ^ (-(1 / 6 : ℝ) + 2 * γ / 3) *
                (Real.log (N : ℝ)) ^ (2 / 3 : ℝ)) := by ring
      have hbad_le : Tbad ≤ Cbad0 * ((m N : ℕ) : ℝ) ^ 12 * (N : ℝ) ^ (-(1 / 2 : ℝ)) := by
        dsimp [Tbad, Cbad0]
        exact m3p_Bcrude_le (N := N) hN m (C3 := C3) (Cb := Cb) (C6 := C6) hCsep0 hl
      have hbad_target : Cbad0 * ((m N : ℕ) : ℝ) ^ 12 * (N : ℝ) ^ (-(1 / 2 : ℝ))
          ≤ Cbad0 * Wt := by
        have hmN10_nn : 0 ≤ ((m N : ℕ) : ℝ) ^ 10 :=
          pow_nonneg (Nat.cast_nonneg _) 10
        have hsmallN := hsmall N t hN ht0 htT
        have hmul := mul_le_mul_of_nonneg_left hsmallN
          (mul_nonneg hCbad00 hmN10_nn)
        have hleft : (Cbad0 * ((m N : ℕ) : ℝ) ^ 10) *
              (((m N : ℕ) : ℝ) ^ 2 * (N : ℝ) ^ (-(1 / 2 : ℝ)))
            = Cbad0 * ((m N : ℕ) : ℝ) ^ 12 * (N : ℝ) ^ (-(1 / 2 : ℝ)) := by ring
        have hright : (Cbad0 * ((m N : ℕ) : ℝ) ^ 10) *
              (t * (N : ℝ) ^ (-(1 / 6 : ℝ) + 2 * γ / 3) *
                (Real.log (N : ℝ)) ^ (2 / 3 : ℝ))
            = Cbad0 * Wt := by
          dsimp [Wt]
          ring
        rw [hleft, hright] at hmul
        exact hmul
      have hsum_le : RHSg + Tbad ≤ Cconst * Wt := by
        calc RHSg + Tbad ≤ Cg * Wt + Cbad0 * Wt :=
              add_le_add hgood_le (le_trans hbad_le hbad_target)
          _ = Cconst * Wt := by dsimp [Cconst]; ring
      have hsum_le' : RHSg + Tbad ≤ Cconst * t * ((m N : ℕ) : ℝ) ^ 10 *
          (N : ℝ) ^ (-(1 / 6 : ℝ) + 2 * γ / 3) *
          (Real.log (N : ℝ)) ^ (2 / 3 : ℝ) := by
        simpa only [Wt, mul_assoc] using hsum_le
      -- convert `Ffrozen` to the predicate's integrand (definitional)
      have hres := le_trans hreal hsum_le'
      simpa [Ffrozen, AbsSum, μ0] using hres
    · by_cases hCb0 : Cb = 0
      · -- zero test family
        have hzero_test : ∀ b : Fin l, ∀ t' ∈ profileTimeInterval T,
            ∀ z : Phase, atest b t' z = 0 := by
          intro b t' ht' z
          have hb := (hback b).2.2 t' ht'
          have hb0 : IsCbOneBound (atest b t') 0 := by
            have hzero : Cb * ((m N : ℕ) : ℝ) ^ 4 = 0 := by simp [hCb0]
            rwa [hzero] at hb
          exact m3p_isCbOneBound_eq_zero hb0 z
        have hτprof : τ ∈ profileTimeInterval T :=
          ⟨hτ0, by linarith [hτT, hbase.hT]⟩
        have hzero : ∀ Z0 : Config N,
            (if pathVN (S N) f W .mixture t Z0 ≤ γ * Real.log (N : ℝ)
              then
                ∑ b : Fin l,
                  |gaussPLVectorX Φ τ (F.φ) (S N τ Z0) b -
                    empiricalField (fun z : Phase => atest b 0 z) Z0|
              else 0) = 0 := by
          intro Z0
          have hsum0 : (∑ b : Fin l,
              |gaussPLVectorX Φ τ (F.φ) (S N τ Z0) b -
                empiricalField (fun z : Phase => atest b 0 z) Z0|) = 0 := by
            refine Finset.sum_eq_zero fun b _ => ?_
            have hX0 : gaussPLVectorX Φ τ (F.φ) (S N τ Z0) b = 0 := by
              have hX := m3_gaussPLVectorX_eq_pathLossFieldObservable (Φ := Φ)
                (l := l) (τ := τ) (φ := F.φ) (a := atest b) (Z := S N τ Z0) (b := b)
                (hback b).2.1
              rw [hX]
              exact m3p_pathLossFieldObservable_eq_zero_of_zero_test (hzero_test b)
                hτprof (S N τ Z0)
            have hY0 : empiricalField (fun z : Phase => atest b 0 z) Z0 = 0 := by
              unfold empiricalField
              have hsum : (∑ i : Fin N, atest b 0 (Z0 i)) = 0 := by
                refine Finset.sum_eq_zero fun i _ => ?_
                exact hzero_test b 0 (m3_mem_profile_zero hbase) (Z0 i)
              rw [hsum, mul_zero]
            rw [hX0, hY0, sub_self, abs_zero]
          by_cases hH : pathVN (S N) f W .mixture t Z0 ≤ γ * Real.log (N : ℝ)
          · simp only [if_pos hH, hsum0]
          · simp only [if_neg hH]
        exact m3p_integral_le_of_pointwise_zero hzero hRHS'_nn
      · exfalso
        have hCbneg : Cb < 0 := lt_of_le_of_ne (le_of_not_gt hCbpos) hCb0
        let b0 : Fin l := ⟨0, Nat.pos_of_ne_zero hl0⟩
        have hb0 := (hback b0).2.2 (0 : ℝ) (m3_mem_profile_zero hbase)
        have hle : 0 ≤ Cb * ((m N : ℕ) : ℝ) ^ 4 := hb0.1
        have hmNposR : (0 : ℝ) < ((m N : ℕ) : ℝ) := by
          exact_mod_cast (Nat.pos_of_ne_zero hmN0)
        have hpow : 0 < ((m N : ℕ) : ℝ) ^ 4 := pow_pos hmNposR 4
        have hneg : Cb * ((m N : ℕ) : ℝ) ^ 4 < 0 := mul_neg_of_neg_of_pos hCbneg hpow
        linarith

/-- Uniform-in-`W`, pointwise-in-`(N,t)` form of the mixture pathwise
comparison bound: the constant is chosen before `W`, and the small-time
arithmetic only has to hold at the actual `(N,t)`. -/
theorem m2mix_pathwiseComparison_uniform_pointwise
    [IsFiniteMeasure (vlasovMeasure f 0)]
    (hbase : PathLossProfile T f) {Φ : ℝ → ℝ → Phase → Phase}
    (hframe : IsVlasovFrame 2 T f Φ)
    (Mbound : ℝ) (hMbound : 0 < Mbound)
    (m : ℕ → ℕ) (C3 γ Cb C6 : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (W : Phase → ℝ), IsReferenceMixtureDensity W Mbound →
      ∀ (S : (N : ℕ) → ℝ → Config N → Config N),
        (∀ N : ℕ, IsRieszParticleFlow 2 (S N)) →
      ∀ (N : ℕ), 2 ≤ N → ∀ (t : ℝ), 0 < t → t ≤ T →
      ∀ (τ : ℝ), t / 2 ≤ τ → τ ≤ t →
      ∀ (l : ℕ) (F : GaussPLTestFamily (vlasovMeasure f 0) m C3 N l),
      ∀ (atest : Fin l → ℝ → Phase → ℝ),
        (∀ b : Fin l, IsBackwardTest 2 T f Φ (atest b) ∧
          atest b τ = F.φ b ∧
          ∀ s ∈ profileTimeInterval T,
            IsCbOneBound (atest b s) (Cb * (m N : ℝ) ^ 4)) →
        (l : ℝ) ≤ C6 * (m N : ℝ) ^ 6 →
        ((m N : ℕ) : ℝ) ^ 2 * (N : ℝ) ^ (-(1 / 2 : ℝ)) ≤
          t * (N : ℝ) ^ (-(1 / 6 : ℝ) + 2 * γ / 3) *
            (Real.log (N : ℝ)) ^ (2 / 3 : ℝ) →
        (∫ Z0 : Config N,
            (if pathVN (S N) f W .mixture t Z0 ≤ γ * Real.log (N : ℝ)
              then ∑ b : Fin l,
                |gaussPLVectorX Φ τ (F.φ) (S N τ Z0) b -
                  empiricalField (fun z : Phase => atest b 0 z) Z0|
              else 0) ∂(initialProductLaw (f 0) N)) ≤
          C * t * ((m N : ℕ) : ℝ) ^ 10 *
            (N : ℝ) ^ (-(1 / 6 : ℝ) + 2 * γ / 3) *
            (Real.log (N : ℝ)) ^ (2 / 3 : ℝ) := by
  classical
  obtain ⟨Cf, hCf0, hCf⟩ := pathLoss_eq_field_truncated_p32_closed hbase hframe Mbound hMbound
  obtain ⟨Csep, hCsep0, hCsep⟩ :=
    gaussianSeparationEvent_of_profile (T := T) hbase T
  let K : ℕ := Nat.ceil (max Cb 0 + 1)
  have hK1 : 0 < K := by
    have hle : max Cb 0 + 1 ≤ (K : ℝ) := Nat.le_ceil _
    have hpos : (0 : ℝ) < max Cb 0 + 1 := by positivity
    have hKR : (0 : ℝ) < (K : ℝ) := lt_of_lt_of_le hpos hle
    exact_mod_cast hKR
  have hK1le : 1 ≤ K := hK1
  have hCbK4 : Cb ≤ (K : ℝ) ^ 4 := by
    have hle : max Cb 0 + 1 ≤ (K : ℝ) := Nat.le_ceil _
    have hCb_le : Cb ≤ (K : ℝ) := by
      have h1 : Cb ≤ max Cb 0 := le_max_left _ _
      linarith
    have hKge1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK1le
    have hKle : (K : ℝ) ≤ (K : ℝ) ^ 4 := by
      have hpow : (K : ℝ) ^ 1 ≤ (K : ℝ) ^ 4 :=
        pow_le_pow_right₀ hKge1 (by norm_num)
      simpa using hpow
    exact le_trans hCb_le hKle
  let Cg : ℝ := Cf * (K : ℝ) ^ 4 * max C6 0
  let Cbad0 : ℝ := max C6 0 * (max C3 0 + max Cb 0) * Csep
  let Cconst : ℝ := Cg + Cbad0
  have hCg0 : 0 ≤ Cg := by
    dsimp [Cg]
    have h1 : 0 ≤ (K : ℝ) ^ 4 := pow_nonneg (Nat.cast_nonneg K) 4
    have h2 : 0 ≤ max C6 0 := le_max_right _ _
    positivity
  have hCbad00 : 0 ≤ Cbad0 := by
    dsimp [Cbad0]
    have h1 : 0 ≤ max C6 0 := le_max_right _ _
    have h2 : 0 ≤ max C3 0 + max Cb 0 := by
      have := le_max_right C3 0
      have := le_max_right Cb 0
      positivity
    positivity
  have hCconst0 : 0 ≤ Cconst := add_nonneg hCg0 hCbad00
  refine ⟨Cconst, hCconst0, ?_⟩
  intro W hW S hS N hN t ht0 htT τ hτhalf hτt l F atest hback hl hsmallN
  have hτ0 : 0 ≤ τ := le_trans (by linarith : 0 ≤ t / 2) hτhalf
  have hτT : τ ≤ T := le_trans hτt htT
  let μ0 := initialProductLaw (f 0) N
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hlogN_nn : 0 ≤ Real.log (N : ℝ) := by
    refine Real.log_nonneg ?_
    exact_mod_cast (show 1 ≤ N by omega)
  let Wt : ℝ := t * ((m N : ℕ) : ℝ) ^ 10 *
    (N : ℝ) ^ (-(1 / 6 : ℝ) + 2 * γ / 3) *
    (Real.log (N : ℝ)) ^ (2 / 3 : ℝ)
  have hW_nn : 0 ≤ Wt := by
    dsimp [Wt]
    have h1 : 0 ≤ (N : ℝ) ^ (-(1 / 6 : ℝ) + 2 * γ / 3) :=
      Real.rpow_nonneg hNpos.le _
    have h2 : 0 ≤ (Real.log (N : ℝ)) ^ (2 / 3 : ℝ) :=
      Real.rpow_nonneg hlogN_nn _
    have h3 : 0 ≤ ((m N : ℕ) : ℝ) ^ 10 := pow_nonneg (Nat.cast_nonneg _) 10
    positivity
  have hRHS_nn : 0 ≤ Cconst * Wt := mul_nonneg hCconst0 hW_nn
  have hRHS'_nn : 0 ≤ Cconst * t * ((m N : ℕ) : ℝ) ^ 10 *
      (N : ℝ) ^ (-(1 / 6 : ℝ) + 2 * γ / 3) *
      (Real.log (N : ℝ)) ^ (2 / 3 : ℝ) := by
    simpa only [Wt, mul_assoc] using hRHS_nn
  by_cases hl0 : l = 0
  · subst hl0
    have hzero : ∀ Z0 : Config N,
        (if pathVN (S N) f W .mixture t Z0 ≤ γ * Real.log (N : ℝ)
          then
            ∑ b : Fin 0,
              |gaussPLVectorX Φ τ (F.φ) (S N τ Z0) b -
                empiricalField (fun z : Phase => atest b 0 z) Z0|
          else 0) = 0 := by
      intro Z0
      by_cases hH : pathVN (S N) f W .mixture t Z0 ≤ γ * Real.log (N : ℝ)
      · simp [hH]
      · simp [hH]
    have hres := m3p_integral_le_of_pointwise_zero (μ := μ0) hzero hRHS'_nn
    simpa [μ0] using hres
  · have hlpos : 0 < (l : ℝ) := by
      have : 1 ≤ l := Nat.one_le_iff_ne_zero.mpr hl0
      exact_mod_cast this
    have hmN0 : m N ≠ 0 := by
      intro h0
      have hle : (l : ℝ) ≤ C6 * ((0 : ℕ) : ℝ) ^ 6 := by
        simpa [h0] using hl
      have : (l : ℝ) ≤ 0 := by simpa using hle
      linarith
    have hmN1 : 1 ≤ m N := Nat.one_le_iff_ne_zero.mpr hmN0
    have hC6pos : 0 < C6 := by
      have hmNposR : (0 : ℝ) < ((m N : ℕ) : ℝ) := by
        exact_mod_cast (Nat.pos_of_ne_zero hmN0)
      have hpow : 0 < ((m N : ℕ) : ℝ) ^ 6 := pow_pos hmNposR 6
      by_contra hnot
      have hC6le : C6 ≤ 0 := le_of_not_gt hnot
      have hmul : C6 * ((m N : ℕ) : ℝ) ^ 6 ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hC6le (pow_nonneg hmNposR.le 6)
      linarith
    by_cases hCbpos : 0 < Cb
    · -- main case
      let M : ℕ := K * m N
      have hM1 : 1 ≤ M := by
        have : 0 < M := Nat.mul_pos hK1 (Nat.pos_of_ne_zero hmN0)
        omega
      have hA_M : ∀ b : Fin l, ∀ s ∈ Set.Icc (0 : ℝ) T,
          IsCbOneBound (atest b s) ((M : ℝ) ^ 4) := by
        intro b s hs
        have hsprof : s ∈ profileTimeInterval T :=
          ⟨hs.1, by linarith [hs.2, hbase.hT]⟩
        have hb := (hback b).2.2 s hsprof
        refine m3p_isCbOneBound_mono hb ?_
        have hMcast : (M : ℝ) = (K : ℝ) * ((m N : ℕ) : ℝ) := by simp [M]
        rw [hMcast, mul_pow]
        refine mul_le_mul_of_nonneg_right hCbK4 ?_
        exact pow_nonneg (Nat.cast_nonneg _) 4
      have hfield : ∀ b : Fin l, ∀ s ∈ Set.Icc (0 : ℝ) T,
          let Q := referenceLaw f W N .mixture s
          let g : Config N → ℝ := fun z =>
            pathLossTruncatedTransportField T (S N) Φ (atest b) M s z
          Integrable (fun z => |g z| ^ (3 / 2 : ℝ)) Q ∧
          configLpNorm Q (3 / 2 : ℝ) g ≤ Cf * (M : ℝ) ^ 4 * (N : ℝ) ^ (-(1 / 6 : ℝ)) *
            (Real.log (N : ℝ)) ^ (2 / 3 : ℝ) := by
        intro b s hs
        obtain ⟨hint, hnorm⟩ := hCf .mixture W (fun _ => hW) N hN (S N) (hS N) s hs
          (atest b) (hback b).1 M hM1 (hA_M b s hs)
        exact ⟨hint, hnorm⟩
      -- frozen lintegral bound
      have hfrozen := m2mix_frozen_lintegral_bound (γ := γ) hbase hframe hW hN (hS N) m
        (C3 := C3) (Cb := Cb) ht0 htT hτ0 hτt F hback hM1 hA_M hCf0 hfield
        hCsep0 (fun t' ht' ht'T => hCsep S hS N hN t' ht' ht'T)
      let AbsSum : Config N → ℝ := fun Z0 =>
        ∑ b : Fin l,
          |gaussPLVectorX Φ τ (F.φ) (S N τ Z0) b -
            empiricalField (fun z : Phase => atest b 0 z) Z0|
      let Ffrozen : Config N → ℝ := fun Z0 =>
        if pathVN (S N) f W .mixture t Z0 ≤ γ * Real.log (N : ℝ)
        then AbsSum Z0 else 0
      let RHSg : ℝ := Cf * (l : ℝ) * (M : ℝ) ^ 4 * t *
        (N : ℝ) ^ (-(1 / 6 : ℝ) + 2 * γ / 3) *
        (Real.log (N : ℝ)) ^ (2 / 3 : ℝ)
      let Tbad : ℝ := (l : ℝ) * Real.sqrt (N : ℝ) *
        (max C3 0 * ((m N : ℕ) : ℝ) ^ 6 + max Cb 0 * ((m N : ℕ) : ℝ) ^ 4) *
        (Csep / (N : ℝ))
      have hRHSg_nn : 0 ≤ RHSg := by
        dsimp [RHSg]
        have h1 : 0 ≤ (N : ℝ) ^ (-(1 / 6 : ℝ) + 2 * γ / 3) :=
          Real.rpow_nonneg hNpos.le _
        have h2 : 0 ≤ (Real.log (N : ℝ)) ^ (2 / 3 : ℝ) :=
          Real.rpow_nonneg hlogN_nn _
        positivity
      have hTbad_nn : 0 ≤ Tbad := by
        dsimp [Tbad]
        have h1 : 0 ≤ (l : ℝ) := Nat.cast_nonneg l
        have h2 : 0 ≤ Real.sqrt (N : ℝ) := Real.sqrt_nonneg _
        have h3 : 0 ≤ max C3 0 * ((m N : ℕ) : ℝ) ^ 6 :=
          mul_nonneg (le_max_right _ _) (pow_nonneg (Nat.cast_nonneg _) 6)
        have h4 : 0 ≤ max Cb 0 * ((m N : ℕ) : ℝ) ^ 4 :=
          mul_nonneg (le_max_right _ _) (pow_nonneg (Nat.cast_nonneg _) 4)
        have h5 : 0 ≤ Csep / (N : ℝ) := by positivity
        positivity
      have hneg_eq : (∫⁻ Z0 : Config N, ENNReal.ofReal (Ffrozen Z0) ∂μ0)
          = ∫⁻ Z0 : Config N,
              Set.indicator {Z0 : Config N |
                pathVN (S N) f W .mixture t Z0 ≤ γ * Real.log (N : ℝ)}
                (fun _ => (1 : ℝ≥0∞)) Z0 *
              ENNReal.ofReal (AbsSum Z0) ∂μ0 := by
        refine lintegral_congr fun Z0 => ?_
        by_cases hH : pathVN (S N) f W .mixture t Z0 ≤ γ * Real.log (N : ℝ)
        · simp only [Ffrozen, if_pos hH, Set.indicator_of_mem (show Z0 ∈
            {Z0 : Config N | pathVN (S N) f W .mixture t Z0 ≤ γ * Real.log (N : ℝ)}
            from hH), one_mul]
        · have hnot : ¬ Z0 ∈ {Z0 : Config N |
              pathVN (S N) f W .mixture t Z0 ≤ γ * Real.log (N : ℝ)} := hH
          simp only [Ffrozen, if_neg hH, Set.indicator_of_notMem hnot, zero_mul,
            ENNReal.ofReal_zero]
      have hlin : (∫⁻ Z0 : Config N, ENNReal.ofReal (Ffrozen Z0) ∂μ0)
          ≤ ENNReal.ofReal (RHSg + Tbad) := by
        rw [hneg_eq]
        refine le_trans hfrozen ?_
        rw [ENNReal.ofReal_add hRHSg_nn hTbad_nn]
      have hFnn : ∀ Z0 : Config N, 0 ≤ Ffrozen Z0 := by
        intro Z0
        by_cases hH : pathVN (S N) f W .mixture t Z0 ≤ γ * Real.log (N : ℝ)
        · simp only [Ffrozen, if_pos hH]
          exact Finset.sum_nonneg fun b _ => abs_nonneg _
        · simp only [Ffrozen, if_neg hH]
          exact le_rfl
      have hreal := m3p_integral_le_of_lintegral hFnn (add_nonneg hRHSg_nn hTbad_nn) hlin
      -- bound the two real terms
      have hM4eq : (M : ℝ) ^ 4 = (K : ℝ) ^ 4 * ((m N : ℕ) : ℝ) ^ 4 := by
        have hMcast : (M : ℝ) = (K : ℝ) * ((m N : ℕ) : ℝ) := by simp [M]
        rw [hMcast, mul_pow]
      have hlM : (l : ℝ) * (M : ℝ) ^ 4 ≤ max C6 0 * (K : ℝ) ^ 4 * ((m N : ℕ) : ℝ) ^ 10 := by
        have hmN6_nn : 0 ≤ ((m N : ℕ) : ℝ) ^ 6 := pow_nonneg (Nat.cast_nonneg _) 6
        have hmN4_nn : 0 ≤ ((m N : ℕ) : ℝ) ^ 4 := pow_nonneg (Nat.cast_nonneg _) 4
        have hl' : (l : ℝ) ≤ max C6 0 * ((m N : ℕ) : ℝ) ^ 6 := by
          refine le_trans hl ?_
          exact mul_le_mul_of_nonneg_right (le_max_left C6 0) hmN6_nn
        have hstep := mul_le_mul hl' (le_refl ((M : ℝ) ^ 4)) (pow_nonneg (Nat.cast_nonneg _) 4)
          (mul_nonneg (le_max_right C6 0) hmN6_nn)
        rw [hM4eq] at hstep ⊢
        calc (l : ℝ) * ((K : ℝ) ^ 4 * ((m N : ℕ) : ℝ) ^ 4)
            ≤ (max C6 0 * ((m N : ℕ) : ℝ) ^ 6) * ((K : ℝ) ^ 4 * ((m N : ℕ) : ℝ) ^ 4) := hstep
          _ = max C6 0 * (K : ℝ) ^ 4 * ((m N : ℕ) : ℝ) ^ 10 := by ring
      have hgood_le : RHSg ≤ Cg * Wt := by
        have hbase_le : Cf * (l : ℝ) * (M : ℝ) ^ 4 ≤ Cg * ((m N : ℕ) : ℝ) ^ 10 := by
          dsimp [Cg]
          calc Cf * (l : ℝ) * (M : ℝ) ^ 4
              = Cf * ((l : ℝ) * (M : ℝ) ^ 4) := by ring
            _ ≤ Cf * (max C6 0 * (K : ℝ) ^ 4 * ((m N : ℕ) : ℝ) ^ 10) :=
                mul_le_mul_of_nonneg_left hlM hCf0
            _ = Cf * (K : ℝ) ^ 4 * max C6 0 * ((m N : ℕ) : ℝ) ^ 10 := by ring
        have hweights_nn : 0 ≤ t * (N : ℝ) ^ (-(1 / 6 : ℝ) + 2 * γ / 3) *
            (Real.log (N : ℝ)) ^ (2 / 3 : ℝ) := by
          have h1 : 0 ≤ (N : ℝ) ^ (-(1 / 6 : ℝ) + 2 * γ / 3) :=
            Real.rpow_nonneg hNpos.le _
          have h2 : 0 ≤ (Real.log (N : ℝ)) ^ (2 / 3 : ℝ) :=
            Real.rpow_nonneg hlogN_nn _
          positivity
        dsimp [RHSg, Wt]
        calc Cf * (l : ℝ) * (M : ℝ) ^ 4 * t *
              (N : ℝ) ^ (-(1 / 6 : ℝ) + 2 * γ / 3) *
              (Real.log (N : ℝ)) ^ (2 / 3 : ℝ)
            = (Cf * (l : ℝ) * (M : ℝ) ^ 4) *
                (t * (N : ℝ) ^ (-(1 / 6 : ℝ) + 2 * γ / 3) *
                  (Real.log (N : ℝ)) ^ (2 / 3 : ℝ)) := by ring
          _ ≤ (Cg * ((m N : ℕ) : ℝ) ^ 10) *
                (t * (N : ℝ) ^ (-(1 / 6 : ℝ) + 2 * γ / 3) *
                  (Real.log (N : ℝ)) ^ (2 / 3 : ℝ)) :=
                mul_le_mul_of_nonneg_right hbase_le hweights_nn
          _ = Cg * (t * ((m N : ℕ) : ℝ) ^ 10 *
                (N : ℝ) ^ (-(1 / 6 : ℝ) + 2 * γ / 3) *
                (Real.log (N : ℝ)) ^ (2 / 3 : ℝ)) := by ring
      have hbad_le : Tbad ≤ Cbad0 * ((m N : ℕ) : ℝ) ^ 12 * (N : ℝ) ^ (-(1 / 2 : ℝ)) := by
        dsimp [Tbad, Cbad0]
        exact m3p_Bcrude_le (N := N) hN m (C3 := C3) (Cb := Cb) (C6 := C6) hCsep0 hl
      have hbad_target : Cbad0 * ((m N : ℕ) : ℝ) ^ 12 * (N : ℝ) ^ (-(1 / 2 : ℝ))
          ≤ Cbad0 * Wt := by
        have hmN10_nn : 0 ≤ ((m N : ℕ) : ℝ) ^ 10 :=
          pow_nonneg (Nat.cast_nonneg _) 10
        have hmul := mul_le_mul_of_nonneg_left hsmallN
          (mul_nonneg hCbad00 hmN10_nn)
        have hleft : (Cbad0 * ((m N : ℕ) : ℝ) ^ 10) *
              (((m N : ℕ) : ℝ) ^ 2 * (N : ℝ) ^ (-(1 / 2 : ℝ)))
            = Cbad0 * ((m N : ℕ) : ℝ) ^ 12 * (N : ℝ) ^ (-(1 / 2 : ℝ)) := by ring
        have hright : (Cbad0 * ((m N : ℕ) : ℝ) ^ 10) *
              (t * (N : ℝ) ^ (-(1 / 6 : ℝ) + 2 * γ / 3) *
                (Real.log (N : ℝ)) ^ (2 / 3 : ℝ))
            = Cbad0 * Wt := by
          dsimp [Wt]
          ring
        rw [hleft, hright] at hmul
        exact hmul
      have hsum_le : RHSg + Tbad ≤ Cconst * Wt := by
        calc RHSg + Tbad ≤ Cg * Wt + Cbad0 * Wt :=
              add_le_add hgood_le (le_trans hbad_le hbad_target)
          _ = Cconst * Wt := by dsimp [Cconst]; ring
      have hsum_le' : RHSg + Tbad ≤ Cconst * t * ((m N : ℕ) : ℝ) ^ 10 *
          (N : ℝ) ^ (-(1 / 6 : ℝ) + 2 * γ / 3) *
          (Real.log (N : ℝ)) ^ (2 / 3 : ℝ) := by
        simpa only [Wt, mul_assoc] using hsum_le
      -- convert `Ffrozen` to the predicate's integrand (definitional)
      have hres := le_trans hreal hsum_le'
      simpa [Ffrozen, AbsSum, μ0] using hres
    · by_cases hCb0 : Cb = 0
      · -- zero test family
        have hzero_test : ∀ b : Fin l, ∀ t' ∈ profileTimeInterval T,
            ∀ z : Phase, atest b t' z = 0 := by
          intro b t' ht' z
          have hb := (hback b).2.2 t' ht'
          have hb0 : IsCbOneBound (atest b t') 0 := by
            have hzero : Cb * ((m N : ℕ) : ℝ) ^ 4 = 0 := by simp [hCb0]
            rwa [hzero] at hb
          exact m3p_isCbOneBound_eq_zero hb0 z
        have hτprof : τ ∈ profileTimeInterval T :=
          ⟨hτ0, by linarith [hτT, hbase.hT]⟩
        have hzero : ∀ Z0 : Config N,
            (if pathVN (S N) f W .mixture t Z0 ≤ γ * Real.log (N : ℝ)
              then
                ∑ b : Fin l,
                  |gaussPLVectorX Φ τ (F.φ) (S N τ Z0) b -
                    empiricalField (fun z : Phase => atest b 0 z) Z0|
              else 0) = 0 := by
          intro Z0
          have hsum0 : (∑ b : Fin l,
              |gaussPLVectorX Φ τ (F.φ) (S N τ Z0) b -
                empiricalField (fun z : Phase => atest b 0 z) Z0|) = 0 := by
            refine Finset.sum_eq_zero fun b _ => ?_
            have hX0 : gaussPLVectorX Φ τ (F.φ) (S N τ Z0) b = 0 := by
              have hX := m3_gaussPLVectorX_eq_pathLossFieldObservable (Φ := Φ)
                (l := l) (τ := τ) (φ := F.φ) (a := atest b) (Z := S N τ Z0) (b := b)
                (hback b).2.1
              rw [hX]
              exact m3p_pathLossFieldObservable_eq_zero_of_zero_test (hzero_test b)
                hτprof (S N τ Z0)
            have hY0 : empiricalField (fun z : Phase => atest b 0 z) Z0 = 0 := by
              unfold empiricalField
              have hsum : (∑ i : Fin N, atest b 0 (Z0 i)) = 0 := by
                refine Finset.sum_eq_zero fun i _ => ?_
                exact hzero_test b 0 (m3_mem_profile_zero hbase) (Z0 i)
              rw [hsum, mul_zero]
            rw [hX0, hY0, sub_self, abs_zero]
          by_cases hH : pathVN (S N) f W .mixture t Z0 ≤ γ * Real.log (N : ℝ)
          · simp only [if_pos hH, hsum0]
          · simp only [if_neg hH]
        exact m3p_integral_le_of_pointwise_zero hzero hRHS'_nn
      · exfalso
        have hCbneg : Cb < 0 := lt_of_le_of_ne (le_of_not_gt hCbpos) hCb0
        let b0 : Fin l := ⟨0, Nat.pos_of_ne_zero hl0⟩
        have hb0 := (hback b0).2.2 (0 : ℝ) (m3_mem_profile_zero hbase)
        have hle : 0 ≤ Cb * ((m N : ℕ) : ℝ) ^ 4 := hb0.1
        have hmNposR : (0 : ℝ) < ((m N : ℕ) : ℝ) := by
          exact_mod_cast (Nat.pos_of_ne_zero hmN0)
        have hpow : 0 < ((m N : ℕ) : ℝ) ^ 4 := pow_pos hmNposR 4
        have hneg : Cb * ((m N : ℕ) : ℝ) ^ 4 < 0 := mul_neg_of_neg_of_pos hCbneg hpow
        linarith





end RieszChaos.ProofsB.Mixture
