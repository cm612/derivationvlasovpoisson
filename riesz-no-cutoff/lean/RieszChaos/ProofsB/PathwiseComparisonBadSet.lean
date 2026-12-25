module

public import RieszChaos.ProofsB.PathwiseComparisonPredicates

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology InnerProduct InnerProductSpace BigOperators ENNReal

namespace RieszChaos.ProofsB

open RieszChaos RieszChaos.Proofs

variable {T : ℝ} {f : ℝ → Phase → ℝ}

section BadSet

variable {Φ : ℝ → ℝ → Phase → Phase}

lemma m3p_badSetIntegral_le
    [IsFiniteMeasure (vlasovMeasure f 0)]
    (hbase : PathLossProfile T f) (hframe : IsVlasovFrame 2 T f Φ)
    (m : ℕ → ℕ) (C3 γ Cb C6 : ℝ)
    (S : (N : ℕ) → ℝ → Config N → Config N)
    (hS : ∀ N : ℕ, IsRieszParticleFlow 2 (S N))
    {N : ℕ} (hN : 2 ≤ N) {t τ : ℝ} (ht0 : 0 < t) (htT : t ≤ T)
    (hτ0 : 0 ≤ τ) (hτt : τ ≤ t)
    {l : ℕ} (F : GaussPLTestFamily (vlasovMeasure f 0) m C3 N l)
    {atest : Fin l → ℝ → Phase → ℝ}
    (hback : ∀ b : Fin l, IsBackwardTest 2 T f Φ (atest b) ∧
      atest b τ = F.φ b ∧
      ∀ s ∈ profileTimeInterval T,
        IsCbOneBound (atest b s) (Cb * (m N : ℝ) ^ 4))
    {Csep : ℝ} (hCsep0 : 0 ≤ Csep)
    (hsepBound : ∀ t' : ℝ, 0 < t' → t' ≤ T →
      (initialProductLaw (f 0) N).real
        {Z0 : Config N | ∃ s : ℝ, s ∈ Set.Icc 0 t' ∧
          ¬ minSeparationAtLeast ((N : ℝ) ^ (-(3 : ℝ))) (S N s Z0)} ≤
        Csep / (N : ℝ)) :
    (by classical exact
      (∫ Z0, (if pathVN (S N) f (fun _ => 0) .gaussian t Z0 ≤ γ * Real.log (N : ℝ)
          then
            if (∀ s ∈ Set.Icc (0 : ℝ) τ,
                minSeparationAtLeast ((N : ℝ) ^ (-(3 : ℝ))) (S N s Z0)) then 0
            else ∑ b : Fin l,
              |gaussPLVectorX Φ τ (F.φ) (S N τ Z0) b -
                empiricalField (fun z : Phase => atest b 0 z) Z0|
          else 0) ∂(initialProductLaw (f 0) N))
        ≤ (l : ℝ) * Real.sqrt (N : ℝ) *
            (max C3 0 * ((m N : ℕ) : ℝ) ^ 6 + max Cb 0 * ((m N : ℕ) : ℝ) ^ 4) *
            (Csep / (N : ℝ))) := by
  classical
  let μ0 := initialProductLaw (f 0) N
  haveI hμ0prob : IsProbabilityMeasure μ0 :=
    isProbabilityMeasure_initialProductLaw_of_pathLossProfile hbase N
  haveI hμ0fin : IsFiniteMeasure μ0 := ⟨by rw [measure_univ]; exact ENNReal.one_lt_top⟩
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
      ¬ minSeparationAtLeast ((N : ℝ) ^ (-(3 : ℝ))) (S N s Z0)}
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
  have hpt : ∀ Z0 : Config N,
      ENNReal.ofReal
        (if pathVN (S N) f (fun _ => 0) .gaussian t Z0 ≤ γ * Real.log (N : ℝ)
          then
            if (∀ s ∈ Set.Icc (0 : ℝ) τ,
                minSeparationAtLeast ((N : ℝ) ^ (-(3 : ℝ))) (S N s Z0)) then 0
            else ∑ b : Fin l,
              |gaussPLVectorX Φ τ (F.φ) (S N τ Z0) b -
                empiricalField (fun z : Phase => atest b 0 z) Z0|
          else 0)
        ≤ ENNReal.ofReal Bcrude * Set.indicator Tset (fun _ => (1 : ℝ≥0∞)) Z0 := by
    intro Z0
    by_cases hH : pathVN (S N) f (fun _ => 0) .gaussian t Z0 ≤ γ * Real.log (N : ℝ)
    · by_cases hSτ : ∀ s ∈ Set.Icc (0 : ℝ) τ,
          minSeparationAtLeast ((N : ℝ) ^ (-(3 : ℝ))) (S N s Z0)
      · simp only [if_pos hH, if_pos hSτ, ENNReal.ofReal_zero]
        simp
      · have hmemBad : Z0 ∈ BadSet := by
          by_contra hnot
          apply hSτ
          intro s hs
          by_contra hns
          exact hnot ⟨s, ⟨hs.1, le_trans hs.2 hτt⟩, hns⟩
        have hmemT : Z0 ∈ Tset := hsubBad hmemBad
        simp only [if_pos hH, if_neg hSτ, Set.indicator_of_mem hmemT, mul_one]
        refine ENNReal.ofReal_le_ofReal ?_
        simpa only [Bcrude, mul_assoc] using
          (m3_crude_sum_bound hbase hframe hN (S := S) (hS N) (_γ := γ) F hback Z0)
    · simp only [if_neg hH, ENNReal.ofReal_zero]
      simp
  have hlin : (∫⁻ Z0, ENNReal.ofReal
        (if pathVN (S N) f (fun _ => 0) .gaussian t Z0 ≤ γ * Real.log (N : ℝ)
          then
            if (∀ s ∈ Set.Icc (0 : ℝ) τ,
                minSeparationAtLeast ((N : ℝ) ^ (-(3 : ℝ))) (S N s Z0)) then 0
            else ∑ b : Fin l,
              |gaussPLVectorX Φ τ (F.φ) (S N τ Z0) b -
                empiricalField (fun z : Phase => atest b 0 z) Z0|
          else 0) ∂μ0)
      ≤ ENNReal.ofReal (Bcrude * (Csep / (N : ℝ))) := by
    calc (∫⁻ Z0, ENNReal.ofReal
          (if pathVN (S N) f (fun _ => 0) .gaussian t Z0 ≤ γ * Real.log (N : ℝ)
            then
              if (∀ s ∈ Set.Icc (0 : ℝ) τ,
                  minSeparationAtLeast ((N : ℝ) ^ (-(3 : ℝ))) (S N s Z0)) then 0
              else ∑ b : Fin l,
                |gaussPLVectorX Φ τ (F.φ) (S N τ Z0) b -
                  empiricalField (fun z : Phase => atest b 0 z) Z0|
            else 0) ∂μ0)
        ≤ ∫⁻ Z0, ENNReal.ofReal Bcrude *
            Set.indicator Tset (fun _ => (1 : ℝ≥0∞)) Z0 ∂μ0 :=
            lintegral_mono hpt
      _ = ENNReal.ofReal Bcrude *
            ∫⁻ Z0, Set.indicator Tset (fun _ => (1 : ℝ≥0∞)) Z0 ∂μ0 := by
            rw [lintegral_const_mul'' _ (measurable_const.indicator hTmeas).aemeasurable]
      _ = ENNReal.ofReal Bcrude * μ0 Tset := by
            congr 1
            rw [lintegral_indicator hTmeas]
            simp [setLIntegral_one]
      _ ≤ ENNReal.ofReal Bcrude * ENNReal.ofReal (Csep / (N : ℝ)) :=
            mul_le_mul_right hT_le _
      _ = ENNReal.ofReal (Bcrude * (Csep / (N : ℝ))) := by
            rw [← ENNReal.ofReal_mul hBcrude0]
  have hFnn : ∀ Z0 : Config N, 0 ≤
      (if pathVN (S N) f (fun _ => 0) .gaussian t Z0 ≤ γ * Real.log (N : ℝ)
        then
          if (∀ s ∈ Set.Icc (0 : ℝ) τ,
              minSeparationAtLeast ((N : ℝ) ^ (-(3 : ℝ))) (S N s Z0)) then 0
          else ∑ b : Fin l,
            |gaussPLVectorX Φ τ (F.φ) (S N τ Z0) b -
              empiricalField (fun z : Phase => atest b 0 z) Z0|
        else 0) := by
    intro Z0
    by_cases hH : pathVN (S N) f (fun _ => 0) .gaussian t Z0 ≤ γ * Real.log (N : ℝ)
    · by_cases hSτ : ∀ s ∈ Set.Icc (0 : ℝ) τ,
          minSeparationAtLeast ((N : ℝ) ^ (-(3 : ℝ))) (S N s Z0)
      · simp only [if_pos hH, if_pos hSτ]
        simp
      · simp only [if_pos hH, if_neg hSτ]
        exact Finset.sum_nonneg fun b _ => abs_nonneg _
    · simp only [if_neg hH]
      simp
  have hCsepN_nn : 0 ≤ Csep / (N : ℝ) := by
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
    positivity
  have hBfin_nn : 0 ≤ Bcrude * (Csep / (N : ℝ)) := mul_nonneg hBcrude0 hCsepN_nn
  have hres := m3p_integral_le_of_lintegral hFnn hBfin_nn hlin
  simpa [Bcrude, μ0] using hres

end BadSet


section BadSetPredicate

/-- Corrected bad-separation bound: the integral over `H` of the
non-separated comparison error is controlled by `C (m N)^12 N^{-1/2}`
uniformly in `t`, instead of being absorbed into the `t`-proportional
transport target.  This is the exact second term left separate by the
good-set bound. -/
def GaussianPathwiseComparisonBadSetCrudeBound
    [IsFiniteMeasure (vlasovMeasure f 0)]
    (Φ : ℝ → ℝ → Phase → Phase) (m : ℕ → ℕ) (C3 γ Cb C6 : ℝ) : Prop := by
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
          (if pathVN (S N) f (fun _ => 0) .gaussian t Z0 ≤ γ * Real.log (N : ℝ)
            then
              if (∀ s ∈ Set.Icc (0 : ℝ) τ,
                  minSeparationAtLeast ((N : ℝ) ^ (-(3 : ℝ))) (S N s Z0)) then 0
              else ∑ b : Fin l,
                |gaussPLVectorX Φ τ (F.φ) (S N τ Z0) b -
                  empiricalField (fun z : Phase => atest b 0 z) Z0|
            else 0) ∂(initialProductLaw (f 0) N)) ≤
        C * ((m N : ℕ) : ℝ) ^ 12 * (N : ℝ) ^ (-(1 / 2 : ℝ))

lemma m3p_sqrt_div_eq_rpow {N : ℕ} (hN : 2 ≤ N) :
    Real.sqrt (N : ℝ) / (N : ℝ) = (N : ℝ) ^ (-(1 / 2 : ℝ)) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have h1 : Real.sqrt (N : ℝ) = (N : ℝ) ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow _
  have hinv : (N : ℝ)⁻¹ = (N : ℝ) ^ (-1 : ℝ) := by
    have h := Real.rpow_neg hNpos.le (1 : ℝ)
    rw [Real.rpow_one] at h
    exact h.symm
  rw [h1, div_eq_mul_inv, hinv, ← Real.rpow_add hNpos]
  norm_num

theorem gaussianPathwiseComparisonBadSetCrudeBound_of_profile
    [IsFiniteMeasure (vlasovMeasure f 0)]
    (hbase : PathLossProfile T f) {Φ : ℝ → ℝ → Phase → Phase}
    (hframe : IsVlasovFrame 2 T f Φ)
    (m : ℕ → ℕ) (C3 γ Cb C6 : ℝ) :
    GaussianPathwiseComparisonBadSetCrudeBound (T := T) (f := f)
      Φ m C3 γ Cb C6 := by
  classical
  obtain ⟨Csep, hCsep0, hCsep⟩ :=
    gaussianSeparationEvent_of_profile (T := T) hbase T
  let Cbad : ℝ := max C6 0 * (max C3 0 + max Cb 0) * Csep
  have hCbad0 : 0 ≤ Cbad := by
    dsimp [Cbad]
    have h1 : 0 ≤ max C6 0 := le_max_right _ _
    have h2 : 0 ≤ max C3 0 + max Cb 0 := by
      have := le_max_right C3 0
      have := le_max_right Cb 0
      positivity
    positivity
  refine ⟨Cbad, hCbad0, ?_⟩
  intro S hS N hN t ht0 htT τ hτhalf hτt l F atest hback hl
  have hτ0 : 0 ≤ τ := le_trans (by linarith : 0 ≤ t / 2) hτhalf
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  let x : ℝ := ((m N : ℕ) : ℝ)
  have hx_nonneg : 0 ≤ x := Nat.cast_nonneg _
  have hCsepN_nn : 0 ≤ Csep / (N : ℝ) := by positivity
  have hbad := m3p_badSetIntegral_le (Φ := Φ) hbase hframe m C3 γ Cb C6 S hS hN
    ht0 htT hτ0 hτt F hback hCsep0 (fun t' ht' ht'T => hCsep S hS N hN t' ht' ht'T)
  refine le_trans hbad ?_
  have hlmax : (l : ℝ) ≤ max C6 0 * x ^ 6 := by
    by_cases hC6nn : 0 ≤ C6
    · calc (l : ℝ) ≤ C6 * x ^ 6 := hl
        _ ≤ max C6 0 * x ^ 6 :=
            mul_le_mul_of_nonneg_right (le_max_left C6 0) (pow_nonneg hx_nonneg 6)
    · have hC6neg : C6 < 0 := lt_of_not_ge hC6nn
      have hlzero : (l : ℝ) = 0 := by
        have hmul : C6 * x ^ 6 ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg hC6neg.le (pow_nonneg hx_nonneg 6)
        have hle0 : (l : ℝ) ≤ 0 := le_trans hl hmul
        exact le_antisymm hle0 (Nat.cast_nonneg l)
      rw [hlzero]
      exact mul_nonneg (le_max_right _ _) (pow_nonneg hx_nonneg 6)
  have hsqrt_nn : 0 ≤ Real.sqrt (N : ℝ) := Real.sqrt_nonneg _
  have hP_nonneg : 0 ≤ max C3 0 * x ^ 6 + max Cb 0 * x ^ 4 := by
    have h1 : 0 ≤ max C3 0 * x ^ 6 :=
      mul_nonneg (le_max_right _ _) (pow_nonneg hx_nonneg 6)
    have h2 : 0 ≤ max Cb 0 * x ^ 4 :=
      mul_nonneg (le_max_right _ _) (pow_nonneg hx_nonneg 4)
    linarith
  rcases Nat.eq_zero_or_pos (m N) with hm0nat | hmpos
  · have hx0 : x = 0 := by dsimp [x]; simp [hm0nat]
    have hx4 : x ^ 4 = 0 := by rw [hx0]; norm_num
    have hx6 : x ^ 6 = 0 := by rw [hx0]; norm_num
    have hlhs : (l : ℝ) * Real.sqrt (N : ℝ) *
        (max C3 0 * x ^ 6 + max Cb 0 * x ^ 4) * (Csep / (N : ℝ)) = 0 := by
      rw [hx4, hx6]
      ring
    rw [hlhs]
    have hrhs : Cbad * x ^ 12 * (N : ℝ) ^ (-(1 / 2 : ℝ)) = 0 := by
      have hx12 : x ^ 12 = 0 := by rw [hx0]; norm_num
      rw [hx12]
      ring
    rw [hrhs]
  · have hx1 : 1 ≤ x := by
      dsimp [x]
      exact_mod_cast hmpos
    have h4le6 : x ^ 4 ≤ x ^ 6 := pow_le_pow_right₀ hx1 (by norm_num)
    have hPle : max C3 0 * x ^ 6 + max Cb 0 * x ^ 4
        ≤ (max C3 0 + max Cb 0) * x ^ 6 := by
      have h1 : max C3 0 * x ^ 6 ≤ max C3 0 * x ^ 6 := le_rfl
      have h2 : max Cb 0 * x ^ 4 ≤ max Cb 0 * x ^ 6 :=
        mul_le_mul_of_nonneg_left h4le6 (le_max_right _ _)
      calc max C3 0 * x ^ 6 + max Cb 0 * x ^ 4
          ≤ max C3 0 * x ^ 6 + max Cb 0 * x ^ 6 := by linarith
        _ = (max C3 0 + max Cb 0) * x ^ 6 := by ring
    have hprod_le : (l : ℝ) * (max C3 0 * x ^ 6 + max Cb 0 * x ^ 4)
        ≤ max C6 0 * (max C3 0 + max Cb 0) * x ^ 12 := by
      calc (l : ℝ) * (max C3 0 * x ^ 6 + max Cb 0 * x ^ 4)
          ≤ (max C6 0 * x ^ 6) * ((max C3 0 + max Cb 0) * x ^ 6) := by
            have h1 := mul_le_mul hlmax hPle hP_nonneg
              (mul_nonneg (le_max_right _ _) (pow_nonneg hx_nonneg 6))
            -- h1 has types? hlmax : l ≤ maxC6*x^6; hPle : P ≤ (...)*x^6
            -- mul_le_mul gives l*P ≤ (maxC6*x^6)*((...)*x^6)
            have hPnn : 0 ≤ max C3 0 * x ^ 6 + max Cb 0 * x ^ 4 := hP_nonneg
            have hleft_nn : 0 ≤ (max C6 0 * x ^ 6) :=
              mul_nonneg (le_max_right _ _) (pow_nonneg hx_nonneg 6)
            have h2 := mul_le_mul hlmax hPle hPnn hleft_nn
            exact h2
          _ = max C6 0 * (max C3 0 + max Cb 0) * x ^ 12 := by ring
    have hfinal : (l : ℝ) * Real.sqrt (N : ℝ) *
          (max C3 0 * x ^ 6 + max Cb 0 * x ^ 4) * (Csep / (N : ℝ))
        ≤ Cbad * x ^ 12 * (N : ℝ) ^ (-(1 / 2 : ℝ)) := by
      have hlnn : 0 ≤ (l : ℝ) := Nat.cast_nonneg l
      have hstep1 : (l : ℝ) * Real.sqrt (N : ℝ) *
            (max C3 0 * x ^ 6 + max Cb 0 * x ^ 4) * (Csep / (N : ℝ))
          = ((l : ℝ) * (max C3 0 * x ^ 6 + max Cb 0 * x ^ 4)) *
              (Real.sqrt (N : ℝ) * (Csep / (N : ℝ))) := by ring
      rw [hstep1]
      have hw_nn : 0 ≤ Real.sqrt (N : ℝ) * (Csep / (N : ℝ)) :=
        mul_nonneg hsqrt_nn hCsepN_nn
      have hright : 0 ≤ max C6 0 * (max C3 0 + max Cb 0) * x ^ 12 := by
        have h1 : 0 ≤ max C6 0 := le_max_right _ _
        have h2 : 0 ≤ max C3 0 + max Cb 0 := by
          have := le_max_right C3 0
          have := le_max_right Cb 0
          positivity
        positivity
      calc ((l : ℝ) * (max C3 0 * x ^ 6 + max Cb 0 * x ^ 4)) *
              (Real.sqrt (N : ℝ) * (Csep / (N : ℝ)))
          ≤ (max C6 0 * (max C3 0 + max Cb 0) * x ^ 12) *
              (Real.sqrt (N : ℝ) * (Csep / (N : ℝ))) :=
            mul_le_mul_of_nonneg_right hprod_le hw_nn
        _ = Cbad * x ^ 12 * (Real.sqrt (N : ℝ) / (N : ℝ)) := by
            dsimp [Cbad]
            ring
        _ = Cbad * x ^ 12 * (N : ℝ) ^ (-(1 / 2 : ℝ)) := by
            rw [m3p_sqrt_div_eq_rpow hN]
    exact hfinal

end BadSetPredicate


section GoodSetLintegral

variable {Φ : ℝ → ℝ → Phase → Phase}

lemma m3p_goodSet_lintegral_bound
    [IsFiniteMeasure (vlasovMeasure f 0)]
    (hbase : PathLossProfile T f) (hframe : IsVlasovFrame 2 T f Φ)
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
      let Q := referenceLaw f (fun _ => 0) N .gaussian s
      let g : Config N → ℝ := fun z =>
        pathLossTruncatedTransportField T S Φ (atest b) M s z
      Integrable (fun z => |g z| ^ (3 / 2 : ℝ)) Q ∧
      configLpNorm Q (3 / 2 : ℝ) g ≤ Cf * (M : ℝ) ^ 4 * (N : ℝ) ^ (-(1 / 6 : ℝ)) *
        (Real.log (N : ℝ)) ^ (2 / 3 : ℝ)) :
    (by classical exact
      ((∫⁻ Z0 : Config N, ENNReal.ofReal
        (if pathVN S f (fun _ => 0) .gaussian t Z0 ≤ γ * Real.log (N : ℝ)
          then
            if (∀ s ∈ Set.Icc (0 : ℝ) τ,
                minSeparationAtLeast ((N : ℝ) ^ (-(3 : ℝ))) (S s Z0)) then
              ∑ b : Fin l,
                |gaussPLVectorX Φ τ (F.φ) (S τ Z0) b -
                  empiricalField (fun z : Phase => atest b 0 z) Z0|
            else 0
          else 0) ∂(initialProductLaw (f 0) N))
      ≤ ENNReal.ofReal
          (Cf * (l : ℝ) * (M : ℝ) ^ 4 * t *
            (N : ℝ) ^ (-(1 / 6 : ℝ) + 2 * γ / 3) *
            (Real.log (N : ℝ)) ^ (2 / 3 : ℝ)))) := by
  classical
  let μ0 := initialProductLaw (f 0) N
  haveI hμ0prob : IsProbabilityMeasure μ0 :=
    isProbabilityMeasure_initialProductLaw_of_pathLossProfile hbase N
  haveI hμ0fin : IsFiniteMeasure μ0 := ⟨by rw [measure_univ]; exact ENNReal.one_lt_top⟩
  let H : Set (Config N) := {Z0 : Config N |
    pathVN S f (fun _ => 0) .gaussian t Z0 ≤ γ * Real.log (N : ℝ)}
  have hHmeas : MeasurableSet H :=
    measurableSet_le (measurable_pathVN_of_profile hbase continuous_const
      (fun _ => le_rfl) hN hS htT) measurable_const
  let SumInt : Config N → ℝ := fun Z0 =>
    ∑ b : Fin l, ∫ s in (0 : ℝ)..τ,
      |pathLossTruncatedTransportField T S Φ (atest b) M s (S s Z0)|
  let Fgood : Config N → ℝ := fun Z0 =>
    if Z0 ∈ H then
      if (∀ s ∈ Set.Icc (0 : ℝ) τ,
          minSeparationAtLeast ((N : ℝ) ^ (-(3 : ℝ))) (S s Z0)) then
        ∑ b : Fin l,
          |gaussPLVectorX Φ τ (F.φ) (S τ Z0) b -
            empiricalField (fun z : Phase => atest b 0 z) Z0|
      else 0
    else 0
  have hFG : ∀ Z0 : Config N, Fgood Z0 ≤ if Z0 ∈ H then SumInt Z0 else 0 := by
    intro Z0
    by_cases hZH : Z0 ∈ H
    · by_cases hsep : ∀ s ∈ Set.Icc (0 : ℝ) τ,
          minSeparationAtLeast ((N : ℝ) ^ (-(3 : ℝ))) (S s Z0)
      · dsimp [Fgood]
        simp only [if_pos hZH, if_pos hsep]
        refine Finset.sum_le_sum fun b _ => ?_
        have hfree := m3p_isCollisionFree_of_sep hS hτ0 hsep
        have hpt := m3_pathwise_pointwise_good (hbase := hbase) (hframe := hframe)
          hN hS hτ0 (le_trans hτt htT) hfree (hback b).1
          (fun s hs => (hback b).2.2 s
            ⟨hs.1, by linarith [hs.2, le_trans hτt htT, hbase.hT]⟩) hsep (m := m N)
        have hX := m3_gaussPLVectorX_eq_pathLossFieldObservable (Φ := Φ)
          (l := l) (τ := τ) (φ := F.φ) (a := atest b) (Z := S τ Z0) (b := b)
          (hback b).2.1
        rw [hX]
        have hMcongr : (∫ s in (0 : ℝ)..τ,
            |pathLossTruncatedTransportField T S Φ (atest b) M s (S s Z0)|)
            = ∫ s in (0 : ℝ)..τ,
            |pathLossTruncatedTransportField T S Φ (atest b) (m N) s (S s Z0)| := rfl
        rw [hMcongr]
        exact hpt
      · dsimp [Fgood]
        simp only [if_pos hZH, if_neg hsep]
        exact Finset.sum_nonneg fun b _ =>
          intervalIntegral.integral_nonneg hτ0 (fun s _ => abs_nonneg _)
    · have hnot : ¬ Z0 ∈ H := hZH
      simp [Fgood, hnot]
  have hG_lin : (∫⁻ Z0 : Config N, ENNReal.ofReal
        (if Z0 ∈ H then SumInt Z0 else 0) ∂μ0)
      ≤ ENNReal.ofReal (Cf * (l : ℝ) * (M : ℝ) ^ 4 * t *
          (N : ℝ) ^ (-(1 / 6 : ℝ) + 2 * γ / 3) *
          (Real.log (N : ℝ)) ^ (2 / 3 : ℝ)) := by
    have hcongr : (∫⁻ Z0 : Config N, ENNReal.ofReal
          (if Z0 ∈ H then SumInt Z0 else 0) ∂μ0)
        = ∫⁻ Z0, Set.indicator H (fun _ => (1 : ℝ≥0∞)) Z0 *
            ENNReal.ofReal (SumInt Z0) ∂μ0 := by
      refine lintegral_congr fun Z0 => ?_
      by_cases hZH : Z0 ∈ H
      · simp [hZH, Set.indicator_of_mem]
      · simp [hZH, Set.indicator_of_notMem]
    rw [hcongr]
    have hmain := m3p_lintegral_sum_time_bound (γ := γ) hbase hframe hN hS
      ht0 htT hτ0 hτt (fun b => (hback b).1) hM1 hA_M hCf0 hfield
    -- the sum-time lemma has `t τ γ` in order; supply explicitly
    simpa [H, SumInt, μ0] using hmain
  have hlinF : (∫⁻ Z0 : Config N, ENNReal.ofReal (Fgood Z0) ∂μ0)
      ≤ ENNReal.ofReal (Cf * (l : ℝ) * (M : ℝ) ^ 4 * t *
          (N : ℝ) ^ (-(1 / 6 : ℝ) + 2 * γ / 3) *
          (Real.log (N : ℝ)) ^ (2 / 3 : ℝ)) := by
    refine le_trans ?_ hG_lin
    refine lintegral_mono fun Z0 => ENNReal.ofReal_le_ofReal ?_
    exact hFG Z0
  simpa [Fgood, H, μ0] using hlinF

end GoodSetLintegral

end RieszChaos.ProofsB
