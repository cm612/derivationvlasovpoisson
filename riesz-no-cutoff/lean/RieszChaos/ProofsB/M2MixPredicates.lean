module

public import RieszChaos.ProofsB.M2MixEstimate
public import RieszChaos.ProofsB.PathwiseComparisonPredicates
public import RieszChaos.ProofsB.PathwiseComparisonBadSet

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology InnerProduct InnerProductSpace BigOperators ENNReal

namespace RieszChaos.ProofsB.Mixture

open RieszChaos RieszChaos.Proofs RieszChaos.ProofsB

variable {T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}

lemma m2mix_integral_bound_of_dominated
    (hbase : PathLossProfile T f) (hframe : IsVlasovFrame 2 T f Φ)
    {W : Phase → ℝ} {M : ℝ} (hW : IsReferenceMixtureDensity W M)
    {N : ℕ} (hN : 2 ≤ N) {S : ℝ → Config N → Config N} (hS : IsRieszParticleFlow 2 S)
    {t τ γ : ℝ} (ht0 : 0 < t) (htT : t ≤ T) (hτ0 : 0 ≤ τ) (hτt : τ ≤ t)
    {l : ℕ} {atest : Fin l → ℝ → Phase → ℝ}
    (ha : ∀ b : Fin l, IsBackwardTest 2 T f Φ (atest b))
    {M : ℕ} (hM : 1 ≤ M)
    (hA : ∀ b : Fin l, ∀ s ∈ Set.Icc (0 : ℝ) T,
      IsCbOneBound (atest b s) ((M : ℝ) ^ 4))
    {Cf : ℝ} (hCf0 : 0 ≤ Cf)
    (hfield : ∀ b : Fin l, ∀ s ∈ Set.Icc (0 : ℝ) T,
      let Q := referenceLaw f W N .mixture s
      let g : Config N → ℝ := fun z =>
        pathLossTruncatedTransportField T S Φ (atest b) M s z
      Integrable (fun z => |g z| ^ (3 / 2 : ℝ)) Q ∧
      configLpNorm Q (3 / 2 : ℝ) g ≤ Cf * (M : ℝ) ^ 4 * (N : ℝ) ^ (-(1 / 6 : ℝ)) *
        (Real.log (N : ℝ)) ^ (2 / 3 : ℝ))
    {F : Config N → ℝ} (hFnn : ∀ Z0, 0 ≤ F Z0)
    (hFG : ∀ Z0 : Config N, F Z0 ≤
      if pathVN S f W .mixture t Z0 ≤ γ * Real.log (N : ℝ)
      then ∑ b : Fin l, ∫ s in (0 : ℝ)..τ,
        |pathLossTruncatedTransportField T S Φ (atest b) M s (S s Z0)|
      else 0) :
    (∫ Z0, F Z0 ∂(initialProductLaw (f 0) N))
      ≤ Cf * (l : ℝ) * (M : ℝ) ^ 4 * t *
          (N : ℝ) ^ (-(1 / 6 : ℝ) + 2 * γ / 3) *
          (Real.log (N : ℝ)) ^ (2 / 3 : ℝ) := by
  classical
  let μ0 := initialProductLaw (f 0) N
  let H : Set (Config N) := {Z0 : Config N |
    pathVN S f W .mixture t Z0 ≤ γ * Real.log (N : ℝ)}
  let SumInt : Config N → ℝ := fun Z0 =>
    ∑ b : Fin l, ∫ s in (0 : ℝ)..τ,
      |pathLossTruncatedTransportField T S Φ (atest b) M s (S s Z0)|
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hlogN_nn : 0 ≤ Real.log (N : ℝ) := by
    refine Real.log_nonneg ?_
    exact_mod_cast (show 1 ≤ N by omega)
  let B : ℝ := Cf * (l : ℝ) * (M : ℝ) ^ 4 * t *
    (N : ℝ) ^ (-(1 / 6 : ℝ) + 2 * γ / 3) *
    (Real.log (N : ℝ)) ^ (2 / 3 : ℝ)
  have hB0 : 0 ≤ B := by
    dsimp [B]
    have h1 : 0 ≤ (N : ℝ) ^ (-(1 / 6 : ℝ) + 2 * γ / 3) :=
      Real.rpow_nonneg hNpos.le _
    have h2 : 0 ≤ (Real.log (N : ℝ)) ^ (2 / 3 : ℝ) :=
      Real.rpow_nonneg hlogN_nn _
    positivity
  have hHmeas : MeasurableSet H :=
    measurableSet_le (measurable_pathVN_of_profile hbase hW.continuous
      hW.nonneg hN hS htT) measurable_const
  have hFG' : ∀ Z0 : Config N, F Z0 ≤ if Z0 ∈ H then SumInt Z0 else 0 := by
    intro Z0
    by_cases hZH : Z0 ∈ H
    · have := hFG Z0
      have hHval : (pathVN S f W .mixture t Z0 ≤ γ * Real.log (N : ℝ)) := hZH
      simp only [hHval, if_true] at this
      simp [hZH, SumInt, this]
    · have hnot : ¬ (pathVN S f W .mixture t Z0 ≤ γ * Real.log (N : ℝ)) := hZH
      have := hFG Z0
      simp only [hnot, if_false] at this
      simp [hZH, this]
  have hG_lin : (∫⁻ Z0, ENNReal.ofReal
        (if Z0 ∈ H then SumInt Z0 else 0) ∂μ0)
      ≤ ENNReal.ofReal B := by
    have hcongr : (∫⁻ Z0, ENNReal.ofReal (if Z0 ∈ H then SumInt Z0 else 0) ∂μ0)
        = ∫⁻ Z0, Set.indicator H (fun _ => (1 : ℝ≥0∞)) Z0 *
            ENNReal.ofReal (SumInt Z0) ∂μ0 := by
      refine lintegral_congr fun Z0 => ?_
      by_cases hZH : Z0 ∈ H
      · simp [hZH, Set.indicator_of_mem]
      · simp [hZH, Set.indicator_of_notMem]
    rw [hcongr]
    have hmain := m2mix_lintegral_sum_time_bound (γ := γ) hbase hframe hW hN hS ht0 htT hτ0 hτt
      ha hM hA hCf0 hfield
    simpa [H, SumInt, B, μ0] using hmain
  have hlinF : (∫⁻ Z0, ENNReal.ofReal (F Z0) ∂μ0) ≤ ENNReal.ofReal B := by
    refine le_trans ?_ hG_lin
    refine lintegral_mono fun Z0 => ENNReal.ofReal_le_ofReal (hFG' Z0)
  have hres := m3p_integral_le_of_lintegral hFnn hB0 hlinF
  simpa [B, μ0] using hres


lemma m2mix_goodSet_lintegral_bound
    [IsFiniteMeasure (vlasovMeasure f 0)]
    (hbase : PathLossProfile T f) (hframe : IsVlasovFrame 2 T f Φ)
    {W : Phase → ℝ} {M : ℝ} (hW : IsReferenceMixtureDensity W M)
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
        (Real.log (N : ℝ)) ^ (2 / 3 : ℝ)) :
    (by classical exact
      ((∫⁻ Z0 : Config N, ENNReal.ofReal
        (if pathVN S f W .mixture t Z0 ≤ γ * Real.log (N : ℝ)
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
    pathVN S f W .mixture t Z0 ≤ γ * Real.log (N : ℝ)}
  have hHmeas : MeasurableSet H :=
    measurableSet_le (measurable_pathVN_of_profile hbase hW.continuous
      hW.nonneg hN hS htT) measurable_const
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
    have hmain := m2mix_lintegral_sum_time_bound (γ := γ) hbase hframe hW hN hS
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

end RieszChaos.ProofsB.Mixture
