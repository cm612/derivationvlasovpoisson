module

public import VPFPChaos.Tracking.X2.AnalyticHJMax
public import VPFPChaos.Tracking.X2.AnalyticBudget
public import VPFPChaos.Tracking.X2.DstarComponentSpeed

/-!
# X2: analytic proofs of the two martingale part bounds

This file assembles the analytic tail/moment estimates into the two remaining
`trkX2PartBound` summands (4 and 5), using measurable representatives of the
a.e. measurable supremum majorants.
-/

@[expose] public section

namespace VPFPChaos.Tracking.X2

open VPFPChaos VPFPChaos.Dynkin VPFPChaos.Tracking VPFPChaos.Tracking.S1
  VPFPChaos.Tracking.Interface CoulombCutoff MeasureTheory ProbabilityTheory Filter Topology Set Classical
open scoped NNReal ENNReal

/-- Summand 5 (maximal `sqrt(1+E)` martingale) from the analytic chaining bound. -/
theorem trkX2PartBound_five_analytic (T C0 m κ c L0 : ℝ) :
    trkX2PartBound T C0 m κ c L0 (5 : Fin 6) := by
  intro hT hm hκ r hr
  obtain ⟨C, hCpos, hCbound⟩ :=
    trkX2_chainMomentBound_le_budget (r := r) (V := 1) hr (by norm_num) hT
  refine ⟨C, hCpos, ?_⟩
  intro N ν hN hRange fIn W E γ hData Z hSol
  have hν0 : 0 < ν := trkX2_inRange_pos hN hRange
  have hν1 : ν ≤ 1 := trkX2_inRange_le_one hRange
  haveI : IsProbabilityMeasure (initialMeasure fIn) :=
    trkX2_initialMeasure_isProb fIn hData.mass
  let P : Measure (Config N × Noise N) := sampleLaw N fIn W
  haveI : IsProbabilityMeasure P := by
    dsimp [P, sampleLaw]
    haveI : IsProbabilityMeasure W := hData.wiener.isProbabilityMeasure
    infer_instance
  let fE : Config N → ℝ := fun z => Real.sqrt (1 + trkX2_energyR N z)
  let M : ℝ → Config N × Noise N → ℝ := trkX2_martFunc ν fE Z
  have hM0 : ∀ ω, M 0 ω = 0 := by
    intro ω
    simp [M, trkX2_martFunc_zero]
  have hmgf : ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ T → ∀ lam : ℝ,
      Integrable (fun ω => Real.exp (lam * (M t ω - M s ω))) P ∧
      ∫ ω, Real.exp (lam * (M t ω - M s ω)) ∂P ≤ Real.exp (1 * lam ^ 2 * (t - s)) := by
    intro s t hs0 hst htT lam
    have h := trkX2_fixed_E_mgf hT hm hκ hν0 hν1 hData hN hRange
      s t hs0 hst htT Z hSol lam
    refine ⟨by simpa [P, M, fE] using h.1, ?_⟩
    have hb : ∫ ω, Real.exp (lam * (M t ω - M s ω)) ∂P ≤
        Real.exp (ν * lam ^ 2 * (1 / (N : ℝ)) * (t - s)) := by
      simpa [P, M, fE] using h.2
    refine hb.trans ?_
    apply Real.exp_le_exp.mpr
    have hlam2 : 0 ≤ lam ^ 2 := sq_nonneg _
    have hts : 0 ≤ t - s := sub_nonneg.mpr hst
    have hprod : 0 ≤ lam ^ 2 * (t - s) := mul_nonneg hlam2 hts
    have hinv : (1 / (N : ℝ)) ≤ 1 := by
      rw [one_div]
      exact inv_le_one_of_one_le₀ (by exact_mod_cast (by omega : 1 ≤ N))
    have hcoef : ν * (1 / (N : ℝ)) ≤ 1 := by
      calc ν * (1 / (N : ℝ)) ≤ 1 * 1 :=
            mul_le_mul hν1 hinv (by positivity) (by norm_num)
        _ = 1 := by ring
    calc ν * lam ^ 2 * (1 / (N : ℝ)) * (t - s)
        = (ν * (1 / (N : ℝ))) * (lam ^ 2 * (t - s)) := by ring
      _ ≤ 1 * (lam ^ 2 * (t - s)) := mul_le_mul_of_nonneg_right hcoef hprod
      _ = 1 * lam ^ 2 * (t - s) := by ring
  have hcont : ∀ᵐ ω ∂P, ContinuousOn (fun t => M t ω) (Icc (0 : ℝ) T) := by
    have h := trkX2_solves_martE_continuousOn_ae hSol
    filter_upwards [h] with ω hω
    simpa [P, M, fE] using hω
  have hSmeas : AEMeasurable (trkX2_supOn M T) P :=
    trkX2_supOn_aemeasurable_of_mgf hT hM0 hmgf hcont
  let g : Config N × Noise N → ℝ≥0∞ := AEMeasurable.mk (trkX2_supOn M T) hSmeas
  have hgmeas : Measurable g := hSmeas.measurable_mk
  have hS_ae : (trkX2_supOn M T) =ᵐ[P] g := hSmeas.ae_eq_mk
  refine ⟨g, hgmeas, ?_, ?_⟩
  · filter_upwards [hS_ae] with ω hω
    have hD : trkX2_Dpart c T ν N γ Z (5 : Fin 6) ω = trkX2_supOn M T ω := by
      simp [trkX2_Dpart, trkX2_Dterm5, trkX2_supOn, M, fE, trkX2_martFunc]
    rw [hD, hω]
  · have hgInt : ∫⁻ ω, (g ω) ^ r ∂P = ∫⁻ ω, (trkX2_supOn M T ω) ^ r ∂P := by
      refine lintegral_congr_ae ?_
      filter_upwards [hS_ae] with ω hω
      rw [hω]
    rw [hgInt]
    have hmom := trkX2_supOn_moment_of_mgf hT (by norm_num : (0 : ℝ) < 1) hM0 hmgf hcont hr
    refine hmom.trans ?_
    apply ENNReal.ofReal_le_ofReal
    exact hCbound N

/-- Summand 4 (maximal stopped `sqrt(H_J)` martingale) from the analytic chaining bound. -/
theorem trkX2PartBound_four_analytic (T C0 m κ c L0 : ℝ) :
    trkX2PartBound T C0 m κ c L0 (4 : Fin 6) := by
  intro hT hm hκ r hr
  obtain ⟨C, hCpos, hCbound⟩ := trkX2_unionMomentBound_le_budget (r := r) hr hT
  refine ⟨C, hCpos, ?_⟩
  intro N ν hN hRange fIn W E γ hData Z hSol
  have hν0 : 0 < ν := trkX2_inRange_pos hN hRange
  have hν1 : ν ≤ 1 := trkX2_inRange_le_one hRange
  haveI : IsProbabilityMeasure (initialMeasure fIn) :=
    trkX2_initialMeasure_isProb fIn hData.mass
  let P : Measure (Config N × Noise N) := sampleLaw N fIn W
  haveI : IsProbabilityMeasure P := by
    dsimp [P, sampleLaw]
    haveI : IsProbabilityMeasure W := hData.wiener.isProbabilityMeasure
    infer_instance
  let Smax : Config N × Noise N → ℝ≥0∞ :=
    trkX2_martHJMaxSup ν (trkX2_R c N) T Z
  have hSmeas : AEMeasurable Smax P :=
    trkX2_random_H_max_aemeasurable hT hm hκ hν0 hν1 hData hN hRange c Z hSol
  let g : Config N × Noise N → ℝ≥0∞ := AEMeasurable.mk Smax hSmeas
  have hgmeas : Measurable g := hSmeas.measurable_mk
  have hS_ae : Smax =ᵐ[P] g := hSmeas.ae_eq_mk
  refine ⟨g, hgmeas, ?_, ?_⟩
  · filter_upwards [hS_ae] with ω hω
    have hle := trkX2_martHJ_stopped_le_MaxSup ν c T hT.le Z ω
    have hD : trkX2_Dpart c T ν N γ Z (4 : Fin 6) ω =
        ⨆ i : Fin N, ⨆ t ∈ Icc (0 : ℝ) (trkX2_stop c T N Z ω),
          ENNReal.ofReal
            |trkX2_mart ν (fun z : Config N => Real.sqrt (trkX2_H N
                (trkX2_component (trkX2_R c N) (trkX2_initX ω) i) z)) (Z ω) t| := by
      simp [trkX2_Dpart, trkX2_Dterm4]
    rw [hD]
    exact hle.trans (le_of_eq hω)
  · have hgInt : ∫⁻ ω, (g ω) ^ r ∂P = ∫⁻ ω, (Smax ω) ^ r ∂P := by
      refine lintegral_congr_ae ?_
      filter_upwards [hS_ae] with ω hω
      rw [hω]
    rw [hgInt]
    have hmom := trkX2_random_H_max_moment hT hm hκ hν0 hν1 hData hN hRange
      c Z hSol hr
    refine hmom.trans ?_
    apply ENNReal.ofReal_le_ofReal
    exact hCbound N hN

end VPFPChaos.Tracking.X2
