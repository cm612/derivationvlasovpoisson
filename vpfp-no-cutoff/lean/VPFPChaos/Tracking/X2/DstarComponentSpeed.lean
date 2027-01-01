module

public import VPFPChaos.Tracking.X2.DstarRowPart
public import VPFPChaos.Tracking.X2.DCompMomentBound
public import VPFPChaos.Tracking.X2.RefSpeedMoment

/-!
# X2: component-size and reference-speed part bounds

This file adapts the independently proved maximal-component and reference-speed
estimates to the `trkX2PartBound` contract used by the six-summand `D_*` assembly.
The component bound keeps its small-scale hypothesis explicit.  The two martingale
parts are not addressed here.
-/

@[expose] public section

namespace VPFPChaos.Tracking.X2

open CoulombCutoff MeasureTheory ProbabilityTheory Set Classical
open VPFPChaos.Tracking.Interface
open scoped NNReal ENNReal

/-- The `ℝ≥0∞` maximal component size is measurable under `sampleLaw`. -/
lemma trkX2_measurable_maxCompSize {N : ℕ} (hN : 0 < N) (c : ℝ) :
    Measurable fun ω : Config N × Noise N =>
      trkX2_maxCompSize (trkX2_R c N) (trkX2_initX ω) := by
  classical
  have hbase : Measurable fun X : Fin N → Pos =>
      trkX2_maxCompSizeR (trkX2_R c N) X :=
    trkX2_measurable_maxCompSizeR (by omega : 1 ≤ N) c
  have hof : Measurable fun X : Fin N → Pos =>
      trkX2_maxCompSize (trkX2_R c N) X := by
    have hEq : (fun X : Fin N → Pos => trkX2_maxCompSize (trkX2_R c N) X) =
        fun X => ENNReal.ofReal (trkX2_maxCompSizeR (trkX2_R c N) X) := by
      funext X
      exact trkX2_maxCompSize_eq_ofReal hN (trkX2_R c N) X
    rw [hEq]
    exact ENNReal.measurable_ofReal.comp hbase
  exact hof.comp trkX2_measurable_initX

/-- The maximal component size satisfies the `D_*` part contract at every scale
where its geometric tail ratio is at most `1/2`. -/
theorem trkX2PartBound_one (T C0 m κ c L0 : ℝ) (hc : 0 < c)
    (hρle : trkX2_compTailRatio C0 κ c ≤ 1 / 2) :
    trkX2PartBound T C0 m κ c L0 (1 : Fin 6) := by
  intro hT hm hκ r hr
  refine ⟨trkX2_compMomentConst C0 κ c r, trkX2_compMomentConst_pos C0 κ c r, ?_⟩
  intro N ν hN hRange fIn W E γ hData Z hSol
  let g : Config N × Noise N → ℝ≥0∞ := fun ω =>
    trkX2_maxCompSize (trkX2_R c N) (trkX2_initX ω)
  have hgmeas : Measurable g := trkX2_measurable_maxCompSize (by omega) c
  have hgmaj : ∀ᵐ ω ∂(sampleLaw N fIn W),
      trkX2_Dpart c T ν N γ Z (1 : Fin 6) ω ≤ g ω := by
    apply Filter.Eventually.of_forall
    intro ω
    simp [trkX2_Dpart, trkX2_Dterm1, g]
  have hC0 : 0 < C0 := trkX2_C0_pos hData.nonneg hData.mass hData.bound
  have hlp := trkX2_maxCompSize_lpNorm_uniform hC0 hm hκ hc hρle r hr
    hData.wiener hData.mass hData.measurable hData.nonneg hData.bound hN
  have hL : 0 ≤ trkX2_L N := by linarith [trkX2_L_ge_one N]
  have hB : 0 ≤ trkX2_compMomentConst C0 κ c r * trkX2_L N :=
    mul_nonneg (trkX2_compMomentConst_pos C0 κ c r).le hL
  have hint := trkX2_lintegral_rpow_le_of_lpNorm_le (sampleLaw N fIn W)
    (by linarith : 0 < r) hB hlp
  exact ⟨g, hgmeas, hgmaj, hint⟩

/-- The maximal reference speed satisfies the `D_*` part contract at every scale. -/
theorem trkX2PartBound_three (T C0 m κ c L0 : ℝ) :
    trkX2PartBound T C0 m κ c L0 (3 : Fin 6) := by
  intro hT hm hκ r hr
  obtain ⟨C, hC, hbound⟩ := trkX2_refMajorant_rpow_le_inRange
    T C0 m κ L0 hT hm hκ r hr
  refine ⟨C, hC, ?_⟩
  intro N ν hN hRange fIn W E γ hData Z hSol
  let g : Config N × Noise N → ℝ≥0∞ := trkX2_refMajorant C0 T ν
  have hgmeas : Measurable g := trkX2_measurable_refMajorant C0 T ν
  have hgmaj : ∀ᵐ ω ∂(sampleLaw N fIn W),
      trkX2_Dpart c T ν N γ Z (3 : Fin 6) ω ≤ g ω := by
    filter_upwards [trkX2_refSpeed_le_majorant hData] with ω hω
    simpa [trkX2_Dpart, trkX2_Dterm3, g] using hω
  exact ⟨g, hgmeas, hgmaj, hbound N ν hN hRange fIn W E γ hData⟩

/-- At a scale satisfying the component-tail hypothesis, only the two martingale
bounds remain needed for the fixed-scale `D_*` estimate. -/
theorem trkX2DstarAt_of_martingaleParts {T C0 m κ c L0 : ℝ} (hc : 0 < c)
    (hρle : trkX2_compTailRatio C0 κ c ≤ 1 / 2)
    (h4 : trkX2PartBound T C0 m κ c L0 (4 : Fin 6))
    (h5 : trkX2PartBound T C0 m κ c L0 (5 : Fin 6)) :
    trkX2DstarAt T C0 m κ c L0 :=
  trkX2DstarAt_of_openParts hc
    (trkX2PartBound_one T C0 m κ c L0 hc hρle)
    (trkX2PartBound_three T C0 m κ c L0) h4 h5

/-- Block X2 follows once the two martingale bounds are supplied at a common
scale satisfying the component-tail hypothesis. -/
theorem trkX2All_of_martingaleParts
    (hopen : ∀ T C0 m κ : ℝ, 0 < T → 3 < m → 0 < κ →
      ∃ c : ℝ, 0 < c ∧ ∃ L0 : ℝ, 0 < L0 ∧
        trkX2_compTailRatio C0 κ c ≤ 1 / 2 ∧
        trkX2PartBound T C0 m κ c L0 (4 : Fin 6) ∧
        trkX2PartBound T C0 m κ c L0 (5 : Fin 6)) :
    trkX2All := by
  apply trkX2Shared_of_openParts
  intro T C0 m κ hT hm hκ
  obtain ⟨c, hc, L0, hL0, hρle, h4, h5⟩ := hopen T C0 m κ hT hm hκ
  exact ⟨c, hc, L0, hL0,
    trkX2PartBound_one T C0 m κ c L0 hc hρle,
    trkX2PartBound_three T C0 m κ c L0, h4, h5⟩

end VPFPChaos.Tracking.X2
