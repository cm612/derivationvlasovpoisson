module

public import VPFPChaos.Tracking.Interface.S3
public import VPFPChaos.Tracking.S2.All
public import Mathlib.MeasureTheory.Measure.Portmanteau
public import Mathlib.MeasureTheory.Measure.RegularityCompacts

/-!
# Weak limits and density bounds (block S3)

Two measure-theoretic tools used in the density and Hölder estimates of block S3:

* a measure with a `trkS2_densityMass` bound is dominated by `C • volume`;
* if a sequence of finite measures is uniformly dominated by `C • volume` and converges
  weakly on bounded continuous functions, the weak limit is dominated by `C • volume`.

Main declarations: `trkS3_measure_le_of_densityMass`,
`trkS3_measure_le_of_weak_limit`.
-/

@[expose] public section

namespace VPFPChaos.Tracking.S3

open CoulombCutoff MeasureTheory Set Metric Filter Topology
open VPFPChaos.Tracking.Interface
open VPFPChaos.Tracking.S2
open scoped NNReal ENNReal

/-- A measure with bounded density `C` is dominated by `C • volume`. -/
lemma trkS3_measure_le_of_densityMass {μ : Measure Pos} {C : ℝ}
    (hC : 0 ≤ C) (h : trkS2_densityMass μ C) :
    μ ≤ ENNReal.ofReal C • (volume : Measure Pos) := by
  obtain ⟨⟨g, hgm, hgb, hμeq⟩, -⟩ := h
  rw [Measure.le_iff]
  intro s hs
  rw [hμeq, withDensity_apply _ hs, smul_apply, smul_eq_mul]
  trans ∫⁻ x in s, ENNReal.ofReal C ∂volume
  · refine setLIntegral_mono' hs ?_
    intro x _
    exact ENNReal.ofReal_le_ofReal (hgb x).2
  · rw [setLIntegral_const]

/-- If probability measures `μn` converge to `μ` on bounded continuous test functions and
each `μn` is dominated by `M • volume`, then `μ` is dominated by `M • volume`. -/
lemma trkS3_measure_le_of_weak_limit {μn : ℕ → Measure Pos} {μ : Measure Pos} {M : ℝ}
    (hMpos : 0 < M)
    (hμn_prob : ∀ n : ℕ, IsProbabilityMeasure (μn n))
    (hμ_prob : IsProbabilityMeasure μ)
    (hdom : ∀ n : ℕ, μn n ≤ ENNReal.ofReal M • (volume : Measure Pos))
    (hw : trkS3WeakConv μn μ) :
    μ ≤ ENNReal.ofReal M • (volume : Measure Pos) := by
  classical
  haveI : IsProbabilityMeasure μ := hμ_prob
  let μP : ProbabilityMeasure Pos := ⟨μ, hμ_prob⟩
  let μnP : ℕ → ProbabilityMeasure Pos := fun n => ⟨μn n, hμn_prob n⟩
  have hlim : Tendsto μnP atTop (𝓝 μP) := by
    rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
    intro f
    have hf_cont : Continuous (f : Pos → ℝ) := f.continuous
    have hf_bdd : ∃ C : ℝ, ∀ x, |(f : Pos → ℝ) x| ≤ C := by
      refine ⟨‖f‖, fun x => ?_⟩
      simpa [Real.norm_eq_abs] using f.norm_coe_le_norm x
    have h := hw (f : Pos → ℝ) hf_cont hf_bdd
    simpa [μP, μnP] using h
  -- open-set bound
  have hopen : ∀ U : Set Pos, IsOpen U → μ U ≤ ENNReal.ofReal M * volume U := by
    intro U hU
    have hport := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hlim hU
    have hpin : atTop.liminf (fun n => (μnP n : Measure Pos) U) ≤
        ENNReal.ofReal M * volume U := by
      have hbdd : ∀ n, (μnP n : Measure Pos) U ≤ ENNReal.ofReal M * volume U := by
        intro n
        have h := (Measure.le_iff.mp (hdom n)) U hU.measurableSet
        rw [smul_apply, smul_eq_mul] at h
        simpa [μnP] using h
      refine Filter.liminf_le_of_le (a := ENNReal.ofReal M * volume U) ?_ ?_
      · exact ⟨0, Eventually.of_forall fun n => by exact bot_le⟩
      · intro b hb
        obtain ⟨n, hn1, hn2⟩ := (hb.and (Eventually.of_forall hbdd)).exists
        exact hn1.trans hn2
    exact hport.trans hpin
  rw [Measure.le_iff]
  intro A hA
  by_cases hvol : volume A = ⊤
  · rw [smul_apply, smul_eq_mul, hvol]
    rw [ENNReal.mul_top (ENNReal.ofReal_pos.mpr hMpos).ne']
    exact le_top
  · -- outer regularity of volume
    refine ENNReal.le_of_forall_pos_le_add ?_
    intro ε hε _
    have hεpos : 0 < (ε : ℝ) := by exact_mod_cast hε
    obtain ⟨U, hAU, hUopen, hUvol_top, hUdiff⟩ :=
      MeasurableSet.exists_isOpen_sdiff_lt (μ := (volume : Measure Pos)) hA hvol
        (ε := ENNReal.ofReal ((ε : ℝ) / (2 * M))) ((ENNReal.ofReal_pos.mpr (by positivity)).ne')
    have hμA_le : μ A ≤ ENNReal.ofReal M * volume U := by
      calc μ A ≤ μ U := measure_mono hAU
        _ ≤ ENNReal.ofReal M * volume U := hopen U hUopen
    have hvolU_eq : volume U = volume A + volume (U \ A) := by
      rw [← measure_union disjoint_sdiff_self_right (hUopen.measurableSet.diff hA), union_sdiff_cancel hAU]
    have hUvol_le : volume U ≤ volume A + ENNReal.ofReal ((ε : ℝ) / (2 * M)) := by
      rw [hvolU_eq]
      exact add_le_add_right hUdiff.le _
    have hmul : ENNReal.ofReal M * volume U ≤
        ENNReal.ofReal M * (volume A + ENNReal.ofReal ((ε : ℝ) / (2 * M))) :=
      mul_le_mul_of_nonneg_left hUvol_le (by positivity)
    have hfin : (volume A) ≠ ⊤ := hvol
    have hcalc : ENNReal.ofReal M *
          (volume A + ENNReal.ofReal ((ε : ℝ) / (2 * M))) =
        ENNReal.ofReal M * volume A + ENNReal.ofReal ((ε : ℝ) / 2) := by
      rw [mul_add, ← ENNReal.ofReal_mul hMpos.le]
      congr 1
      have : M * ((ε : ℝ) / (2 * M)) = (ε : ℝ) / 2 := by
        field_simp [hMpos.ne']
      rw [this]
    have hεle : ENNReal.ofReal ((ε : ℝ) / 2) ≤ (ε : ENNReal) := by
      have hcoe : (ε : ENNReal) = ENNReal.ofReal (ε : ℝ) := ENNReal.ofReal_coe_nnreal.symm
      rw [hcoe]
      refine ENNReal.ofReal_le_ofReal ?_
      have := ε.2
      linarith
    calc μ A ≤ ENNReal.ofReal M * volume U := hμA_le
      _ ≤ ENNReal.ofReal M * (volume A + ENNReal.ofReal ((ε : ℝ) / (2 * M))) := hmul
      _ = ENNReal.ofReal M * volume A + ENNReal.ofReal ((ε : ℝ) / 2) := hcalc
      _ ≤ ENNReal.ofReal M * volume A + (ε : ENNReal) := by gcongr

end VPFPChaos.Tracking.S3
