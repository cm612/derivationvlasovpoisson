module

public import VPFPChaos.Tracking.L.TimeZeroIntegral
public import Mathlib.MeasureTheory.Measure.Regular

/-!
# Block L: time-zero continuity, pointwise convergence layer

This file upgrades the spatial-law `L¹` convergence of `E s` to `E 0` into
pointwise convergence at almost every spatial point and then into almost-sure
continuity of `s ↦ E s (γ p s).1` along the reference trajectory.

The key elementary observation is that a family of uniformly Lipschitz
functions converging in `L¹(μ)` to `0` actually converges pointwise on the
support of `μ`: at a point of positive ball measure, a value of size at least
`ε` forces a ball of radius of order `ε` on which the function is at least
`ε / 2`, giving a fixed positive lower bound for the `L¹(μ)` norm.
-/

@[expose] public section

namespace VPFPChaos.Tracking

open CoulombCutoff MeasureTheory Set Filter Topology
open scoped NNReal ENNReal
open VPFPChaos.Tracking.X2

/-- Any finite Borel measure on `Pos` gives full measure to the set of points
whose every ball has positive measure. -/
lemma trkL_tz_ae_ball_measure_pos {μ : Measure Pos} [IsFiniteMeasure μ] :
    ∀ᵐ x ∂μ, ∀ r : ℝ, 0 < r → 0 < μ (Metric.ball x r) := by
  classical
  let U : Set Pos := {x | ∃ r : ℝ, 0 < r ∧ μ (Metric.ball x r) = 0}
  have hUopen : IsOpen U := by
    rw [Metric.isOpen_iff]
    rintro x ⟨r, hr, hzero⟩
    refine ⟨r, hr, ?_⟩
    intro y hy
    have hyx : dist y x < r := by simpa [Metric.mem_ball] using hy
    refine ⟨r - dist y x, by linarith, ?_⟩
    have hsub : Metric.ball y (r - dist y x) ⊆ Metric.ball x r := by
      intro z hz
      have hzy : dist z y < r - dist y x := by simpa [Metric.mem_ball] using hz
      have hzx : dist z x < r := by
        calc dist z x ≤ dist z y + dist y x := dist_triangle z y x
          _ < r - dist y x + dist y x := by linarith
          _ = r := by ring
      simpa [Metric.mem_ball] using hzx
    exact measure_mono_null hsub hzero
  have hμU : μ U = 0 := by
    by_contra hne
    have htop : μ U ≠ ∞ := measure_ne_top μ U
    have hreg : μ.Regular := by infer_instance
    have hhalf : μ U / 2 < μ U := ENNReal.half_lt_self hne htop
    obtain ⟨K, hKU, hKcompact, hKbig⟩ := hreg.innerRegular hUopen (μ U / 2) hhalf
    have hhalfpos : 0 < μ U / 2 := ENNReal.div_pos_iff.mpr ⟨hne, by simp⟩
    have hKpos : 0 < μ K := lt_trans hhalfpos hKbig
    let r : K → ℝ := fun x => Classical.choose (hKU x.2)
    have hrpos : ∀ x : K, 0 < r x := fun x => (Classical.choose_spec (hKU x.2)).1
    have hrzero : ∀ x : K, μ (Metric.ball x.1 (r x)) = 0 :=
      fun x => (Classical.choose_spec (hKU x.2)).2
    have hcover : K ⊆ ⋃ x : K, Metric.ball x.1 (r x) := by
      intro x hx
      refine Set.mem_iUnion.mpr ⟨⟨x, hx⟩, ?_⟩
      simpa [Metric.mem_ball] using hrpos ⟨x, hx⟩
    have hopen : ∀ x : K, IsOpen (Metric.ball x.1 (r x)) := fun _ => Metric.isOpen_ball
    obtain ⟨t, ht⟩ := hKcompact.elim_finite_subcover (fun x : K => Metric.ball x.1 (r x)) hopen hcover
    have hKle : μ K ≤ μ (⋃ x ∈ t, Metric.ball x.1 (r x)) := measure_mono ht
    have hUnion0 : μ (⋃ x ∈ t, Metric.ball x.1 (r x)) = 0 := by
      refine le_antisymm ?_ zero_le
      calc μ (⋃ x ∈ t, Metric.ball x.1 (r x))
          ≤ ∑ x ∈ t, μ (Metric.ball x.1 (r x)) := measure_biUnion_finset_le t _
        _ = 0 := by simp [hrzero]
    have : μ K ≤ 0 := hKle.trans_eq hUnion0
    exact hKpos.ne' (le_antisymm this zero_le)
  have hae : ∀ᵐ x ∂μ, x ∉ U := measure_eq_zero_iff_ae_notMem.mp hμU
  filter_upwards [hae] with x hx
  intro rr hrr
  by_contra hzero
  exact hx ⟨rr, hrr, le_antisymm (not_lt.mp hzero) zero_le⟩

/-- **Pointwise convergence from `L¹(μ)` convergence and uniform Lipschitz
bounds.**  If `E s` and `E 0` are uniformly `C₀`-Lipschitz in the spatial
variable and `∫⁻ x, ‖E s x - E 0 x‖ ∂μ → 0`, then `E s x → E 0 x` at
`μ`-almost every `x`. -/
lemma trkL_tz_fixed_tendsto {T C₀ m κ ν : ℝ}
    {fIn : Phase → ℝ} {W : Measure C(ℝ≥0, Pos)} {E : ℝ → Pos → Pos}
    {γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase}
    (hT : 0 < T) (hC₀ : 0 < C₀) (hdata : IsData T C₀ m κ ν fIn W E γ)
    (x : Pos)
    (hx : ∀ r : ℝ, 0 < r → 0 < trkL_spatialMeasure fIn (Metric.ball x r))
    (hL : Tendsto (fun s : ℝ => ∫⁻ x : Pos, ENNReal.ofReal ‖E s x - E 0 x‖
      ∂(trkL_spatialMeasure fIn)) (𝓝[>] (0 : ℝ)) (𝓝 0)) :
    Tendsto (fun s : ℝ => E s x) (𝓝[>] (0 : ℝ)) (𝓝 (E 0 x)) := by
  set μ : Measure Pos := trkL_spatialMeasure fIn with hμ
  have hμprob : IsProbabilityMeasure μ := trkL_spatialMeasure_isProbability hdata
  have hT0 : (0 : ℝ) ∈ Icc (0 : ℝ) T := ⟨le_rfl, hT.le⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  rw [Metric.tendsto_nhds]
  intro ε hε
  set r : ℝ := ε / (8 * C₀) with hrdef
  have hrpos : 0 < r := by
    rw [hrdef]
    positivity
  let B : Set Pos := Metric.ball x r
  have hBmeas : MeasurableSet B := Metric.isOpen_ball.measurableSet
  have hBpos : 0 < μ B := hx r hrpos
  have hBtop : μ B ≠ ∞ := measure_ne_top μ B
  set c : ℝ := (ε / 2) * (μ B).toReal with hcdef
  have hmpos : 0 < (μ B).toReal := ENNReal.toReal_pos hBpos.ne' hBtop
  have hcpos : 0 < c := by
    rw [hcdef]
    positivity
  have hsmall := ENNReal.tendsto_nhds_zero.mp hL (ENNReal.ofReal c)
    (ENNReal.ofReal_pos.mpr hcpos)
  filter_upwards [hsmall, Ioo_mem_nhdsGT hT] with s hsL hsI
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
  by_contra hnot
  have hge : ε ≤ ‖E s x - E 0 x‖ := not_lt.mp hnot
  have hsIcc : s ∈ Icc (0 : ℝ) T := ⟨hsI.1.le, hsI.2.le⟩
  have hpt : ∀ y ∈ B, ENNReal.ofReal (3 * ε / 4) ≤
      ENNReal.ofReal ‖E s y - E 0 y‖ := by
    intro y hy
    have hdist : dist y x < r := by simpa [Metric.mem_ball, B] using hy
    have hn : ‖y - x‖ < r := by simpa [dist_eq_norm] using hdist
    have hLip_s : ‖E s y - E s x‖ ≤ C₀ * ‖y - x‖ := hdata.field_lip s hsIcc y x
    have hLip_0 : ‖E 0 y - E 0 x‖ ≤ C₀ * ‖y - x‖ := hdata.field_lip 0 hT0 y x
    have hdiff : ‖(E s y - E 0 y) - (E s x - E 0 x)‖ ≤ 2 * C₀ * ‖y - x‖ := by
      have hEq : (E s y - E 0 y) - (E s x - E 0 x)
          = (E s y - E s x) - (E 0 y - E 0 x) := by abel
      rw [hEq]
      calc ‖(E s y - E s x) - (E 0 y - E 0 x)‖
          ≤ ‖E s y - E s x‖ + ‖E 0 y - E 0 x‖ := norm_sub_le _ _
        _ ≤ C₀ * ‖y - x‖ + C₀ * ‖y - x‖ := add_le_add hLip_s hLip_0
        _ = 2 * C₀ * ‖y - x‖ := by ring
    have hrev : ‖E s x - E 0 x‖ - ‖(E s y - E 0 y) - (E s x - E 0 x)‖
        ≤ ‖E s y - E 0 y‖ := by
      have htri : ‖E s x - E 0 x‖
          ≤ ‖E s y - E 0 y‖ + ‖(E s x - E 0 x) - (E s y - E 0 y)‖ := by
        have hEq : E s x - E 0 x
            = (E s y - E 0 y) + ((E s x - E 0 x) - (E s y - E 0 y)) := by abel
        calc ‖E s x - E 0 x‖
            = ‖(E s y - E 0 y) + ((E s x - E 0 x) - (E s y - E 0 y))‖ :=
              congrArg norm hEq
          _ ≤ ‖E s y - E 0 y‖ + ‖(E s x - E 0 x) - (E s y - E 0 y)‖ :=
              norm_add_le (E s y - E 0 y) ((E s x - E 0 x) - (E s y - E 0 y))
      have hnormswap : ‖(E s x - E 0 x) - (E s y - E 0 y)‖
          = ‖(E s y - E 0 y) - (E s x - E 0 x)‖ := norm_sub_rev _ _
      linarith
    have hsmallLip : 2 * C₀ * ‖y - x‖ < ε / 4 := by
      have hrval : 2 * C₀ * r = ε / 4 := by
        rw [hrdef]
        field_simp [hC₀.ne']
        ring
      nlinarith [hn, hC₀]
    have h3 : 3 * ε / 4 ≤ ‖E s y - E 0 y‖ := by
      linarith [hge, hdiff, hrev, hsmallLip]
    exact ENNReal.ofReal_le_ofReal h3
  have hlower : ENNReal.ofReal (3 * ε / 4) * μ B
      ≤ ∫⁻ y in B, ENNReal.ofReal ‖E s y - E 0 y‖ ∂μ := by
    calc ENNReal.ofReal (3 * ε / 4) * μ B
        = ∫⁻ _y in B, ENNReal.ofReal (3 * ε / 4) ∂μ := by
          rw [setLIntegral_const]
      _ ≤ ∫⁻ y in B, ENNReal.ofReal ‖E s y - E 0 y‖ ∂μ := by
          refine lintegral_mono_ae ?_
          filter_upwards [ae_restrict_mem hBmeas] with y hy
          exact hpt y hy
  have hleL : ∫⁻ y in B, ENNReal.ofReal ‖E s y - E 0 y‖ ∂μ
      ≤ ∫⁻ y : Pos, ENNReal.ofReal ‖E s y - E 0 y‖ ∂μ := by
    simpa using lintegral_mono_set (μ := μ)
      (f := fun y : Pos => ENNReal.ofReal ‖E s y - E 0 y‖)
      (s := B) (t := Set.univ) (subset_univ B)
  have hLc : ∫⁻ y : Pos, ENNReal.ofReal ‖E s y - E 0 y‖ ∂μ ≤ ENNReal.ofReal c := hsL
  have hfl : ENNReal.ofReal (3 * ε / 4) * μ B
      = ENNReal.ofReal ((3 * ε / 4) * (μ B).toReal) := by
    conv_lhs => rw [← ENNReal.ofReal_toReal hBtop]
    rw [← ENNReal.ofReal_mul (by positivity)]
  have hle : ENNReal.ofReal ((3 * ε / 4) * (μ B).toReal)
      ≤ ENNReal.ofReal ((ε / 2) * (μ B).toReal) := by
    calc ENNReal.ofReal ((3 * ε / 4) * (μ B).toReal)
        = ENNReal.ofReal (3 * ε / 4) * μ B := hfl.symm
      _ ≤ ∫⁻ y in B, ENNReal.ofReal ‖E s y - E 0 y‖ ∂μ := hlower
      _ ≤ ENNReal.ofReal c := (hleL.trans hLc)
      _ = ENNReal.ofReal ((ε / 2) * (μ B).toReal) := by rw [hcdef]
  have hlt_real : (ε / 2) * (μ B).toReal < (3 * ε / 4) * (μ B).toReal := by
    have : ε / 2 < 3 * ε / 4 := by linarith
    exact mul_lt_mul_of_pos_right this hmpos
  have hlt_enn : ENNReal.ofReal ((ε / 2) * (μ B).toReal)
      < ENNReal.ofReal ((3 * ε / 4) * (μ B).toReal) :=
    ENNReal.ofReal_lt_ofReal_iff (by positivity) |>.mpr hlt_real
  exact not_lt_of_ge hle hlt_enn

/-- **Almost-sure pointwise convergence in space.**  Under `IsData`, for
`μ`-almost every `x`, `E s x → E 0 x` as `s ↓ 0`. -/
lemma trkL_tz_E_ae_tendsto
    {T C₀ m κ ν : ℝ} (hT : 0 < T) (hm : 3 < m) (hκ : 0 < κ)
    {fIn : Phase → ℝ} {W : Measure C(ℝ≥0, Pos)} {E : ℝ → Pos → Pos}
    {γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase}
    (hdata : IsData T C₀ m κ ν fIn W E γ) :
    ∀ᵐ x : Pos ∂(trkL_spatialMeasure fIn),
      Tendsto (fun s : ℝ => E s x) (𝓝[>] (0 : ℝ)) (𝓝 (E 0 x)) := by
  have hC₀ : 0 < C₀ := trkL_tz_C0_pos hdata
  have hL := trkL_tz_E_lintegral_tendsto_zero hT hm hκ hdata
  haveI : IsProbabilityMeasure (trkL_spatialMeasure fIn) :=
    trkL_spatialMeasure_isProbability hdata
  haveI : IsFiniteMeasure (trkL_spatialMeasure fIn) := inferInstance
  filter_upwards [trkL_tz_ae_ball_measure_pos (μ := trkL_spatialMeasure fIn)] with x hx
  exact trkL_tz_fixed_tendsto hT hC₀ hdata x hx hL

end VPFPChaos.Tracking
