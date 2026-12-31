module

public import RieszChaos.ProofsB.TwoLaw.TwoLawBase
public import RieszChaos.ProofsB.S11.Adapters.Core
public import RieszChaos.ProofsB.TwoLaw.S7S7Bounds

/-! Version for two laws of
`RieszChaos.ProofsB.S11.Adapters.Core`:
the paths and the field are those of the profile `f`, the particles are sampled
from `lawN N`, and the estimates for one particle hold for a majorant `lawD`. See `TwoLawBase`. -/

set_option autoImplicit false
set_option linter.all false

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal InnerProductSpace
open RieszChaos RieszChaos.ProofsB.TwoLaw

namespace RieszChaos.ProofsB.S11.Adapters
open RieszChaos RieszChaos.ProofsB RieszChaos.ProofsB.S7 RieszChaos.ProofsB.S11

lemma lintegral_ball_kernel_le_gen {lawN : ℕ → ℝ → Phase → ℝ} {lawD : ℝ → Phase → ℝ}
    {α T : ℝ} {f : ℝ → Phase → ℝ} (hf : GPack α T f lawN lawD)
    {row : ScalesRow} (hrow : IsSignScaleRow row)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T)
    (hα : IsRieszExponent α) (hαd : α ≤ 2 - (row.d : ℝ))
    {Mρ : ℝ} (hMρ0 : 0 ≤ Mρ)
    (hMρ : ∀ x : Pos, ∫ v : Pos, lawD s (x, v) ∂(volume : Measure Pos) ≤ Mρ)
    (x0 ζ : Pos) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    (∫⁻ z : Phase,
      ENNReal.ofReal (Set.indicator {z : Phase | ‖position z - x0‖ ≤ r}
        (fun z => ‖rieszKernel α (position z - ζ)‖) z)
      ∂(oneParticleMeasure (lawD s))) ≤
    ENNReal.ofReal ((10 * Mρ * (1 + spatialShellConstant (row.d : ℝ))) *
      r ^ (1 + (row.d : ℝ))) := by
  classical
  set d : ℝ := (row.d : ℝ) with hd
  have hd0 : 0 ≤ d := by rw [hd]; exact predictionRow_d_nonneg hrow
  have hd1 : d < 1 / 2 := by rw [hd]; exact predictionRow_d_lt_half hrow
  have hαd' : α ≤ 2 - d := by rw [hd]; exact hαd
  set μ : Measure Phase := oneParticleMeasure (lawD s) with hμ
  let A : Set Phase := {z : Phase | ‖position z - x0‖ ≤ r}
  let B : ℕ → Set Phase := fun q => {z : Phase | ‖position z - ζ‖ ≤ (1 / 2 : ℝ) ^ q}
  let c : ℕ → ℝ := fun q => ((1 / 2 : ℝ) ^ (q + 1)) ^ (-(2 - d))
  have hAmeas : MeasurableSet A := by
    have h1 : Measurable (fun z : Phase => ‖position z - x0‖) :=
      (continuous_norm.comp (continuous_fst.sub continuous_const)).measurable
    exact measurableSet_le h1 measurable_const
  have hBmeas : ∀ q : ℕ, MeasurableSet (B q) := by
    intro q
    have h1 : Measurable (fun z : Phase => ‖position z - ζ‖) :=
      (continuous_norm.comp (continuous_fst.sub continuous_const)).measurable
    exact measurableSet_le h1 measurable_const
  have hpoint : ∀ z : Phase,
      A.indicator (fun z => ENNReal.ofReal ‖rieszKernel α (position z - ζ)‖) z ≤
        A.indicator (fun _ => ENNReal.ofReal (1 : ℝ)) z +
          ∑' q : ℕ, (A ∩ B q).indicator (fun _ => ENNReal.ofReal (c q)) z := by
    intro z
    by_cases hz : z ∈ A
    · rw [Set.indicator_of_mem hz, Set.indicator_of_mem hz]
      have key := kernel_shell_pointwise_one (α := α) (d := d) hα.pos hαd' hd1
        (position z - ζ)
      refine key.trans (add_le_add le_rfl (le_of_eq (tsum_congr fun q => ?_)))
      by_cases hq : z ∈ B q
      · have hmem : (position z - ζ) ∈ {y : Pos | ‖y‖ ≤ (1 / 2 : ℝ) ^ q} := hq
        have hmem2 : z ∈ A ∩ B q := ⟨hz, hq⟩
        rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem2]
      · have hnot : (position z - ζ) ∉ {y : Pos | ‖y‖ ≤ (1 / 2 : ℝ) ^ q} := hq
        have hnot2 : z ∉ A ∩ B q := fun h => hq h.2
        rw [Set.indicator_of_notMem hnot, Set.indicator_of_notMem hnot2]
    · rw [Set.indicator_of_notMem hz]
      exact zero_le
  have hstep2 : (∫⁻ z : Phase,
        (A.indicator (fun _ => ENNReal.ofReal (1 : ℝ)) z +
          ∑' q : ℕ, (A ∩ B q).indicator (fun _ => ENNReal.ofReal (c q)) z) ∂μ) =
      (∫⁻ z : Phase, A.indicator (fun _ => ENNReal.ofReal (1 : ℝ)) z ∂μ) +
        ∫⁻ z : Phase, ∑' q : ℕ, (A ∩ B q).indicator (fun _ => ENNReal.ofReal (c q)) z ∂μ :=
    lintegral_add_left (measurable_const.indicator hAmeas) _
  have hstep3 : (∫⁻ z : Phase, A.indicator (fun _ => ENNReal.ofReal (1 : ℝ)) z ∂μ) =
      μ A := by
    rw [lintegral_indicator_const hAmeas (ENNReal.ofReal (1 : ℝ))]
    simp
  have hstep4 : (∫⁻ z : Phase,
        ∑' q : ℕ, (A ∩ B q).indicator (fun _ => ENNReal.ofReal (c q)) z ∂μ) =
      ∑' q : ℕ, ENNReal.ofReal (c q) * μ (A ∩ B q) := by
    rw [lintegral_tsum]
    · apply tsum_congr
      intro q
      exact lintegral_indicator_const (hAmeas.inter (hBmeas q)) (ENNReal.ofReal (c q))
    · intro q
      exact (measurable_const.indicator (hAmeas.inter (hBmeas q))).aemeasurable
  have hball_le : ∀ (center : Pos) {c0 : ℝ}, 0 ≤ c0 →
      μ {z : Phase | ‖position z - center‖ ≤ c0} ≤
        ENNReal.ofReal (10 * Mρ * c0 ^ 3) := by
    intro center c0 hc0
    have hset : {z : Phase | ‖position z - center‖ ≤ c0} =
        {z : Phase | position z ∈ Metric.closedBall center c0} := by
      ext z
      simp [Metric.mem_closedBall, dist_eq_norm]
    rw [hset]
    exact oneParticleMeasure_position_closedBall_le_of_density_gen hf hs center hc0 hMρ0 hMρ
  have hμA : μ A ≤ ENNReal.ofReal (10 * Mρ * r ^ 3) := by
    exact hball_le x0 hr0.le
  have hμAB : ∀ q : ℕ,
      μ (A ∩ B q) ≤
        ENNReal.ofReal (10 * Mρ * min (r ^ 3) (((1 / 2 : ℝ) ^ q) ^ 3)) := by
    intro q
    have hq_nonneg : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ q := pow_nonneg (by norm_num) q
    by_cases hrc : r ≤ (1 / 2 : ℝ) ^ q
    · have hsub : A ∩ B q ⊆ A := Set.inter_subset_left
      have hle := (measure_mono hsub).trans hμA
      have hmin : min (r ^ 3) (((1 / 2 : ℝ) ^ q) ^ 3) = r ^ 3 :=
        min_eq_left (pow_le_pow_left₀ hr0.le hrc 3)
      rwa [hmin]
    · have hcr : (1 / 2 : ℝ) ^ q < r := lt_of_not_ge hrc
      have hsub : A ∩ B q ⊆ B q := Set.inter_subset_right
      have hle := (measure_mono hsub).trans (hball_le ζ hq_nonneg)
      have hmin : min (r ^ 3) (((1 / 2 : ℝ) ^ q) ^ 3) = ((1 / 2 : ℝ) ^ q) ^ 3 :=
        min_eq_right (pow_le_pow_left₀ hq_nonneg hcr.le 3)
      rwa [hmin]
  have hsp_eq : ∀ q : ℕ,
      c q * min (r ^ 3) (((1 / 2 : ℝ) ^ q) ^ 3) = spatialSummand d r r q := by
    intro q
    unfold spatialSummand
    dsimp only [c]
    rw [show r ^ 3 * ((1 / 2 : ℝ) ^ q) ^ 3 / r ^ 3 = ((1 / 2 : ℝ) ^ q) ^ 3 by
      field_simp [hr0.ne']]
    rw [min_self]
  have hc_nn : ∀ q : ℕ, 0 ≤ c q := by
    intro q
    dsimp only [c]
    exact Real.rpow_nonneg (pow_nonneg (by norm_num) (q + 1)) _
  have hterm_le : ∀ q : ℕ,
      ENNReal.ofReal (c q) * μ (A ∩ B q) ≤
        ENNReal.ofReal (10 * Mρ * spatialSummand d r r q) := by
    intro q
    have hmin_nn : 0 ≤ min (r ^ 3) (((1 / 2 : ℝ) ^ q) ^ 3) := by
      apply le_min (pow_nonneg hr0.le 3)
      exact pow_nonneg (pow_nonneg (by norm_num) q) 3
    calc ENNReal.ofReal (c q) * μ (A ∩ B q)
        ≤ ENNReal.ofReal (c q) *
            ENNReal.ofReal (10 * Mρ * min (r ^ 3) (((1 / 2 : ℝ) ^ q) ^ 3)) :=
          mul_le_mul' le_rfl (hμAB q)
      _ = ENNReal.ofReal (c q * (10 * Mρ * min (r ^ 3) (((1 / 2 : ℝ) ^ q) ^ 3))) :=
          (ENNReal.ofReal_mul (hc_nn q)).symm
      _ = ENNReal.ofReal (10 * Mρ * (c q * min (r ^ 3) (((1 / 2 : ℝ) ^ q) ^ 3))) := by
          congr 1
          ring
      _ = ENNReal.ofReal (10 * Mρ * spatialSummand d r r q) := by rw [hsp_eq q]
  have hsum_sp : Summable (fun q : ℕ => spatialSummand d r r q) :=
    summable_spatialSummand hd0 hd1 hr0 hr0
  have hsum_bound :
      (∑' q : ℕ, ENNReal.ofReal (c q) * μ (A ∩ B q)) ≤
        ENNReal.ofReal (10 * Mρ *
          (spatialShellConstant d * (r ^ 3 * r ^ (-(2 - d))))) := by
    calc (∑' q : ℕ, ENNReal.ofReal (c q) * μ (A ∩ B q))
        ≤ ∑' q : ℕ, ENNReal.ofReal (10 * Mρ * spatialSummand d r r q) :=
          ENNReal.tsum_le_tsum hterm_le
      _ = ENNReal.ofReal (∑' q : ℕ, 10 * Mρ * spatialSummand d r r q) :=
          (ENNReal.ofReal_tsum_of_nonneg
            (fun q => mul_nonneg (by positivity) (spatialSummand_nonneg hr0.le hr0 q))
            (hsum_sp.mul_left _)).symm
      _ = ENNReal.ofReal (10 * Mρ * ∑' q : ℕ, spatialSummand d r r q) := by
          rw [tsum_mul_left]
      _ ≤ ENNReal.ofReal (10 * Mρ *
            (spatialShellConstant d * (r ^ 3 * r ^ (-(2 - d))))) := by
          apply ENNReal.ofReal_le_ofReal
          exact mul_le_mul_of_nonneg_left
            (tsum_spatial_shell_le_of_le_u hd0 hd1 hr0 hr0 hr1 le_rfl)
            (by positivity)
  have hr_pow : r ^ 3 * r ^ (-(2 - d)) = r ^ (1 + d) := by
    rw [← Real.rpow_natCast r 3, ← Real.rpow_add hr0]
    congr 1
    ring
  have hCspnn : 0 ≤ spatialShellConstant d := spatialShellConstant_nonneg hd0 hd1
  have h3le : r ^ 3 ≤ r ^ (1 + d) := by
    rw [show r ^ 3 = r ^ (3 : ℝ) from (Real.rpow_natCast r 3).symm]
    apply Real.rpow_le_rpow_of_exponent_ge hr0 hr1.le
    norm_num
    linarith [hd1]
  have hcombine : 10 * Mρ * r ^ 3 +
      10 * Mρ * (spatialShellConstant d * r ^ (1 + d)) ≤
      10 * Mρ * (1 + spatialShellConstant d) * r ^ (1 + d) := by
    have h1 : 10 * Mρ * r ^ 3 ≤ 10 * Mρ * r ^ (1 + d) :=
      mul_le_mul_of_nonneg_left h3le (by positivity)
    have h2 : 10 * Mρ * (spatialShellConstant d * r ^ (1 + d)) =
        10 * Mρ * spatialShellConstant d * r ^ (1 + d) := by ring
    calc 10 * Mρ * r ^ 3 + 10 * Mρ * (spatialShellConstant d * r ^ (1 + d))
        ≤ 10 * Mρ * r ^ (1 + d) + 10 * Mρ * spatialShellConstant d * r ^ (1 + d) := by
          rw [h2]
          exact add_le_add h1 le_rfl
      _ = 10 * Mρ * (1 + spatialShellConstant d) * r ^ (1 + d) := by ring
  have hmain : (∫⁻ z : Phase,
        A.indicator (fun z => ENNReal.ofReal ‖rieszKernel α (position z - ζ)‖) z ∂μ) ≤
      ENNReal.ofReal (10 * Mρ * r ^ 3) +
        ENNReal.ofReal (10 * Mρ *
          (spatialShellConstant d * (r ^ 3 * r ^ (-(2 - d))))) := by
    calc (∫⁻ z : Phase,
          A.indicator (fun z => ENNReal.ofReal ‖rieszKernel α (position z - ζ)‖) z ∂μ)
        ≤ ∫⁻ z : Phase,
            (A.indicator (fun _ => ENNReal.ofReal (1 : ℝ)) z +
              ∑' q : ℕ, (A ∩ B q).indicator (fun _ => ENNReal.ofReal (c q)) z) ∂μ :=
          lintegral_mono hpoint
      _ = μ A + ∑' q : ℕ, ENNReal.ofReal (c q) * μ (A ∩ B q) := by
          rw [hstep2, hstep3, hstep4]
      _ ≤ ENNReal.ofReal (10 * Mρ * r ^ 3) +
            ENNReal.ofReal (10 * Mρ *
              (spatialShellConstant d * (r ^ 3 * r ^ (-(2 - d))))) :=
          add_le_add hμA hsum_bound
  have hLHS_eq : (∫⁻ z : Phase,
        ENNReal.ofReal (Set.indicator {z : Phase | ‖position z - x0‖ ≤ r}
          (fun z => ‖rieszKernel α (position z - ζ)‖) z) ∂(oneParticleMeasure (lawD s))) =
      ∫⁻ z : Phase,
        A.indicator (fun z => ENNReal.ofReal ‖rieszKernel α (position z - ζ)‖) z ∂μ := by
    rw [show μ = oneParticleMeasure (lawD s) from rfl]
    apply lintegral_congr
    intro z
    by_cases hz : z ∈ A
    · have hz' : z ∈ {z : Phase | ‖position z - x0‖ ≤ r} := hz
      rw [Set.indicator_of_mem hz', Set.indicator_of_mem hz]
    · have hz' : z ∉ {z : Phase | ‖position z - x0‖ ≤ r} := hz
      rw [Set.indicator_of_notMem hz', Set.indicator_of_notMem hz, ENNReal.ofReal_zero]
  rw [hLHS_eq]
  refine hmain.trans ?_
  have hnn1 : 0 ≤ 10 * Mρ * r ^ 3 := by positivity
  have hnn2 : 0 ≤ 10 * Mρ * (spatialShellConstant d * (r ^ 3 * r ^ (-(2 - d)))) := by
    have hr3 : 0 ≤ r ^ 3 := pow_nonneg hr0.le 3
    have hrp : 0 ≤ r ^ (-(2 - d)) := Real.rpow_nonneg hr0.le _
    positivity
  rw [← ENNReal.ofReal_add hnn1 hnn2]
  apply ENNReal.ofReal_le_ofReal
  rw [hr_pow]
  exact hcombine
end RieszChaos.ProofsB.S11.Adapters
