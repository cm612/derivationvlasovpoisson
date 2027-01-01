module

public import VPFPChaos.Tracking.A2.WeakBadEstimate

/-!
# A2: the bad-part `L¹` estimate summed over the maximal good cubes

Combining the single-cube tail estimate with linearity of `DK_a *` on `L¹` and the
disjointness of the maximal good cubes gives
`∫_{Eᶜ} ‖DK_a * b_N‖ ≤ 2 C_T ∫_U ‖Q‖` in `lintegral` form.
-/

@[expose] public section

noncomputable section

namespace VPFPChaos.Tracking.A2

open CoulombCutoff MeasureTheory Set Metric Filter
open scoped NNReal ENNReal Topology Pointwise
open VPFPChaos.Tracking.Interface

/-- The total bad field of the finite dyadic decomposition. -/
noncomputable def trkA2_badSum (N M : ℕ) (lam : ℝ) (Q : Pos → Pos) (z : Pos) : Pos :=
  ∑ c ∈ trkA2_maxGoodFinset (N := N) M lam Q, trkA2_bField M lam Q c z

/-- The bad-part `L¹` estimate summed over the maximal good cubes. -/
lemma trkA2_badSum_lintegral_le {φ : Pos → ℝ} (hφ : trkA2_Mollifier φ) {a : ℝ} (ha : 0 < a)
    {M N : ℕ} (hM : 0 < M) {lam : ℝ} {Q : Pos → Pos} (hQm : Measurable Q)
    (hQint : Integrable Q (volume : Measure Pos)) {CT : ℝ}
    (htail_int : ∀ (c : trkA2_Cube N) (z : Pos), z ∈ c.set M →
      IntegrableOn (fun y : Pos =>
        ‖trkA2_DKernelCLM φ a (y - z) -
          trkA2_DKernelCLM φ a (y - trkA2_cubeCorner M c)‖)
        (closedBall (trkA2_cubeCorner M c) (64 * trkA2_cubeSide M c.level))ᶜ
        (volume : Measure Pos))
    (htail_bound : ∀ (c : trkA2_Cube N) (z : Pos), z ∈ c.set M →
      (∫ y in (closedBall (trkA2_cubeCorner M c)
          (64 * trkA2_cubeSide M c.level))ᶜ,
        ‖trkA2_DKernelCLM φ a (y - z) -
          trkA2_DKernelCLM φ a (y - trkA2_cubeCorner M c)‖ ∂(volume : Measure Pos)) ≤ CT) :
    ∫⁻ y in (trkA2_badDilation N M lam Q)ᶜ,
        ENNReal.ofReal ‖trkA2_DKQ φ a (trkA2_badSum N M lam Q) y‖
      ≤ ENNReal.ofReal (2 * CT) *
          ∫⁻ z in trkA2_goodUnion N M lam Q, ENNReal.ofReal ‖Q z‖ := by
  classical
  set S := trkA2_maxGoodFinset (N := N) M lam Q with hS
  set U := trkA2_goodUnion N M lam Q with hUdef
  set E := trkA2_badDilation N M lam Q with hEdef
  -- linearity of `DK_a *` on the finite sum of bad fields
  have hsum_eq : ∀ y : Pos,
      trkA2_DKQ φ a (trkA2_badSum N M lam Q) y =
        ∑ c ∈ S, trkA2_DKQ φ a (trkA2_bField M lam Q c) y := by
    intro y
    unfold trkA2_badSum
    exact trkA2_DKQ_finset_sum_L1 hφ ha S (fun c => trkA2_bField M lam Q c)
      (fun c _ => trkA2_bField_measurable hQm c)
      (fun c _ => trkA2_bField_integrable_of_integrable hM hQm hQint c) y
  -- pointwise subadditivity in `ENNReal`
  have hpt : ∀ y : Pos,
      ENNReal.ofReal ‖trkA2_DKQ φ a (trkA2_badSum N M lam Q) y‖ ≤
        ∑ c ∈ S, ENNReal.ofReal ‖trkA2_DKQ φ a (trkA2_bField M lam Q c) y‖ := by
    intro y
    rw [hsum_eq y]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun c _ => norm_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (norm_sum_le _ _)
  -- measurability of the individual bad parts
  have hmeas_each : ∀ c ∈ S,
      Measurable (fun y : Pos =>
        ENNReal.ofReal ‖trkA2_DKQ φ a (trkA2_bField M lam Q c) y‖) := by
    intro c _
    have hcont : Continuous (trkA2_DKQ φ a (trkA2_bField M lam Q c)) :=
      trkA2_DKQ_continuous_L1 hφ ha (trkA2_bField_measurable hQm c)
        (trkA2_bField_integrable_of_integrable hM hQm hQint c)
    exact ENNReal.measurable_ofReal.comp hcont.norm.measurable
  -- apply the single-cube tail estimate to each cube
  have hsingle : ∀ c ∈ S,
      ∫⁻ y in Eᶜ, ENNReal.ofReal ‖trkA2_DKQ φ a (trkA2_bField M lam Q c) y‖
        ≤ ENNReal.ofReal CT *
            ∫⁻ z in c.set M, ENNReal.ofReal ‖trkA2_bField M lam Q c z‖ := by
    intro c hc
    have hball : Eᶜ ⊆ (closedBall (trkA2_cubeCorner M c)
        (64 * trkA2_cubeSide M c.level))ᶜ := by
      intro y hy hmem
      apply hy
      rw [hEdef]
      unfold trkA2_badDilation
      exact Set.mem_iUnion₂.mpr ⟨c, by rw [← hS]; exact hc, hmem⟩
    have hmono : (∫⁻ y in Eᶜ,
          ENNReal.ofReal ‖trkA2_DKQ φ a (trkA2_bField M lam Q c) y‖) ≤
        ∫⁻ y in (closedBall (trkA2_cubeCorner M c)
          (64 * trkA2_cubeSide M c.level))ᶜ,
          ENNReal.ofReal ‖trkA2_DKQ φ a (trkA2_bField M lam Q c) y‖ :=
      lintegral_mono_set hball
    refine hmono.trans ?_
    exact trkA2_bField_lintegral_tail_le hφ ha hM hQm hQint c
      (fun z hz => htail_int c z hz) (fun z hz => htail_bound c z hz)
  -- bound each `∫⁻ ‖b_c‖` by twice the local integral of `Q`
  have hb_le : ∀ c ∈ S,
      (∫⁻ z in c.set M, ENNReal.ofReal ‖trkA2_bField M lam Q c z‖) ≤
        ENNReal.ofReal 2 * ∫⁻ z in c.set M, ENNReal.ofReal ‖Q z‖ := by
    intro c _
    have hb_int : Integrable (trkA2_bField M lam Q c) (volume : Measure Pos) :=
      trkA2_bField_integrable_of_integrable hM hQm hQint c
    have hconv_b : (∫⁻ z in c.set M, ENNReal.ofReal ‖trkA2_bField M lam Q c z‖) =
        ENNReal.ofReal (∫ z in c.set M, ‖trkA2_bField M lam Q c z‖) :=
      (ofReal_integral_eq_lintegral_ofReal hb_int.norm.integrableOn
        (Filter.Eventually.of_forall fun z => norm_nonneg _)).symm
    have hconv_q : (∫⁻ z in c.set M, ENNReal.ofReal ‖Q z‖) =
        ENNReal.ofReal (∫ z in c.set M, ‖Q z‖) :=
      (ofReal_integral_eq_lintegral_ofReal hQint.norm.integrableOn
        (Filter.Eventually.of_forall fun z => norm_nonneg _)).symm
    rw [hconv_b, hconv_q]
    have hbf := trkA2_bField_integral_norm_le (lam := lam) hM hQm hQint c
    have hof : ENNReal.ofReal (∫ z in c.set M, ‖trkA2_bField M lam Q c z‖) ≤
        ENNReal.ofReal (2 * ∫ z in c.set M, ‖Q z‖) :=
      ENNReal.ofReal_le_ofReal hbf
    refine hof.trans ?_
    rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat]
  -- sum the single-cube bounds
  have hpair : Set.PairwiseDisjoint (↑S : Set (trkA2_Cube N)) (fun c => c.set M) :=
    trkA2_maxGood_pairwiseDisjoint hM N lam Q
  have hmeas : ∀ c ∈ S, MeasurableSet (c.set M) := fun c _ => trkA2_Cube_measurable M c
  have hsumU : (∑ c ∈ S, ∫⁻ z in c.set M, ENNReal.ofReal ‖Q z‖) =
      ∫⁻ z in U, ENNReal.ofReal ‖Q z‖ := by
    rw [hUdef]
    exact (lintegral_biUnion_finset hpair hmeas (fun z => ENNReal.ofReal ‖Q z‖)).symm
  calc ∫⁻ y in Eᶜ, ENNReal.ofReal ‖trkA2_DKQ φ a (trkA2_badSum N M lam Q) y‖
      ≤ ∫⁻ y in Eᶜ, ∑ c ∈ S,
          ENNReal.ofReal ‖trkA2_DKQ φ a (trkA2_bField M lam Q c) y‖ :=
        lintegral_mono hpt
    _ = ∑ c ∈ S, ∫⁻ y in Eᶜ,
          ENNReal.ofReal ‖trkA2_DKQ φ a (trkA2_bField M lam Q c) y‖ := by
        exact lintegral_finsetSum S (fun c hc => hmeas_each c hc)
    _ ≤ ∑ c ∈ S, ENNReal.ofReal CT *
          ∫⁻ z in c.set M, ENNReal.ofReal ‖trkA2_bField M lam Q c z‖ :=
        Finset.sum_le_sum fun c hc => hsingle c hc
    _ ≤ ∑ c ∈ S, ENNReal.ofReal CT *
          (ENNReal.ofReal 2 * ∫⁻ z in c.set M, ENNReal.ofReal ‖Q z‖) :=
        Finset.sum_le_sum fun c hc =>
          mul_le_mul_of_nonneg_left (hb_le c hc) (by positivity)
    _ = ENNReal.ofReal CT * (ENNReal.ofReal 2 *
          ∑ c ∈ S, ∫⁻ z in c.set M, ENNReal.ofReal ‖Q z‖) := by
        rw [← Finset.mul_sum, ← Finset.mul_sum]
    _ = ENNReal.ofReal CT * (ENNReal.ofReal 2 *
          ∫⁻ z in U, ENNReal.ofReal ‖Q z‖) := by rw [hsumU]
    _ = ENNReal.ofReal (2 * CT) *
          ∫⁻ z in U, ENNReal.ofReal ‖Q z‖ := by
        rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat]
        ring

end VPFPChaos.Tracking.A2
