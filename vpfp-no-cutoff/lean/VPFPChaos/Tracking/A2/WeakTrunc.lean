module

public import VPFPChaos.Tracking.A2.WeakBounded

/-!
# A2: truncation of measurable fields and `L¹`-continuity of `DK_a *`

For the passage from bounded box-supported fields to all measurable fields we truncate
in space and height, prove `L¹` convergence of the truncations, and show that `DK_a *`
commutes with pointwise limits along an `L¹`-convergent sequence.
-/

@[expose] public section

noncomputable section

namespace VPFPChaos.Tracking.A2

open CoulombCutoff MeasureTheory Set Metric Filter
open scoped NNReal ENNReal Topology Pointwise
open VPFPChaos.Tracking.Interface

/-- Coordinate bound for the Euclidean norm on `ℝ³`. -/
lemma trkA2_abs_coord_le_norm (z : Pos) (i : Fin 3) : |z i| ≤ ‖z‖ := by
  have hnorm : ‖z‖ = Real.sqrt (∑ j : Fin 3, ‖z j‖ ^ 2) := PiLp.norm_eq_of_L2 z
  have hle : ‖z i‖ ^ 2 ≤ ∑ j : Fin 3, ‖z j‖ ^ 2 :=
    Finset.single_le_sum (f := fun j : Fin 3 => ‖z j‖ ^ 2)
      (fun j _ => sq_nonneg _) (Finset.mem_univ i)
  have hsqrt : ‖z i‖ ≤ Real.sqrt (∑ j : Fin 3, ‖z j‖ ^ 2) := by
    rw [← Real.sqrt_sq (norm_nonneg (z i))]
    exact Real.sqrt_le_sqrt hle
  rw [hnorm]
  simpa [Real.norm_eq_abs] using hsqrt

/-- The truncation of a field to the ball of radius `n` and height `n`. -/
noncomputable def trkA2_truncField (n : ℕ) (Q : Pos → Pos) : Pos → Pos :=
  {z : Pos | ‖z‖ ≤ (n : ℝ) ∧ ‖Q z‖ ≤ (n : ℝ)}.indicator Q

/-- Measurability of the truncation. -/
lemma trkA2_truncField_measurable {Q : Pos → Pos} (hQm : Measurable Q) (n : ℕ) :
    Measurable (trkA2_truncField n Q) := by
  unfold trkA2_truncField
  have hs : MeasurableSet {z : Pos | ‖z‖ ≤ (n : ℝ) ∧ ‖Q z‖ ≤ (n : ℝ)} :=
    (measurableSet_le continuous_norm.measurable measurable_const).inter
      (measurableSet_le (hQm.norm) measurable_const)
  exact hQm.indicator hs

/-- The truncation is bounded by `n`. -/
lemma trkA2_truncField_norm_le (n : ℕ) (Q : Pos → Pos) (z : Pos) :
    ‖trkA2_truncField n Q z‖ ≤ (n : ℝ) := by
  unfold trkA2_truncField
  by_cases hz : z ∈ {z : Pos | ‖z‖ ≤ (n : ℝ) ∧ ‖Q z‖ ≤ (n : ℝ)}
  · rw [Set.indicator_of_mem hz]
    exact hz.2
  · rw [Set.indicator_of_notMem hz, norm_zero]
    exact Nat.cast_nonneg n

/-- The truncation vanishes outside the box `[-n-1, n+1)^3`. -/
lemma trkA2_truncField_eq_zero_of_notMem_box (n : ℕ) (Q : Pos → Pos) {z : Pos}
    (hz : z ∉ trkA2_box (n + 1)) : trkA2_truncField n Q z = 0 := by
  unfold trkA2_truncField
  have hnotmem : z ∉ {z : Pos | ‖z‖ ≤ (n : ℝ) ∧ ‖Q z‖ ≤ (n : ℝ)} := by
    intro hmem
    apply hz
    intro i
    have hcoord := trkA2_abs_coord_le_norm z i
    have hle : ‖z‖ ≤ (n : ℝ) := hmem.1
    have hMi : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
    constructor
    · have : -((n : ℝ) + 1) ≤ z i := by
        have h1 : -(‖z‖) ≤ z i := by
          have := neg_abs_le (z i)
          linarith [abs_le.mp hcoord |>.1]
        linarith [abs_le.mp hcoord |>.1]
      have h2 : -(((n + 1 : ℕ) : ℝ)) ≤ z i := by
        rw [hMi]; linarith
      exact h2
    · have h1 : z i ≤ ‖z‖ := (abs_le.mp hcoord).2
      have : z i < (n : ℝ) + 1 := by linarith
      rw [hMi]
      exact this
  rw [Set.indicator_of_notMem hnotmem]

/-- The truncation error is pointwise dominated by `‖Q‖`. -/
lemma trkA2_truncField_norm_sub_le (n : ℕ) (Q : Pos → Pos) (z : Pos) :
    ‖trkA2_truncField n Q z - Q z‖ ≤ ‖Q z‖ := by
  unfold trkA2_truncField
  by_cases hz : z ∈ {z : Pos | ‖z‖ ≤ (n : ℝ) ∧ ‖Q z‖ ≤ (n : ℝ)}
  · rw [Set.indicator_of_mem hz, sub_self, norm_zero]
    exact norm_nonneg _
  · rw [Set.indicator_of_notMem hz, zero_sub, norm_neg]

/-- The truncation does not increase the pointwise norm. -/
lemma trkA2_truncField_norm_le_norm (n : ℕ) (Q : Pos → Pos) (z : Pos) :
    ‖trkA2_truncField n Q z‖ ≤ ‖Q z‖ := by
  unfold trkA2_truncField
  by_cases hz : z ∈ {z : Pos | ‖z‖ ≤ (n : ℝ) ∧ ‖Q z‖ ≤ (n : ℝ)}
  · rw [Set.indicator_of_mem hz]
  · rw [Set.indicator_of_notMem hz, norm_zero]
    exact norm_nonneg _

/-- The truncation equals `Q` eventually at each point. -/
lemma trkA2_truncField_eventually_eq (n : ℕ) (Q : Pos → Pos) (z : Pos) :
    ∀ᶠ m : ℕ in atTop, trkA2_truncField m Q z = Q z := by
  obtain ⟨N, hN⟩ := exists_nat_ge (max ‖z‖ ‖Q z‖)
  refine Filter.eventually_atTop.mpr ⟨N, fun m hm => ?_⟩
  have hmz : ‖z‖ ≤ (m : ℝ) := le_trans (le_max_left _ _) (hN.trans (Nat.cast_le.mpr hm))
  have hmQ : ‖Q z‖ ≤ (m : ℝ) := le_trans (le_max_right _ _) (hN.trans (Nat.cast_le.mpr hm))
  unfold trkA2_truncField
  exact Set.indicator_of_mem (by exact ⟨hmz, hmQ⟩) Q

/-- Integrability of the truncation. -/
lemma trkA2_truncField_integrable {Q : Pos → Pos} (hQm : Measurable Q)
    (hQint : Integrable Q (volume : Measure Pos)) (n : ℕ) :
    Integrable (trkA2_truncField n Q) (volume : Measure Pos) := by
  unfold trkA2_truncField
  have hs : MeasurableSet {z : Pos | ‖z‖ ≤ (n : ℝ) ∧ ‖Q z‖ ≤ (n : ℝ)} :=
    (measurableSet_le continuous_norm.measurable measurable_const).inter
      (measurableSet_le (hQm.norm) measurable_const)
  exact hQint.indicator hs

/-- `L¹` convergence of the truncations. -/
lemma trkA2_truncField_tendsto_L1 {Q : Pos → Pos} (hQm : Measurable Q)
    (hQint : Integrable Q (volume : Measure Pos)) :
    Tendsto (fun n : ℕ => ∫ z : Pos, ‖trkA2_truncField n Q z - Q z‖)
      atTop (𝓝 0) := by
  have hmeas : ∀ n : ℕ, AEStronglyMeasurable
      (fun z : Pos => ‖trkA2_truncField n Q z - Q z‖) (volume : Measure Pos) := by
    intro n
    exact (((trkA2_truncField_measurable hQm n).sub hQm).norm).aestronglyMeasurable
  have hbound : ∀ n : ℕ, ∀ᵐ z ∂(volume : Measure Pos),
      ‖‖trkA2_truncField n Q z - Q z‖‖ ≤ ‖Q z‖ := by
    intro n
    refine Filter.Eventually.of_forall fun z => ?_
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    exact trkA2_truncField_norm_sub_le n Q z
  have hlim : ∀ᵐ z ∂(volume : Measure Pos),
      Tendsto (fun n : ℕ => ‖trkA2_truncField n Q z - Q z‖) atTop (𝓝 0) := by
    refine Filter.Eventually.of_forall fun z => ?_
    have heq := trkA2_truncField_eventually_eq 0 Q z
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [heq] with n hn
    rw [hn, sub_self, norm_zero]
  have htend := tendsto_integral_of_dominated_convergence
    (μ := (volume : Measure Pos)) (F := fun n z => ‖trkA2_truncField n Q z - Q z‖)
    (f := fun _ => (0 : ℝ)) (bound := fun z => ‖Q z‖) hmeas hQint.norm hbound hlim
  simpa using htend

/-- `DK_a *` is pointwise continuous along an `L¹`-convergent sequence. -/
lemma trkA2_DKQ_tendsto_of_L1 {φ : Pos → ℝ} (hφ : trkA2_Mollifier φ) {a : ℝ} (ha : 0 < a)
    {Q : Pos → Pos} (hQm : Measurable Q) (hQint : Integrable Q (volume : Measure Pos))
    {Qn : ℕ → Pos → Pos} (hQnm : ∀ n : ℕ, Measurable (Qn n))
    (hQnint : ∀ n : ℕ, Integrable (Qn n) (volume : Measure Pos))
    (hL1 : Tendsto (fun n : ℕ => ∫ z : Pos, ‖Qn n z - Q z‖) atTop (𝓝 0))
    (y : Pos) :
    Tendsto (fun n : ℕ => trkA2_DKQ φ a (Qn n) y) atTop (𝓝 (trkA2_DKQ φ a Q y)) := by
  obtain ⟨Ck, hCk0, hCk⟩ := trkA2_DKernelCLM_bound_global hφ ha
  have hconv : Tendsto (fun n : ℕ => ∫ z : Pos, ‖Qn n z - Q z‖) atTop (𝓝 0) := hL1
  have hupper : Tendsto (fun n : ℕ => Ck * ∫ z : Pos, ‖Qn n z - Q z‖) atTop (𝓝 0) := by
    simpa using hconv.const_mul Ck
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper ?_ ?_
  · intro n
    exact norm_nonneg _
  · intro n
    -- difference of the two `DKQ` values as an integral of `Qn n - Q`
    have hgm : Measurable (fun z : Pos => Qn n z - Q z) := (hQnm n).sub hQm
    have hgint : Integrable (fun z : Pos => Qn n z - Q z) (volume : Measure Pos) :=
      (hQnint n).sub hQint
    have hInt1 : Integrable (fun z : Pos => trkA2_DKernelCLM φ a (y - z) (Qn n z))
        (volume : Measure Pos) :=
      trkA2_DKQ_integrand_integrable_L1 hφ ha (hQnm n) (hQnint n) y
    have hInt2 : Integrable (fun z : Pos => trkA2_DKernelCLM φ a (y - z) (Q z))
        (volume : Measure Pos) :=
      trkA2_DKQ_integrand_integrable_L1 hφ ha hQm hQint y
    have hIntg : Integrable (fun z : Pos =>
        trkA2_DKernelCLM φ a (y - z) ((fun z => Qn n z - Q z) z))
        (volume : Measure Pos) :=
      trkA2_DKQ_integrand_integrable_L1 hφ ha hgm hgint y
    have hdiff : trkA2_DKQ φ a (Qn n) y - trkA2_DKQ φ a Q y =
        ∫ z : Pos, trkA2_DKernelCLM φ a (y - z) (Qn n z - Q z) := by
      rw [trkA2_DKQ_eq_integral_CLM φ ha hφ (Q := Qn n) y,
        trkA2_DKQ_eq_integral_CLM φ ha hφ (Q := Q) y,
        ← integral_sub hInt1 hInt2]
      refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
      exact (map_sub _ _ _).symm
    dsimp only
    rw [hdiff]
    refine (norm_integral_le_integral_norm _).trans ?_
    have hmono : (∫ z : Pos, ‖trkA2_DKernelCLM φ a (y - z) (Qn n z - Q z)‖)
        ≤ ∫ z : Pos, Ck * ‖Qn n z - Q z‖ := by
      refine integral_mono hIntg.norm (hgint.norm.const_mul Ck) fun z => ?_
      calc ‖trkA2_DKernelCLM φ a (y - z) (Qn n z - Q z)‖
          ≤ ‖trkA2_DKernelCLM φ a (y - z)‖ * ‖Qn n z - Q z‖ :=
            (trkA2_DKernelCLM φ a (y - z)).le_opNorm _
        _ ≤ Ck * ‖Qn n z - Q z‖ :=
            mul_le_mul_of_nonneg_right (hCk (y - z)) (norm_nonneg _)
    rw [integral_const_mul] at hmono
    exact hmono

end VPFPChaos.Tracking.A2
