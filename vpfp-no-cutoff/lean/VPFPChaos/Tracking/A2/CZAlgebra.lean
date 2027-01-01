module

public import VPFPChaos.Tracking.A2.CZFields

/-!
# A2: algebra of the Calderón–Zygmund decomposition fields

We define the union `U_N` of the maximal good cubes, prove the identities for the good
field `g` and the mean-zero bad fields `b_c`, and record boundedness, support and
measurability.
-/

@[expose] public section

noncomputable section

namespace VPFPChaos.Tracking.A2

open CoulombCutoff MeasureTheory Set Metric Filter
open scoped NNReal ENNReal Topology Pointwise
open VPFPChaos.Tracking.Interface

/-- The outer box is measurable. -/
lemma trkA2_box_measurable (M : ℕ) : MeasurableSet (trkA2_box M) := by
  let k0 : Fin 3 → Fin 1 := fun _ => 0
  have hbox : trkA2_box M = trkA2_dyadicCube M 0 k0 := (trkA2_dyadicCube_zero M k0).symm
  rw [hbox]
  exact trkA2_dyadicCube_measurable M 0 k0

/-- The union of the maximal good cubes at levels `0, …, N`. -/
noncomputable def trkA2_goodUnion (N M : ℕ) (lam : ℝ) (Q : Pos → Pos) : Set Pos :=
  ⋃ c ∈ trkA2_maxGoodFinset (N := N) M lam Q, c.set M

/-- Good cubes at level `n ≤ N` regarded as cubes of type `trkA2_Cube N`. -/
def trkA2_Cube.ofLevel {N n : ℕ} (hn : n ≤ N) (k : Fin 3 → Fin (2 ^ n)) :
    trkA2_Cube N :=
  ⟨⟨n, Nat.lt_succ_of_le hn⟩, k⟩

/-- The set of `trkA2_Cube.ofLevel` is the corresponding dyadic cube. -/
lemma trkA2_Cube.ofLevel_set {N n : ℕ} (hn : n ≤ N) (k : Fin 3 → Fin (2 ^ n)) (M : ℕ) :
    (trkA2_Cube.ofLevel hn k).set M = trkA2_dyadicCube M n k := rfl

/-- A good level-`n` cube is good as a cube of type `trkA2_Cube N` when `n ≤ N`. -/
lemma trkA2_Cube.ofLevel_good {M N n : ℕ} (hn : n ≤ N) {lam : ℝ} {Q : Pos → Pos}
    {k : Fin 3 → Fin (2 ^ n)} (hk : trkA2_Good M lam Q n k) :
    trkA2_CubeGood M lam Q (trkA2_Cube.ofLevel hn k) := hk

/-- Measurability of the union of maximal good cubes. -/
lemma trkA2_goodUnion_measurable (N M : ℕ) (lam : ℝ) (Q : Pos → Pos) :
    MeasurableSet (trkA2_goodUnion N M lam Q) := by
  unfold trkA2_goodUnion
  exact Finset.measurableSet_biUnion _ fun c _ => trkA2_Cube_measurable M c

/-- Maximal good cubes are disjoint as a finset family. -/
lemma trkA2_maxGood_pairwiseDisjoint {M : ℕ} (hM : 0 < M) (N : ℕ) (lam : ℝ) (Q : Pos → Pos) :
    Set.PairwiseDisjoint (↑(trkA2_maxGoodFinset (N := N) M lam Q) : Set (trkA2_Cube N))
      (fun c : trkA2_Cube N => c.set M) := by
  classical
  intro c hc d hd hne
  exact trkA2_maxGood_disjoint hM (trkA2_mem_maxGoodFinset.mp hc)
    (trkA2_mem_maxGoodFinset.mp hd) hne

/-- The sum of bad fields reduces to the unique cube containing the point. -/
lemma trkA2_bSum_eq_of_mem {M N : ℕ} (hM : 0 < M) {lam : ℝ} {Q : Pos → Pos}
    {c : trkA2_Cube N} (hc : c ∈ trkA2_maxGoodFinset (N := N) M lam Q)
    {z : Pos} (hz : z ∈ c.set M) :
    (∑ d ∈ trkA2_maxGoodFinset (N := N) M lam Q, trkA2_bField M lam Q d z) =
      trkA2_bField M lam Q c z := by
  classical
  refine Finset.sum_eq_single c ?_ ?_
  · intro d hd hne
    have hmaxd := trkA2_mem_maxGoodFinset.mp hd
    have hmaxc := trkA2_mem_maxGoodFinset.mp hc
    have hdisj : Disjoint (c.set M) (d.set M) :=
      trkA2_maxGood_disjoint hM hmaxc hmaxd (Ne.symm hne)
    have hzd : z ∉ d.set M := fun h => (Set.disjoint_left.mp hdisj hz) h
    exact trkA2_bField_eq_zero_of_notMem hzd
  · intro hnot
    exact (hnot hc).elim

/-- On a maximal good cube, the good field equals the average of `Q`. -/
lemma trkA2_gField_eq_cubeAvg_of_mem {M N : ℕ} (hM : 0 < M) {lam : ℝ} {Q : Pos → Pos}
    {c : trkA2_Cube N} (hc : c ∈ trkA2_maxGoodFinset (N := N) M lam Q)
    {z : Pos} (hz : z ∈ c.set M) :
    trkA2_gField (N := N) M lam Q z = trkA2_cubeAvg M Q c := by
  unfold trkA2_gField
  rw [trkA2_bSum_eq_of_mem hM hc hz, trkA2_bField_eq_of_mem hz]
  abel

/-- Outside the union of maximal good cubes, `g` equals `Q`. -/
lemma trkA2_gField_eq_Q_of_notMem {M N : ℕ} {lam : ℝ} {Q : Pos → Pos}
    {z : Pos} (hz : z ∉ trkA2_goodUnion N M lam Q) :
    trkA2_gField (N := N) M lam Q z = Q z := by
  unfold trkA2_gField trkA2_goodUnion at *
  have hsum : (∑ c ∈ trkA2_maxGoodFinset (N := N) M lam Q, trkA2_bField M lam Q c z) = 0 := by
    refine Finset.sum_eq_zero fun c hc => ?_
    have hzc : z ∉ c.set M := fun hmem => hz (Set.mem_iUnion₂.mpr ⟨c, hc, hmem⟩)
    exact trkA2_bField_eq_zero_of_notMem hzc
  rw [hsum, sub_zero]

/-- Outside the outer box, `g` vanishes. -/
lemma trkA2_gField_eq_zero_of_notMem_box {M N : ℕ} (hM : 0 < M) {lam : ℝ} {Q : Pos → Pos}
    (hQbox : ∀ z : Pos, z ∉ trkA2_box M → Q z = 0) {z : Pos} (hz : z ∉ trkA2_box M) :
    trkA2_gField (N := N) M lam Q z = 0 := by
  unfold trkA2_gField
  have hsum : (∑ c ∈ trkA2_maxGoodFinset (N := N) M lam Q, trkA2_bField M lam Q c z) = 0 := by
    refine Finset.sum_eq_zero fun c hc => ?_
    have hzc : z ∉ c.set M := fun hmem => hz (trkA2_Cube_subset_box hM c hmem)
    exact trkA2_bField_eq_zero_of_notMem hzc
  rw [hsum, sub_zero, hQbox z hz]

/-- Measurability of the good field. -/
lemma trkA2_gField_measurable {M N : ℕ} {lam : ℝ} {Q : Pos → Pos} (hQm : Measurable Q) :
    Measurable (trkA2_gField (N := N) M lam Q) := by
  unfold trkA2_gField
  refine hQm.sub ?_
  refine Finset.measurable_sum _ fun c _ => ?_
  exact trkA2_bField_measurable hQm c

/-- On the union of maximal good cubes, `‖g‖ ≤ 8 λ`. -/
lemma trkA2_gField_norm_le_eight_on_U {M N : ℕ} (hM : 0 < M) {lam : ℝ} {Q : Pos → Pos}
    (hQint : Integrable Q (volume : Measure Pos))
    (hTop : (∫ y in trkA2_box M, ‖Q y‖) ≤ lam * (2 * (M : ℝ)) ^ 3)
    {z : Pos} (hz : z ∈ trkA2_goodUnion N M lam Q) :
    ‖trkA2_gField (N := N) M lam Q z‖ ≤ 8 * lam := by
  have hmem := Set.mem_iUnion₂.mp hz
  obtain ⟨c, hc, hzc⟩ := hmem
  rw [trkA2_gField_eq_cubeAvg_of_mem hM hc hzc]
  exact trkA2_cubeAvg_norm_le_eight hM hQint hTop (trkA2_mem_maxGoodFinset.mp hc)

/-- Global bound for the good field. -/
lemma trkA2_gField_norm_le {M N : ℕ} (hM : 0 < M) {lam : ℝ} (hlam : 0 < lam) {Q : Pos → Pos}
    {B : ℝ} (hQbdd : ∀ z : Pos, ‖Q z‖ ≤ B)
    (hQint : Integrable Q (volume : Measure Pos))
    (hQbox : ∀ z : Pos, z ∉ trkA2_box M → Q z = 0)
    (hTop : (∫ y in trkA2_box M, ‖Q y‖) ≤ lam * (2 * (M : ℝ)) ^ 3) (z : Pos) :
    ‖trkA2_gField (N := N) M lam Q z‖ ≤ max B (8 * lam) := by
  classical
  by_cases hzbox : z ∈ trkA2_box M
  · by_cases hzU : z ∈ trkA2_goodUnion N M lam Q
    · exact (trkA2_gField_norm_le_eight_on_U hM hQint hTop hzU).trans (le_max_right _ _)
    · rw [trkA2_gField_eq_Q_of_notMem hzU]
      exact (hQbdd z).trans (le_max_left _ _)
  · rw [trkA2_gField_eq_zero_of_notMem_box hM hQbox hzbox, norm_zero]
    have hB0 : 0 ≤ B := (norm_nonneg (Q 0)).trans (hQbdd 0)
    exact le_trans hB0 (le_max_left _ _)

/-- The outer box has finite measure. -/
lemma trkA2_box_volume_ne_top {M : ℕ} (hM : 0 < M) : (volume (trkA2_box M)) ≠ ⊤ := by
  intro htop
  have h := trkA2_box_volume_toReal hM
  rw [htop] at h
  have hpos : 0 < (2 * (M : ℝ)) ^ 3 := by positivity
  simp at h
  linarith

/-- Integrability of the good field `g`. -/
lemma trkA2_gField_integrable {M N : ℕ} (hM : 0 < M) {lam : ℝ} (hlam : 0 < lam)
    {Q : Pos → Pos} {B : ℝ} (hQm : Measurable Q) (hQbdd : ∀ z : Pos, ‖Q z‖ ≤ B)
    (hQint : Integrable Q (volume : Measure Pos))
    (hQbox : ∀ z : Pos, z ∉ trkA2_box M → Q z = 0)
    (hTop : (∫ y in trkA2_box M, ‖Q y‖) ≤ lam * (2 * (M : ℝ)) ^ 3) :
    Integrable (trkA2_gField (N := N) M lam Q) (volume : Measure Pos) := by
  let Cg : ℝ := max B (8 * lam)
  have hCg0 : 0 ≤ Cg := by
    have hB0 : 0 ≤ B := (norm_nonneg (Q 0)).trans (hQbdd 0)
    dsimp [Cg]
    exact le_trans hB0 (le_max_left _ _)
  have hboxtop := trkA2_box_volume_ne_top hM
  have hmeas : AEStronglyMeasurable (trkA2_gField (N := N) M lam Q) (volume : Measure Pos) :=
    (trkA2_gField_measurable (M := M) (N := N) (lam := lam) hQm).aestronglyMeasurable
  have hind : Integrable ((trkA2_box M).indicator fun _ : Pos => (1 : ℝ)) (volume : Measure Pos) :=
    (integrable_indicator_iff (trkA2_box_measurable M)).mpr
      (integrableOn_const hboxtop (by simp))
  have hmaj : Integrable (fun z : Pos => Cg * (trkA2_box M).indicator (fun _ : Pos => (1 : ℝ)) z)
      (volume : Measure Pos) := hind.const_mul Cg
  refine hmaj.mono' hmeas (Filter.Eventually.of_forall fun z => ?_)
  by_cases hz : z ∈ trkA2_box M
  · rw [Set.indicator_of_mem hz, mul_one]
    exact trkA2_gField_norm_le (N := N) hM hlam hQbdd hQint hQbox hTop z
  · rw [trkA2_gField_eq_zero_of_notMem_box hM hQbox hz, norm_zero,
      Set.indicator_of_notMem hz, mul_zero]

/-- Integrability of `‖g‖²`. -/
lemma trkA2_gField_sq_integrable {M N : ℕ} (hM : 0 < M) {lam : ℝ} (hlam : 0 < lam)
    {Q : Pos → Pos} {B : ℝ} (hQm : Measurable Q) (hQbdd : ∀ z : Pos, ‖Q z‖ ≤ B)
    (hQint : Integrable Q (volume : Measure Pos))
    (hQbox : ∀ z : Pos, z ∉ trkA2_box M → Q z = 0)
    (hTop : (∫ y in trkA2_box M, ‖Q y‖) ≤ lam * (2 * (M : ℝ)) ^ 3) :
    Integrable (fun z : Pos => ‖trkA2_gField (N := N) M lam Q z‖ ^ 2)
      (volume : Measure Pos) := by
  let Cg : ℝ := max B (8 * lam)
  have hB0 : 0 ≤ B := (norm_nonneg (Q 0)).trans (hQbdd 0)
  have hCg0 : 0 ≤ Cg := le_trans hB0 (le_max_left _ _)
  have hboxtop := trkA2_box_volume_ne_top hM
  have hmeas : AEStronglyMeasurable
      (fun z : Pos => ‖trkA2_gField (N := N) M lam Q z‖ ^ 2) (volume : Measure Pos) :=
    (((trkA2_gField_measurable (M := M) (N := N) (lam := lam) hQm).norm).pow_const 2).aestronglyMeasurable
  have hind : Integrable ((trkA2_box M).indicator fun _ : Pos => (1 : ℝ)) (volume : Measure Pos) :=
    (integrable_indicator_iff (trkA2_box_measurable M)).mpr
      (integrableOn_const hboxtop (by simp))
  have hmaj : Integrable (fun z : Pos => Cg ^ 2 * (trkA2_box M).indicator (fun _ : Pos => (1 : ℝ)) z)
      (volume : Measure Pos) := hind.const_mul (Cg ^ 2)
  refine hmaj.mono' hmeas (Filter.Eventually.of_forall fun z => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  by_cases hz : z ∈ trkA2_box M
  · rw [Set.indicator_of_mem hz, mul_one]
    have hb := trkA2_gField_norm_le (N := N) hM hlam hQbdd hQint hQbox hTop z
    have hb0 : 0 ≤ ‖trkA2_gField (N := N) M lam Q z‖ := norm_nonneg _
    nlinarith [sq_nonneg (‖trkA2_gField (N := N) M lam Q z‖ + Cg)]
  · rw [trkA2_gField_eq_zero_of_notMem_box hM hQbox hz, norm_zero, zero_pow two_ne_zero,
      Set.indicator_of_notMem hz, mul_zero]

/-- The bad tail set: points of the box outside the good union where `‖Q‖ > λ`. -/
def trkA2_badTailSet (N M : ℕ) (lam : ℝ) (Q : Pos → Pos) : Set Pos :=
  {z : Pos | z ∈ trkA2_box M ∧ z ∉ trkA2_goodUnion N M lam Q ∧ lam < ‖Q z‖}

/-- Measurability of the bad tail set. -/
lemma trkA2_badTailSet_measurable {M N : ℕ} {lam : ℝ} {Q : Pos → Pos} (hQm : Measurable Q) :
    MeasurableSet (trkA2_badTailSet N M lam Q) := by
  have h1 : MeasurableSet {z : Pos | lam < ‖Q z‖} :=
    measurableSet_lt measurable_const hQm.norm
  exact (trkA2_box_measurable M).inter
    ((trkA2_goodUnion_measurable N M lam Q).compl.inter h1)

/-- The bad tail integral. -/
noncomputable def trkA2_badTail (N M : ℕ) (lam : ℝ) (Q : Pos → Pos) : ℝ :=
  ∫ z in trkA2_badTailSet N M lam Q, ‖Q z‖ ∂(volume : Measure Pos)

/-- A maximal good cube covers a point with large `‖Q x‖` eventually, via dyadic
differentiation. -/
lemma trkA2_ae_eventually_mem_goodUnion {M : ℕ} (hM : 0 < M) {lam : ℝ} (hlam : 0 < lam)
    {Q : Pos → Pos} (hQint : Integrable Q (volume : Measure Pos)) :
    ∀ᵐ x ∂(volume : Measure Pos), x ∈ trkA2_box M → lam < ‖Q x‖ →
      ∀ᶠ N : ℕ in atTop, x ∈ trkA2_goodUnion N M lam Q := by
  have hae := trkA2_ae_dyadic_average_norm_tendsto hM hQint
  filter_upwards [hae] with x hx hxbox hxlam
  set eps : ℝ := (‖Q x‖ - lam) / 2 with heps
  have heps_pos : 0 < eps := by dsimp [eps]; linarith
  have havg := hx hxbox
  have hlt : ∀ᶠ n : ℕ in atTop,
      (⨍ y in trkA2_dyadicCube M n (trkA2_cubeAt M n hM x),
        ‖Q y - Q x‖ ∂(volume : Measure Pos)) < eps :=
    havg.eventually (Iio_mem_nhds heps_pos)
  obtain ⟨n, hn⟩ := hlt.exists
  refine Filter.eventually_atTop.mpr ⟨n, fun N hN => ?_⟩
  -- the cube at level n is good
  set C : Set Pos := trkA2_dyadicCube M n (trkA2_cubeAt M n hM x)
  have hCmeas : MeasurableSet C := trkA2_dyadicCube_measurable M n _
  have hCvolpos : 0 < volume.real C := by
    rw [Measure.real_def, trkA2_dyadicCube_volume_toReal hM n]
    exact pow_pos (trkA2_cubeSide_pos hM n) 3
  have hCvolne : volume.real C ≠ 0 := hCvolpos.ne'
  have hCtop : volume C ≠ ⊤ := by
    rw [trkA2_dyadicCube_volume hM n]
    exact ENNReal.ofReal_ne_top
  -- closeness of the average of `Q` and `Q x`
  have havg_close : ‖(⨍ y in C, Q y ∂(volume : Measure Pos)) - Q x‖ ≤
      ⨍ y in C, ‖Q y - Q x‖ ∂(volume : Measure Pos) := by
    have hCne : volume C ≠ 0 := by
      intro h0
      rw [Measure.real_def, h0] at hCvolpos
      simp at hCvolpos
    have hvol_real_pos : 0 < volume.real C := by
      rw [Measure.real_def]
      exact ENNReal.toReal_pos hCne hCtop
    have hvolne : volume.real C ≠ 0 := hvol_real_pos.ne'
    have hconst_avg : (⨍ y in C, Q x ∂(volume : Measure Pos)) = Q x := by
      rw [setAverage_eq, setIntegral_const, smul_smul, inv_mul_cancel₀ hvolne, one_smul]
    have hsub_avg : (⨍ y in C, (fun y : Pos => Q y - Q x) y ∂(volume : Measure Pos)) =
        (⨍ y in C, Q y ∂(volume : Measure Pos)) - Q x := by
      have h := setAverage_sub (μ := (volume : Measure Pos)) (s := C)
        (f := Q) (g := fun _ : Pos => Q x) hQint.integrableOn
        (integrableOn_const hCtop (by simp))
      rw [hconst_avg] at h
      simpa [Pi.sub_apply] using h
    have hnorm_avg : ‖(⨍ y in C, (fun y : Pos => Q y - Q x) y ∂(volume : Measure Pos))‖ ≤
        ⨍ y in C, ‖Q y - Q x‖ ∂(volume : Measure Pos) := by
      have hnormint : ‖∫ y in C, (fun y : Pos => Q y - Q x) y ∂(volume : Measure Pos)‖ ≤
          ∫ y in C, ‖(fun y : Pos => Q y - Q x) y‖ ∂(volume : Measure Pos) :=
        norm_integral_le_integral_norm _
      have hinvnn : 0 ≤ (volume.real C)⁻¹ := inv_nonneg.mpr ENNReal.toReal_nonneg
      rw [setAverage_eq, setAverage_eq, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg hinvnn]
      simp only [smul_eq_mul]
      exact mul_le_mul_of_nonneg_left hnormint hinvnn
    rw [hsub_avg] at hnorm_avg
    exact hnorm_avg
  have hQavg_gt : lam < ‖⨍ y in C, Q y ∂(volume : Measure Pos)‖ := by
    have hle : ‖(⨍ y in C, Q y ∂volume) - Q x‖ < eps :=
      lt_of_le_of_lt havg_close hn
    have htri : ‖Q x‖ ≤ ‖⨍ y in C, Q y ∂volume‖ + ‖(⨍ y in C, Q y ∂volume) - Q x‖ := by
      have h := norm_add_le (⨍ y in C, Q y ∂volume) (Q x - ⨍ y in C, Q y ∂volume)
      rw [add_sub_cancel] at h
      rw [norm_sub_rev (Q x)] at h
      exact h
    dsimp [eps] at hle
    linarith
  have hQnormavg_ge : ‖⨍ y in C, Q y ∂(volume : Measure Pos)‖ ≤
      ⨍ y in C, ‖Q y‖ ∂(volume : Measure Pos) := by
    have hnormint : ‖∫ y in C, Q y ∂(volume : Measure Pos)‖ ≤
        ∫ y in C, ‖Q y‖ ∂(volume : Measure Pos) :=
      norm_integral_le_integral_norm _
    have hinvnn : 0 ≤ (volume.real C)⁻¹ := inv_nonneg.mpr ENNReal.toReal_nonneg
    rw [setAverage_eq, setAverage_eq, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg hinvnn]
    simp only [smul_eq_mul]
    exact mul_le_mul_of_nonneg_left hnormint hinvnn
  -- turn the average bound into the good-cube inequality
  have havg_norm_gt : lam < (volume.real C)⁻¹ * ∫ y in C, ‖Q y‖ ∂volume := by
    have h1 : lam < ⨍ y in C, ‖Q y‖ ∂(volume : Measure Pos) :=
      lt_of_lt_of_le hQavg_gt hQnormavg_ge
    rwa [setAverage_eq, smul_eq_mul] at h1
  have hgood : trkA2_Good M lam Q n (trkA2_cubeAt M n hM x) := by
    unfold trkA2_Good
    have hmul := mul_lt_mul_of_pos_right havg_norm_gt hCvolpos
    have hcancel : ((volume.real C)⁻¹ * ∫ y in C, ‖Q y‖ ∂(volume : Measure Pos)) *
          volume.real C = ∫ y in C, ‖Q y‖ ∂(volume : Measure Pos) := by
      rw [mul_assoc,
        mul_comm (∫ y in C, ‖Q y‖ ∂(volume : Measure Pos)) (volume.real C),
        ← mul_assoc, inv_mul_cancel₀ hCvolne, one_mul]
    rw [hcancel] at hmul
    have hvol_eq : volume.real C =
        (trkA2_cubeSide M n) ^ 3 := by
      rw [Measure.real_def]
      exact trkA2_dyadicCube_volume_toReal hM n _
    rw [hvol_eq] at hmul
    exact hmul
  -- a good cube is contained in a maximal good cube of the same finite grid
  let cN : trkA2_Cube N := trkA2_Cube.ofLevel hN (trkA2_cubeAt M n hM x)
  have hcgood : trkA2_CubeGood M lam Q cN := trkA2_Cube.ofLevel_good hN hgood
  obtain ⟨d, hdmax, hsub, _⟩ := trkA2_good_subset_maxGood hcgood
  have hdmem : d ∈ trkA2_maxGoodFinset (N := N) M lam Q :=
    trkA2_mem_maxGoodFinset.mpr hdmax
  have hxmem : x ∈ cN.set M := trkA2_mem_cubeAt hM n hxbox
  exact Set.mem_iUnion₂.mpr ⟨d, hdmem, hsub hxmem⟩

/-- The bad tail integrals tend to zero as `N → ∞`. -/
lemma trkA2_tendsto_badTail_zero {M : ℕ} (hM : 0 < M) {lam : ℝ} (hlam : 0 < lam)
    {Q : Pos → Pos} (hQm : Measurable Q) (hQint : Integrable Q (volume : Measure Pos))
    (hQbox : ∀ z : Pos, z ∉ trkA2_box M → Q z = 0) :
    Tendsto (fun N : ℕ => trkA2_badTail N M lam Q) atTop (𝓝 0) := by
  let F : ℕ → Pos → ℝ := fun N z => (trkA2_badTailSet N M lam Q).indicator (fun z => ‖Q z‖) z
  have hFmeas : ∀ N : ℕ, AEStronglyMeasurable (F N) (volume : Measure Pos) := by
    intro N
    exact AEStronglyMeasurable.indicator hQm.norm.aestronglyMeasurable
      (trkA2_badTailSet_measurable (M := M) (N := N) (lam := lam) (Q := Q) hQm)
  have hae := trkA2_ae_eventually_mem_goodUnion (M := M) hM hlam hQint
  have hlim : ∀ᵐ z ∂(volume : Measure Pos), Tendsto (fun N => F N z) atTop (𝓝 0) := by
    filter_upwards [hae] with z hz
    by_cases hzbox : z ∈ trkA2_box M
    · by_cases hzlam : lam < ‖Q z‖
      · have hev := hz hzbox hzlam
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [hev] with N hN
        have hnot : z ∉ trkA2_badTailSet N M lam Q := fun h => h.2.1 hN
        simp only [F, Set.indicator_of_notMem hnot]
      · refine tendsto_const_nhds.congr' ?_
        filter_upwards with N
        have hnot : z ∉ trkA2_badTailSet N M lam Q := fun h => hzlam h.2.2
        simp only [F, Set.indicator_of_notMem hnot]
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards with N
      have hnot : z ∉ trkA2_badTailSet N M lam Q := fun h => hzbox h.1
      simp only [F, Set.indicator_of_notMem hnot]
  have hbound : ∀ N : ℕ, ∀ᵐ z ∂(volume : Measure Pos), ‖F N z‖ ≤ ‖Q z‖ := by
    intro N
    refine Filter.Eventually.of_forall fun z => ?_
    by_cases hz : z ∈ trkA2_badTailSet N M lam Q
    · rw [show F N z = ‖Q z‖ from Set.indicator_of_mem hz _]
      rw [Real.norm_of_nonneg (norm_nonneg _)]
    · rw [show F N z = 0 from Set.indicator_of_notMem hz _]
      simp
  have htend := tendsto_integral_of_dominated_convergence
    (μ := (volume : Measure Pos)) (bound := fun z : Pos => ‖Q z‖)
    (F := F) (f := fun _ => (0 : ℝ)) hFmeas hQint.norm hbound hlim
  have hzero : (∫ z : Pos, (0 : ℝ) ∂(volume : Measure Pos)) = 0 := integral_zero _ _
  rw [hzero] at htend
  refine htend.congr' ?_
  filter_upwards with N
  have hInt : (∫ z : Pos, F N z ∂(volume : Measure Pos)) =
      ∫ z in trkA2_badTailSet N M lam Q, ‖Q z‖ ∂(volume : Measure Pos) :=
    integral_indicator (trkA2_badTailSet_measurable (N := N) hQm)
  simpa [trkA2_badTail] using hInt

end VPFPChaos.Tracking.A2
