module

public import VPFPChaos.Tracking.A2.CZDecomp
public import VPFPChaos.Tracking.A2.KernelTail

/-!
# A2: the Calderón–Zygmund decomposition fields for a bounded compactly supported field

For a good family of maximal cubes at level `λ` we define the regular part `g` (equal to
the average of `Q` on each maximal cube and to `Q` outside) and the mean-zero bad fields
`b_c = (Q - ⨍_{B_c} Q) 1_{B_c}`.  We record measurability, support, boundedness, the
vanishing integral of `b_c`, and the bound `‖⨍_{B_c} Q‖ ≤ 8 λ` on maximal cubes.
-/

@[expose] public section

noncomputable section

namespace VPFPChaos.Tracking.A2

open CoulombCutoff MeasureTheory Set Metric Filter
open scoped NNReal ENNReal Topology Pointwise
open VPFPChaos.Tracking.Interface

/-- The real volume of the outer box is `(2M)³`. -/
lemma trkA2_box_volume_toReal {M : ℕ} (hM : 0 < M) :
    (volume (trkA2_box M)).toReal = (2 * (M : ℝ)) ^ 3 := by
  let k0 : Fin 3 → Fin 1 := fun _ => 0
  have hbox : trkA2_box M = trkA2_dyadicCube M 0 k0 := (trkA2_dyadicCube_zero M k0).symm
  rw [hbox, trkA2_dyadicCube_volume_toReal hM 0 k0]
  congr 1
  unfold trkA2_cubeSide
  norm_num

/-- Every dyadic cube is contained in the outer box. -/
lemma trkA2_Cube_subset_box {M : ℕ} (hM : 0 < M) {N : ℕ} (c : trkA2_Cube N) :
    c.set M ⊆ trkA2_box M := by
  intro x hx i
  dsimp only [trkA2_Cube.set, trkA2_Cube.level] at hx
  have hxi := hx i
  set n : ℕ := (c.1 : ℕ) with hn
  set s : ℝ := trkA2_cubeSide M n with hs
  have hspos : 0 < s := trkA2_cubeSide_pos hM n
  have hk : (c.2 i : ℕ) < 2 ^ n := (c.2 i).isLt
  have hk1 : ((c.2 i : ℕ) : ℝ) + 1 ≤ ((2 ^ n : ℕ) : ℝ) := by
    exact_mod_cast (Nat.succ_le_of_lt hk)
  have hs_mul : ((2 ^ n : ℕ) : ℝ) * s = 2 * (M : ℝ) := by
    dsimp [s, n, trkA2_cubeSide]
    have hcast : ((2 ^ (c.1 : ℕ) : ℕ) : ℝ) = (2 : ℝ) ^ (c.1 : ℕ) := by push_cast; ring
    rw [hcast]
    have h2 : (2 : ℝ) ^ (c.1 : ℕ) ≠ 0 := by positivity
    field_simp [h2]
  constructor
  · have h := hxi.1
    have hlow : ((c.2 i : ℕ) : ℝ) * s = ((c.2 i : ℕ) : ℝ) * s := rfl
    have hnonneg : 0 ≤ ((c.2 i : ℕ) : ℝ) * s := mul_nonneg (by positivity) hspos.le
    dsimp [s, n] at hnonneg h
    linarith
  · have h := hxi.2
    have hstep : -((M : ℝ)) + (((c.2 i : ℕ) : ℝ) + 1) * s ≤
        -((M : ℝ)) + ((2 ^ n : ℕ) : ℝ) * s := by
      have := mul_le_mul_of_nonneg_right hk1 hspos.le
      linarith
    rw [hs_mul] at hstep
    dsimp [s, n] at h hstep
    linarith

/-- If the top box has average at most `λ`, no level-zero cube is good. -/
lemma trkA2_maxGood_level_pos {M : ℕ} (hM : 0 < M) {N : ℕ} {lam : ℝ} {Q : Pos → Pos}
    (hTop : (∫ y in trkA2_box M, ‖Q y‖) ≤ lam * (2 * (M : ℝ)) ^ 3)
    {c : trkA2_Cube N} (hc : trkA2_IsMaxGood M lam Q c) : 0 < c.level := by
  by_contra hnot
  have hzero : c.level = 0 := Nat.eq_zero_of_not_pos hnot
  rcases c with ⟨⟨n, hnN⟩, k⟩
  have hn0 : n = 0 := hzero
  subst hn0
  have hgood := hc.1
  dsimp only [trkA2_CubeGood, trkA2_Good, trkA2_Cube.level] at hgood
  have hboxset : trkA2_dyadicCube M 0 k = trkA2_box M := trkA2_dyadicCube_zero M k
  have hside0 : trkA2_cubeSide M 0 = 2 * (M : ℝ) := by
    unfold trkA2_cubeSide
    norm_num
  rw [hboxset, hside0] at hgood
  linarith

/-- The average of `Q` over a cube. -/
noncomputable def trkA2_cubeAvg {N : ℕ} (M : ℕ) (Q : Pos → Pos) (c : trkA2_Cube N) : Pos :=
  ⨍ z in c.set M, Q z ∂(volume : Measure Pos)

/-- The bad field supported in a cube: `b_c = (Q - ⨍_{B_c} Q) 1_{B_c}`. -/
noncomputable def trkA2_bField {N : ℕ} (M : ℕ) (lam : ℝ) (Q : Pos → Pos) (c : trkA2_Cube N)
    (z : Pos) : Pos := by
  classical
  exact if z ∈ c.set M then Q z - trkA2_cubeAvg M Q c else 0

/-- The good field `g = Q - ∑_c b_c`. -/
noncomputable def trkA2_gField {N : ℕ} (M : ℕ) (lam : ℝ) (Q : Pos → Pos) (z : Pos) : Pos :=
  Q z - ∑ c ∈ trkA2_maxGoodFinset (N := N) M lam Q, trkA2_bField M lam Q c z

/-- Value of `b_c` on its support cube. -/
lemma trkA2_bField_eq_of_mem {N : ℕ} {M : ℕ} {lam : ℝ} {Q : Pos → Pos}
    {c : trkA2_Cube N} {z : Pos} (hz : z ∈ c.set M) :
    trkA2_bField M lam Q c z = Q z - trkA2_cubeAvg M Q c := by
  classical
  simp only [trkA2_bField, if_pos hz]

/-- `b_c` vanishes outside its cube. -/
lemma trkA2_bField_eq_zero_of_notMem {N : ℕ} {M : ℕ} {lam : ℝ} {Q : Pos → Pos}
    {c : trkA2_Cube N} {z : Pos} (hz : z ∉ c.set M) :
    trkA2_bField M lam Q c z = 0 := by
  classical
  simp only [trkA2_bField, if_neg hz]

/-- Measurability of `b_c`. -/
lemma trkA2_bField_measurable {N : ℕ} {M : ℕ} {lam : ℝ} {Q : Pos → Pos}
    (hQm : Measurable Q) (c : trkA2_Cube N) :
    Measurable (trkA2_bField M lam Q c) := by
  classical
  have hset : MeasurableSet (c.set M) := trkA2_Cube_measurable M c
  have hcomp : Measurable (fun z : Pos => Q z - trkA2_cubeAvg M Q c) :=
    hQm.sub measurable_const
  have hfun : trkA2_bField M lam Q c =
      fun z : Pos => if z ∈ c.set M then Q z - trkA2_cubeAvg M Q c else (0 : Pos) := by
    funext z
    simp only [trkA2_bField]
  rw [hfun]
  exact Measurable.ite hset hcomp (measurable_const : Measurable fun _ : Pos => (0 : Pos))

/-- The average of `Q` on a maximal good cube is bounded by `8 λ`. -/
lemma trkA2_cubeAvg_norm_le_eight {M : ℕ} (hM : 0 < M) {N : ℕ} {lam : ℝ} {Q : Pos → Pos}
    (hQint : Integrable Q (volume : Measure Pos))
    (hTop : (∫ y in trkA2_box M, ‖Q y‖) ≤ lam * (2 * (M : ℝ)) ^ 3)
    {c : trkA2_Cube N} (hc : trkA2_IsMaxGood M lam Q c) :
    ‖trkA2_cubeAvg M Q c‖ ≤ 8 * lam := by
  have hpos : 0 < c.level := trkA2_maxGood_level_pos hM hTop hc
  have hnot := trkA2_maxGood_parent_not_good hM hc hpos
  have hleP : (∫ y in (c.parent hpos).set M, ‖Q y‖) ≤
      lam * (trkA2_cubeSide M (c.parent hpos).level) ^ 3 := by
    dsimp only [trkA2_CubeGood, trkA2_Good] at hnot
    exact le_of_not_gt hnot
  have hBsubP : c.set M ⊆ (c.parent hpos).set M := c.set_subset_parent (M := M) hM hpos
  have hleB : (∫ y in c.set M, ‖Q y‖) ≤
      ∫ y in (c.parent hpos).set M, ‖Q y‖ := by
    refine setIntegral_mono_set hQint.norm.integrableOn
      (Filter.Eventually.of_forall fun y => norm_nonneg _)
      (Filter.Eventually.of_forall fun y hy => hBsubP hy)
  set s := trkA2_cubeSide M c.level with hsdef
  have hspos : 0 < s := trkA2_cubeSide_pos hM c.level
  have hBvol : volume.real (c.set M) = s ^ 3 := by
    rw [Measure.real_def]
    exact trkA2_Cube_volume_toReal hM c
  have hPside : trkA2_cubeSide M (c.parent hpos).level = 2 * s := by
    have hplt : (c.parent hpos).level + 1 = c.level := by
      rw [trkA2_Cube.parent_level]
      omega
    calc trkA2_cubeSide M (c.parent hpos).level
        = 2 * trkA2_cubeSide M ((c.parent hpos).level + 1) := by
          rw [trkA2_cubeSide_succ]
          ring
      _ = 2 * s := by rw [hplt]
  have hBne : volume.real (c.set M) ≠ 0 := by
    rw [hBvol]
    exact pow_ne_zero 3 hspos.ne'
  rw [trkA2_cubeAvg, setAverage_eq, norm_smul, Real.norm_eq_abs, Measure.real_def,
    abs_of_nonneg (inv_nonneg.mpr ENNReal.toReal_nonneg)]
  calc (volume.real (c.set M))⁻¹ * ‖∫ z in c.set M, Q z ∂(volume : Measure Pos)‖
      ≤ (volume.real (c.set M))⁻¹ * ∫ z in c.set M, ‖Q z‖ ∂(volume : Measure Pos) := by
        refine mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) ?_
        exact inv_nonneg.mpr ENNReal.toReal_nonneg
    _ ≤ (volume.real (c.set M))⁻¹ * ∫ z in (c.parent hpos).set M, ‖Q z‖ ∂(volume : Measure Pos) := by
        refine mul_le_mul_of_nonneg_left hleB ?_
        exact inv_nonneg.mpr ENNReal.toReal_nonneg
    _ ≤ (volume.real (c.set M))⁻¹ *
          (lam * (trkA2_cubeSide M (c.parent hpos).level) ^ 3) := by
        refine mul_le_mul_of_nonneg_left hleP ?_
        exact inv_nonneg.mpr ENNReal.toReal_nonneg
    _ = 8 * lam := by
        rw [hBvol, hPside]
        field_simp [hspos.ne']
        ring

/-- `b_c` is bounded by `B + 8λ` when `Q` is bounded by `B`, `λ > 0` and `c` is maximal good. -/
lemma trkA2_bField_norm_le {M : ℕ} (hM : 0 < M) {N : ℕ} {lam : ℝ} {Q : Pos → Pos}
    {B : ℝ} (hlam : 0 < lam) (hQbdd : ∀ z : Pos, ‖Q z‖ ≤ B)
    (hQint : Integrable Q (volume : Measure Pos))
    (hTop : (∫ y in trkA2_box M, ‖Q y‖) ≤ lam * (2 * (M : ℝ)) ^ 3)
    {c : trkA2_Cube N} (hc : trkA2_IsMaxGood M lam Q c) (z : Pos) :
    ‖trkA2_bField M lam Q c z‖ ≤ B + 8 * lam := by
  classical
  have hB0 : 0 ≤ B := (norm_nonneg (Q 0)).trans (hQbdd 0)
  by_cases hz : z ∈ c.set M
  · rw [trkA2_bField_eq_of_mem hz]
    calc ‖Q z - trkA2_cubeAvg M Q c‖
        ≤ ‖Q z‖ + ‖trkA2_cubeAvg M Q c‖ := norm_sub_le _ _
      _ ≤ B + 8 * lam := by
          have := trkA2_cubeAvg_norm_le_eight hM hQint hTop hc
          linarith [hQbdd z]
  · rw [trkA2_bField_eq_zero_of_notMem hz, norm_zero]
    linarith

/-- Integrability of `b_c`. -/
lemma trkA2_bField_integrable {M : ℕ} (hM : 0 < M) {N : ℕ} {lam : ℝ} {Q : Pos → Pos}
    {B : ℝ} (hlam : 0 < lam) (hQm : Measurable Q) (hQbdd : ∀ z : Pos, ‖Q z‖ ≤ B)
    (hQint : Integrable Q (volume : Measure Pos))
    (hTop : (∫ y in trkA2_box M, ‖Q y‖) ≤ lam * (2 * (M : ℝ)) ^ 3)
    {c : trkA2_Cube N} (hc : trkA2_IsMaxGood M lam Q c) :
    Integrable (trkA2_bField M lam Q c) (volume : Measure Pos) := by
  have hCtop : (volume (c.set M)) ≠ ⊤ := by
    rw [show c.set M = trkA2_dyadicCube M (c.1 : ℕ) c.2 from rfl,
      trkA2_dyadicCube_volume hM]
    exact ENNReal.ofReal_ne_top
  have hB0 : 0 ≤ B := (norm_nonneg (Q 0)).trans (hQbdd 0)
  let Cb : ℝ := B + 8 * lam
  have hCb0 : 0 ≤ Cb := by dsimp [Cb]; positivity
  have hmeas : AEStronglyMeasurable (trkA2_bField M lam Q c) (volume : Measure Pos) :=
    (trkA2_bField_measurable hQm c).aestronglyMeasurable
  have hind : Integrable ((c.set M).indicator fun _ : Pos => (1 : ℝ)) (volume : Measure Pos) :=
    (integrable_indicator_iff (trkA2_Cube_measurable M c)).mpr
      (integrableOn_const hCtop (by simp))
  have hmaj : Integrable (fun z : Pos => Cb * (c.set M).indicator (fun _ : Pos => (1 : ℝ)) z)
      (volume : Measure Pos) := hind.const_mul Cb
  refine hmaj.mono' hmeas (Filter.Eventually.of_forall fun z => ?_)
  by_cases hz : z ∈ c.set M
  · rw [Set.indicator_of_mem hz, mul_one]
    exact trkA2_bField_norm_le hM hlam hQbdd hQint hTop hc z
  · rw [trkA2_bField_eq_zero_of_notMem hz, norm_zero,
      Set.indicator_of_notMem hz, mul_zero]

/-- The bad field `b_c` has mean zero on its cube. -/
lemma trkA2_bField_integral_zero {M : ℕ} (hM : 0 < M) {N : ℕ} {lam : ℝ} {Q : Pos → Pos}
    (hQint : Integrable Q (volume : Measure Pos)) (c : trkA2_Cube N) :
    (∫ z in c.set M, trkA2_bField M lam Q c z ∂(volume : Measure Pos)) = 0 := by
  have hCtop : (volume (c.set M)) ≠ ⊤ := by
    rw [show c.set M = trkA2_dyadicCube M (c.1 : ℕ) c.2 from rfl,
      trkA2_dyadicCube_volume hM]
    exact ENNReal.ofReal_ne_top
  have hvol : volume.real (c.set M) = (trkA2_cubeSide M c.level) ^ 3 := by
    rw [Measure.real_def]
    exact trkA2_Cube_volume_toReal hM c
  have hvolne : volume.real (c.set M) ≠ 0 := by
    rw [hvol]
    exact pow_ne_zero 3 (trkA2_cubeSide_pos hM c.level).ne'
  have hcongr : (∫ z in c.set M, trkA2_bField M lam Q c z ∂(volume : Measure Pos)) =
      ∫ z in c.set M, (Q z - trkA2_cubeAvg M Q c) ∂(volume : Measure Pos) := by
    refine setIntegral_congr_fun (trkA2_Cube_measurable M c) ?_
    intro z hz
    exact trkA2_bField_eq_of_mem hz
  rw [hcongr, integral_sub hQint.integrableOn (integrableOn_const hCtop (by simp))]
  have hconst : (∫ z in c.set M, trkA2_cubeAvg M Q c ∂(volume : Measure Pos)) =
      volume.real (c.set M) • trkA2_cubeAvg M Q c := by
    rw [setIntegral_const]
  rw [hconst, trkA2_cubeAvg, setAverage_eq]
  rw [smul_smul, mul_inv_cancel₀ hvolne, one_smul, sub_self]

end VPFPChaos.Tracking.A2
