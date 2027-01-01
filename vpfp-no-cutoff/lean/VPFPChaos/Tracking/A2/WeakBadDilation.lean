module

public import VPFPChaos.Tracking.A2.WeakBadFields

/-!
# A2: the dilated cubes around the maximal good cubes

For the Hörmander tail estimate we enlarge each maximal good cube to the closed ball of
radius `64` times its side around its corner.  This file proves its measurability and
the volume bound `|E_N| ≤ (4π/3) 64³ λ⁻¹ ‖Q‖₁`.
-/

@[expose] public section

noncomputable section

namespace VPFPChaos.Tracking.A2

open CoulombCutoff MeasureTheory Set Metric Filter
open scoped NNReal ENNReal Topology Pointwise
open VPFPChaos.Tracking.Interface

/-- The union of the dilated balls around the maximal good cubes. -/
noncomputable def trkA2_badDilation (N M : ℕ) (lam : ℝ) (Q : Pos → Pos) : Set Pos :=
  ⋃ c ∈ trkA2_maxGoodFinset (N := N) M lam Q,
    closedBall (trkA2_cubeCorner M c) (64 * trkA2_cubeSide M c.level)

/-- The dilated union is measurable. -/
lemma trkA2_badDilation_measurable (N M : ℕ) (lam : ℝ) (Q : Pos → Pos) :
    MeasurableSet (trkA2_badDilation N M lam Q) := by
  unfold trkA2_badDilation
  exact Finset.measurableSet_biUnion _ fun c _ => measurableSet_closedBall

/-- Volume bound for the dilated union of maximal good cubes. -/
lemma trkA2_badDilation_volume_le {M N : ℕ} (hM : 0 < M) {lam : ℝ} (hlam : 0 < lam)
    {Q : Pos → Pos} (hQint : Integrable Q (volume : Measure Pos)) :
    volume (trkA2_badDilation N M lam Q) ≤
      ENNReal.ofReal (4 * Real.pi / 3 * 64 ^ 3) * ENNReal.ofReal lam⁻¹ *
        (∫⁻ z : Pos, ENNReal.ofReal ‖Q z‖) := by
  classical
  set S := trkA2_maxGoodFinset (N := N) M lam Q with hS
  set U := trkA2_goodUnion N M lam Q with hUdef
  have hpair : Set.PairwiseDisjoint (↑S : Set (trkA2_Cube N)) (fun c => c.set M) :=
    trkA2_maxGood_pairwiseDisjoint hM N lam Q
  have hmeas : ∀ c ∈ S, MeasurableSet (c.set M) := fun c _ => trkA2_Cube_measurable M c
  have hfin : ∀ c ∈ S, volume (c.set M) ≠ ⊤ := by
    intro c _
    rw [show c.set M = trkA2_dyadicCube M (c.1 : ℕ) c.2 from rfl, trkA2_dyadicCube_volume hM]
    exact ENNReal.ofReal_ne_top
  have hupper : volume (trkA2_badDilation N M lam Q) ≤
      ∑ c ∈ S, volume (closedBall (trkA2_cubeCorner M c)
        (64 * trkA2_cubeSide M c.level)) := by
    unfold trkA2_badDilation
    exact measure_biUnion_finset_le S _
  have hterm : ∀ c ∈ S,
      volume (closedBall (trkA2_cubeCorner M c) (64 * trkA2_cubeSide M c.level)) =
        ENNReal.ofReal (4 * Real.pi / 3 * 64 ^ 3) * volume (c.set M) := by
    intro c _
    rw [EuclideanSpace.volume_closedBall_fin_three]
    have hs : 0 ≤ trkA2_cubeSide M c.level := (trkA2_cubeSide_pos hM c.level).le
    have hvolc : volume (c.set M) =
        ENNReal.ofReal ((trkA2_cubeSide M c.level) ^ 3) := by
      rw [show c.set M = trkA2_dyadicCube M (c.1 : ℕ) c.2 from rfl, trkA2_dyadicCube_volume hM]
      rfl
    rw [hvolc]
    calc ENNReal.ofReal (64 * trkA2_cubeSide M c.level) ^ 3 *
          ENNReal.ofReal (Real.pi * 4 / 3)
        = ENNReal.ofReal ((64 * trkA2_cubeSide M c.level) ^ 3 *
            (Real.pi * 4 / 3)) := by
          rw [← ENNReal.ofReal_pow (by positivity : (0 : ℝ) ≤ 64 * trkA2_cubeSide M c.level),
            ← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤
              (64 * trkA2_cubeSide M c.level) ^ 3)]
      _ = ENNReal.ofReal (4 * Real.pi / 3 * 64 ^ 3) *
            ENNReal.ofReal ((trkA2_cubeSide M c.level) ^ 3) := by
          rw [← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤
            4 * Real.pi / 3 * 64 ^ 3)]
          congr 1
          ring
  have hvolU : volume U = ∑ c ∈ S, volume (c.set M) := by
    rw [hUdef]
    exact measure_biUnion_finset hpair hmeas
  have hrealdiv : volume.real U ≤ (∫ z : Pos, ‖Q z‖) / lam := by
    rw [hUdef]
    exact trkA2_goodUnion_volume_real_le_div (N := N) hM hlam hQint
  have hconv : (∫⁻ z : Pos, ENNReal.ofReal ‖Q z‖) =
      ENNReal.ofReal (∫ z : Pos, ‖Q z‖) :=
    (ofReal_integral_eq_lintegral_ofReal hQint.norm
      (Filter.Eventually.of_forall fun z => norm_nonneg _)).symm
  have hUtop : volume U ≠ ⊤ := by
    rw [hUdef]
    exact trkA2_goodUnion_volume_ne_top (N := N) hM lam Q
  calc volume (trkA2_badDilation N M lam Q)
      ≤ ∑ c ∈ S, volume (closedBall (trkA2_cubeCorner M c)
          (64 * trkA2_cubeSide M c.level)) := hupper
    _ = ∑ c ∈ S, ENNReal.ofReal (4 * Real.pi / 3 * 64 ^ 3) * volume (c.set M) :=
        Finset.sum_congr rfl hterm
    _ = ENNReal.ofReal (4 * Real.pi / 3 * 64 ^ 3) *
          ∑ c ∈ S, volume (c.set M) := by rw [Finset.mul_sum]
    _ = ENNReal.ofReal (4 * Real.pi / 3 * 64 ^ 3) * volume U := by rw [hvolU]
    _ = ENNReal.ofReal (4 * Real.pi / 3 * 64 ^ 3) *
          ENNReal.ofReal (volume.real U) := by
        have h : ENNReal.ofReal (volume.real U) = volume U := by
          rw [Measure.real_def, ENNReal.ofReal_toReal hUtop]
        rw [h]
    _ ≤ ENNReal.ofReal (4 * Real.pi / 3 * 64 ^ 3) *
          ENNReal.ofReal ((∫ z : Pos, ‖Q z‖) / lam) := by
        gcongr
    _ = ENNReal.ofReal (4 * Real.pi / 3 * 64 ^ 3) *
          (ENNReal.ofReal lam⁻¹ * ENNReal.ofReal (∫ z : Pos, ‖Q z‖)) := by
        have hdiv : ENNReal.ofReal ((∫ z : Pos, ‖Q z‖) / lam) =
            ENNReal.ofReal lam⁻¹ * ENNReal.ofReal (∫ z : Pos, ‖Q z‖) := by
          rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hlam.le)]
          congr 1
          field_simp [hlam.ne']
        rw [hdiv]
    _ = ENNReal.ofReal (4 * Real.pi / 3 * 64 ^ 3) * ENNReal.ofReal lam⁻¹ *
          (∫⁻ z : Pos, ENNReal.ofReal ‖Q z‖) := by
        rw [hconv, mul_assoc]

end VPFPChaos.Tracking.A2
