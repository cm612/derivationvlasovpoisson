module

public import ChaosF.Final.Proofs.SmcDefs
public import ChaosF.Section3.Proofs.VisitOne
public import ChaosF.Section5.Proofs.FutureTupleCondition

/-! # Part F, `smc_sep_compl`, step (5): the spatial mass of a pair of particles.

For a product of one-particle laws `initialMeasure g` (with `g` bounded by `Cf exp(-c|v|)`), the mass of the event
`{||x_i - x_j|| <= 2r}` is at most `Cf M vol(B(0,2r))`, i.e. `O(r^3)`. -/

@[expose] public section

namespace ChaosF

open MeasureTheory InformationTheory Set Filter
open scoped ENNReal ContDiff Topology

/-- The spatial pair mass of a product of one-particle laws. -/
theorem smc_pair_mass {N : ℕ} (g : Phase → ℝ) (Cf c M : ℝ) (hCf : 0 ≤ Cf) (hM0 : 0 ≤ M)
    (hg : ∀ z, 0 ≤ g z ∧ g z ≤ Cf * Real.exp (-c * ‖z.2‖))
    (hMv : ∫⁻ v : Pos, ENNReal.ofReal (Real.exp (-c * ‖v‖)) ≤ ENNReal.ofReal M)
    [IsProbabilityMeasure (CoulombCutoff.initialMeasure g)] (r : ℝ) (hr : 0 ≤ r) (i j : Fin N) (hij : i ≠ j) :
    Measure.pi (fun _ : Fin N => CoulombCutoff.initialMeasure g) {Z | ‖(Z i).1 - (Z j).1‖ ≤ 2 * r} ≤
      ENNReal.ofReal (Cf * M) * volume (Metric.closedBall (0 : Pos) (2 * r)) := by
  set μ := CoulombCutoff.initialMeasure g with hμ
  let U : Phase → Phase → ℝ := fun z w => if ‖z.1 - w.1‖ ≤ 2 * r then 1 else 0
  have hUm : Measurable (Function.uncurry U) := by
    have : Measurable (fun p : Phase × Phase => if ‖p.1.1 - p.2.1‖ ≤ 2 * r then (1 : ℝ) else 0) :=
      Measurable.ite (measurableSet_le (((measurable_fst.comp measurable_fst).sub
        (measurable_fst.comp measurable_snd)).norm) measurable_const) measurable_const measurable_const
    exact this
  have hUb : ∀ z w, 0 ≤ U z w ∧ U z w ≤ 1 := by
    intro z w
    unfold U
    split_ifs <;> norm_num
  have hV0 : 0 ≤ (volume (Metric.closedBall (0 : Pos) (2 * r))).toReal := ENNReal.toReal_nonneg
  have hm : 0 ≤ Cf * M * (volume (Metric.closedBall (0 : Pos) (2 * r))).toReal :=
    mul_nonneg (mul_nonneg hCf hM0) hV0
  -- the mass of one position ball, for the one-particle law `μ`
  have hmean : ∀ z : Phase, ∫ w, U z w ∂μ ≤ Cf * M * (volume (Metric.closedBall (0 : Pos) (2 * r))).toReal := by
    intro z
    have hA : MeasurableSet (Metric.closedBall z.1 (2 * r) ×ˢ (univ : Set Pos)) :=
      measurableSet_closedBall.prod MeasurableSet.univ
    have hset : (fun w : Phase => U z w) =
        (Metric.closedBall z.1 (2 * r) ×ˢ (univ : Set Pos)).indicator (1 : Phase → ℝ) := by
      funext w
      unfold U
      by_cases hw : ‖z.1 - w.1‖ ≤ 2 * r
      · have hw' : w ∈ Metric.closedBall z.1 (2 * r) ×ˢ (univ : Set Pos) := by
          refine ⟨?_, trivial⟩
          rw [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev]
          exact hw
        rw [indicator_of_mem hw', Pi.one_apply, if_pos hw]
      · have hw' : w ∉ Metric.closedBall z.1 (2 * r) ×ˢ (univ : Set Pos) := by
          intro h
          apply hw
          have h1 := h.1
          rw [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev] at h1
          exact h1
        rw [indicator_of_notMem hw', if_neg hw]
    rw [hset, integral_indicator_one hA]
    have hle : μ (Metric.closedBall z.1 (2 * r) ×ˢ (univ : Set Pos)) ≤
        ENNReal.ofReal (Cf * M) * volume (Metric.closedBall (0 : Pos) (2 * r)) := by
      have h1 := ChaosF.Proofs.vp_marg Cf c M hCf g hg (Metric.closedBall z.1 (2 * r)) measurableSet_closedBall hMv
      rw [ChaosF.Proofs.vp_vol_ball z.1 (2 * r) (by linarith [hr])] at h1
      rw [ChaosF.Proofs.vp_vol_ball 0 (2 * r) (by linarith [hr])]
      exact h1
    have hfin : volume (Metric.closedBall (0 : Pos) (2 * r)) ≠ ⊤ := measure_closedBall_lt_top.ne
    rw [measureReal_def]
    calc (μ (Metric.closedBall z.1 (2 * r) ×ˢ (univ : Set Pos))).toReal
        ≤ (ENNReal.ofReal (Cf * M) * volume (Metric.closedBall (0 : Pos) (2 * r))).toReal :=
          ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin) hle
      _ = Cf * M * (volume (Metric.closedBall (0 : Pos) (2 * r))).toReal := by
          rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (mul_nonneg hCf hM0)]
  -- the pair event, and the tuple lemma
  have hE : MeasurableSet {Z : Config N | ‖(Z i).1 - (Z j).1‖ ≤ 2 * r} :=
    measurableSet_le ((((measurable_fst.comp (measurable_pi_apply i))).sub
      (measurable_fst.comp (measurable_pi_apply j))).norm) measurable_const
  have hind : ∀ Z : Config N, {Z : Config N | ‖(Z i).1 - (Z j).1‖ ≤ 2 * r}.indicator (1 : Config N → ℝ) Z =
      U (Z i) (Z j) := by
    intro Z
    unfold U
    by_cases hZ : ‖(Z i).1 - (Z j).1‖ ≤ 2 * r
    · rw [indicator_of_mem (show Z ∈ {Z : Config N | ‖(Z i).1 - (Z j).1‖ ≤ 2 * r} from hZ), Pi.one_apply,
        if_pos hZ]
    · rw [indicator_of_notMem (show Z ∉ {Z : Config N | ‖(Z i).1 - (Z j).1‖ ≤ 2 * r} from hZ), if_neg hZ]
  have hL := ChaosF.Proofs.future_tuple_leaf μ i j hij U 1 _ zero_le_one hm hUm hUb hmean
    (fun _ => (1 : ℝ)) 1 zero_le_one measurable_const (fun _ => ⟨zero_le_one, le_rfl⟩) (fun _ _ => rfl)
  simp only [mul_one, integral_const, smul_eq_mul] at hL
  have hfin : volume (Metric.closedBall (0 : Pos) (2 * r)) ≠ ⊤ := measure_closedBall_lt_top.ne
  have hR : (Measure.pi (fun _ : Fin N => μ)).real {Z : Config N | ‖(Z i).1 - (Z j).1‖ ≤ 2 * r} ≤
      Cf * M * (volume (Metric.closedBall (0 : Pos) (2 * r))).toReal := by
    rw [← integral_indicator_one hE]
    have h2 : ∫ Z, {Z : Config N | ‖(Z i).1 - (Z j).1‖ ≤ 2 * r}.indicator (1 : Config N → ℝ) Z
        ∂(Measure.pi (fun _ : Fin N => μ)) = ∫ Z, U (Z i) (Z j) ∂(Measure.pi (fun _ : Fin N => μ)) :=
      integral_congr_ae (ae_of_all _ hind)
    rw [h2]
    have hpu : (Measure.pi (fun _ : Fin N => μ)).real univ = 1 := probReal_univ
    rw [hpu, mul_one] at hL
    exact hL
  calc Measure.pi (fun _ : Fin N => μ) {Z : Config N | ‖(Z i).1 - (Z j).1‖ ≤ 2 * r}
      = ENNReal.ofReal ((Measure.pi (fun _ : Fin N => μ)) {Z : Config N | ‖(Z i).1 - (Z j).1‖ ≤ 2 * r}).toReal :=
        (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
    _ ≤ ENNReal.ofReal (Cf * M * (volume (Metric.closedBall (0 : Pos) (2 * r))).toReal) :=
        ENNReal.ofReal_le_ofReal hR
    _ = ENNReal.ofReal (Cf * M) * volume (Metric.closedBall (0 : Pos) (2 * r)) := by
        rw [ENNReal.ofReal_mul (mul_nonneg hCf hM0), ENNReal.ofReal_toReal hfin]

end ChaosF
