module
public import ThermalChaos.Stop.Defs
public import ThermalChaos.Stop.Shared.Ball
public import ThermalChaos.Partition.Defs

/-! Step 1 of the velocity-integration plan: Borel measurability of the pair quantities of the Stop block
(`pairDist`, `relEnergy`, `TwoClosePairs`, `InstRestr`, `Jlive`, `Sfun`), on configurations and on
position arrays.  Helpers are prefixed `pmz_`. -/

@[expose] public section
namespace ThermalChaos.StopProofs
open ThermalChaos MeasureTheory Set
open scoped ENNReal

/-- The periodic / Euclidean distance is Borel on `Pos × Pos` (continuity). -/
theorem pmz_dist_meas (g : Geometry) : Measurable (fun p : Pos × Pos => distance g p.1 p.2) := by
  have h := (GreenProofs.geometry_facts_proof).2.2.2.2.2.2.2.2.1
  exact (h g).measurable

/-- Coordinates of a position array are Borel. -/
theorem pmz_coord (g : Geometry) {N : ℕ} (k : Fin N) :
    Measurable (fun X : Fin N → Position g => (X k).val) :=
  measurable_subtypeVal.comp (measurable_pi_apply k)

/-- Coordinates of a configuration are Borel. -/
theorem pmz_cfg_pos (g : Geometry) {N : ℕ} (k : Fin N) :
    Measurable (fun Y : Config g N => (Y k).1.val) :=
  measurable_subtypeVal.comp ((measurable_fst).comp (measurable_pi_apply k))

/-- Velocities of a configuration are Borel. -/
theorem pmz_cfg_vel (g : Geometry) {N : ℕ} (k : Fin N) :
    Measurable (fun Y : Config g N => (Y k).2) :=
  measurable_snd.comp (measurable_pi_apply k)

/-- `configPos` is Borel as a map into position arrays. -/
theorem pmz_configPos (g : Geometry) (N : ℕ) : Measurable (fun Y : Config g N => configPos Y) :=
  measurable_pi_iff.mpr (fun k => measurable_fst.comp (measurable_pi_apply k))

/-- `pairDist` on position arrays is Borel. -/
theorem pmz_pairDist_pos (g : Geometry) (N : ℕ) (i j : Fin N) :
    Measurable (fun X : Fin N → Position g => pairDist g X i j) := by
  have hpair : Measurable (fun X : Fin N → Position g => ((X i).val, (X j).val)) :=
    (pmz_coord g i).prodMk (pmz_coord g j)
  unfold pairDist
  exact Measurable.comp (g := fun p : Pos × Pos => distance g p.1 p.2)
    (f := fun X : Fin N → Position g => ((X i).val, (X j).val)) (pmz_dist_meas g) hpair

/-- `pairDist` of a configuration is Borel. -/
theorem pmz_pairDist_cfg (g : Geometry) (N : ℕ) (i j : Fin N) :
    Measurable (fun Y : Config g N => pairDist g (configPos Y) i j) := by
  have hpair : Measurable (fun Y : Config g N => ((Y i).1.val, (Y j).1.val)) :=
    (pmz_cfg_pos g i).prodMk (pmz_cfg_pos g j)
  unfold pairDist configPos
  exact Measurable.comp (g := fun p : Pos × Pos => distance g p.1 p.2)
    (f := fun Y : Config g N => ((Y i).1.val, (Y j).1.val)) (pmz_dist_meas g) hpair

/-- `relEnergy` of a configuration is Borel. -/
theorem pmz_relEnergy (g : Geometry) (s : Sign) (N : ℕ) (i j : Fin N) :
    Measurable (fun Y : Config g N => relEnergy g s Y i j) := by
  unfold relEnergy
  have hw : Measurable (fun Y : Config g N => (Y i).2 - (Y j).2) :=
    (pmz_cfg_vel g i).sub (pmz_cfg_vel g j)
  have hn : Measurable (fun Y : Config g N => ‖(Y i).2 - (Y j).2‖) := hw.norm
  have hv : Measurable (fun Y : Config g N => ‖(Y i).2 - (Y j).2‖ ^ 2 / 4) :=
    (hn.pow_const 2).div_const 4
  have hd : Measurable (fun Y : Config g N => (s.val * q N) / pairDist g (configPos Y) i j) :=
    Measurable.div measurable_const (pmz_pairDist_cfg g N i j)
  exact Measurable.sub hv hd

/-- Pairs of indices as a finite union: `{Y | TwoClosePairs g (configPos Y)}` is Borel. -/
theorem pmz_twoClose (g : Geometry) (N : ℕ) :
    MeasurableSet {Y : Config g N | TwoClosePairs g (configPos Y)} := by
  unfold TwoClosePairs
  simp only [setOf_exists, setOf_and]
  refine MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun j =>
    MeasurableSet.iUnion fun k => MeasurableSet.iUnion fun l => ?_
  exact (MeasurableSet.const _).inter (((MeasurableSet.const _).inter
    (((MeasurableSet.const _).inter ((measurableSet_le (pmz_pairDist_cfg g N i j)
      measurable_const).inter (measurableSet_le (pmz_pairDist_cfg g N k l) measurable_const))))))

/-- The complement of `TwoClosePairs` is Borel. -/
theorem pmz_not_twoClose (g : Geometry) (N : ℕ) :
    MeasurableSet {Y : Config g N | ¬ TwoClosePairs g (configPos Y)} :=
  (pmz_twoClose g N).compl

/-- A set `{a | p → a ∈ S}` with `S` Borel is Borel (for a fixed proposition `p`). -/
theorem pmz_imp_set {α : Type*} [MeasurableSpace α] (p : Prop) {S : Set α} (hS : MeasurableSet S) :
    MeasurableSet {a : α | p → a ∈ S} := by
  by_cases hp : p
  · simpa [hp] using hS
  · simp [hp]

/-- `InstRestr` is Borel. -/
theorem pmz_instRestr (g : Geometry) (s : Sign) (N : ℕ) :
    MeasurableSet {Y : Config g N | InstRestr g s Y} := by
  unfold InstRestr
  have key : {Y : Config g N | ∀ i j : Fin N, i ≠ j → -1 < relEnergy g s Y i j} =
      ⋂ i, ⋂ j, {Y : Config g N | i ≠ j → -1 < relEnergy g s Y i j} := by
    ext Y; simp
  have hset : {Y : Config g N | ¬ TwoClosePairs g (configPos Y) ∧
      ∀ i j : Fin N, i ≠ j → -1 < relEnergy g s Y i j} =
      {Y : Config g N | ¬ TwoClosePairs g (configPos Y)} ∩
        ⋂ i, ⋂ j, {Y : Config g N | i ≠ j → -1 < relEnergy g s Y i j} := by
    rw [← key]; ext Y; simp
  rw [hset]
  refine (pmz_not_twoClose g N).inter (MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => ?_)
  exact pmz_imp_set _ (measurableSet_lt measurable_const (pmz_relEnergy g s N i j))

/-- `jKernel` is Borel. -/
theorem pmz_jKernel (g : Geometry) (N : ℕ) : Measurable (jKernel g N) := by
  have hd := ballDistance_meas g
  unfold jKernel
  fun_prop

/-- `Jval` (on position arrays) is Borel. -/
theorem pmz_Jval (g : Geometry) (N : ℕ) : Measurable (fun X : Fin N → Position g => Jval g X) := by
  unfold Jval
  refine Measurable.const_mul ?_ _
  refine Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ => ?_
  exact (pmz_jKernel g N).comp ((pmz_coord g i).sub (pmz_coord g j))

/-- `Jlive` (on configurations) is Borel. -/
theorem pmz_Jlive (g : Geometry) (N : ℕ) : Measurable (Jlive g : Config g N → ℝ) := by
  unfold Jlive Jval configPos
  refine Measurable.const_mul ?_ _
  refine Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ => ?_
  exact (pmz_jKernel g N).comp ((pmz_cfg_pos g i).sub (pmz_cfg_pos g j))

/-- `Sfun` (on position arrays) is Borel. -/
theorem pmz_Sfun (g : Geometry) (N : ℕ) : Measurable (fun X : Fin N → Position g => Sfun g X) := by
  unfold Sfun
  refine measurable_const.max (Measurable.iSup fun i => Measurable.iSup fun j => ?_)
  refine Measurable.ite (MeasurableSet.const _) ?_ measurable_const
  exact measurable_const.div (pmz_pairDist_pos g N i j)

/-- `Sfun` (on configurations) is Borel. -/
theorem pmz_Sfun_cfg (g : Geometry) (N : ℕ) : Measurable (fun Y : Config g N => Sfun g (configPos Y)) := by
  unfold Sfun configPos
  refine measurable_const.max (Measurable.iSup fun i => Measurable.iSup fun j => ?_)
  refine Measurable.ite (MeasurableSet.const _) ?_ measurable_const
  exact measurable_const.div (pmz_pairDist_cfg g N i j)

end ThermalChaos.StopProofs
