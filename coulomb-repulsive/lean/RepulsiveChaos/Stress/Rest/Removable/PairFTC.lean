module
public import RepulsiveChaos.Stress.Rest.Removable.BumpFlow
public import RepulsiveChaos.Stress.Chord.Calculus
public import RepulsiveChaos.Stress.Chord.Gap
public import RepulsiveChaos.Stress.Chord.Paths
public import RepulsiveChaos.Stress.Chord.CorrectionDeriv

/-! # Removable work: one fundamental theorem of calculus per (bump, label) pair (blueprint `R5`).

For a label `i` with trajectory `(x, v)` of `StressData` and a bump centred at `cb`, the function
`s ↦ positiveBump (freeCoordinate Tn s (x s, v s) - cb)` is absolutely continuous on `[0, T]` and its a.e. derivative is the
velocity-direction derivative in the direction `dimAccel`. Hence on `[c, r] ⊆ [0, T]` the increment is an integral. -/

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [RepulsiveChaos.ProfileFamily]
namespace RepulsiveChaos
open MeasureTheory Set
open RepulsiveChaos.StressChord

set_option maxHeartbeats 1000000 in
/-- The bump composed with the trajectory is absolutely continuous on `[0, T]`. -/
theorem bumpTraj_ac {n : ℕ} {p : StressParams} {a : StressPaths n} (ha : StressData p a)
    (Tn : ℝ) (hTn : Tn ≠ 0) (cb : Phase) (i : Fin n) :
    AbsolutelyContinuousOnInterval
      (fun s => positiveBump (freeCoordinate Tn s (a.x s i, a.v s i) - cb)) 0 p.T := by
  have hT0 : 0 ≤ p.T := ha.valid.2.2.1
  have hγ : IntervalIntegrable (fun t => dimAccel p a t i) volume 0 p.T :=
    dimAccel_intervalIntegrable ha ⟨hT0, le_rfl⟩ i
  have hrep : ∀ t ∈ Icc (0:ℝ) p.T, a.v t i = a.v 0 i + ∫ s in (0:ℝ)..t, dimAccel p a s i := by
    intro t ht
    rw [ha.vel_ode i t ht, integral_Icc_zero_eq (fun u => dimAccel p a u i) ht.1]
  have hvAC : AbsolutelyContinuousOnInterval (fun t => a.v t i) 0 p.T :=
    ac_of_integral_repr hT0 hγ (fun t ht => hrep t ht)
  have hvcont : ContinuousOn (fun t => a.v t i) (Icc 0 p.T) := by
    have h := hvAC.uniformContinuousOn.continuousOn
    rwa [uIcc_of_le hT0] at h
  have hxcont : ContinuousOn (fun t => a.x t i) (Icc 0 p.T) :=
    fun t ht => (ha.pos_ode i t ht).continuousWithinAt
  have hvint : IntervalIntegrable (fun t => a.v t i) volume 0 p.T :=
    ContinuousOn.intervalIntegrable (by rw [uIcc_of_le hT0]; exact hvcont)
  have hxAC : AbsolutelyContinuousOnInterval (fun t => a.x t i) 0 p.T :=
    chord_ac_of_deriv hT0 hxcont
      (fun t ht => (ha.pos_ode i t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)) hvint
  have hpairAC : AbsolutelyContinuousOnInterval (fun t => (a.x t i, a.v t i)) 0 p.T :=
    ac_prod hT0 hxAC hvAC
  have hidAC : AbsolutelyContinuousOnInterval (fun t : ℝ => t) 0 p.T :=
    ac_of_integral_repr hT0 (intervalIntegrable_const (c := (1:ℝ))) (fun t _ => by simp)
  have htupAC : AbsolutelyContinuousOnInterval (fun t => (t, (a.x t i, a.v t i))) 0 p.T :=
    ac_prod hT0 hidAC hpairAC
  have hfc : ContDiff ℝ 1 (fun tz : ℝ × Phase => freeCoordinate Tn tz.1 tz.2 - cb) := by
    unfold freeCoordinate
    fun_prop
  have hbump : ContDiffOn ℝ 1 (fun tz : ℝ × Phase => positiveBump (freeCoordinate Tn tz.1 tz.2 - cb))
      univ :=
    ((positiveBump_contDiff.of_le (by norm_num)).comp hfc).contDiffOn
  have hfin := ac_comp_contDiffOn isOpen_univ hbump hT0 htupAC (fun _ _ => mem_univ _)
  exact hfin.congr (fun s _ => rfl)

/-- Increment of the bump along the trajectory of label `i`: an integral of the velocity-direction derivative
in the direction of `dimAccel`. -/
theorem bump_pair_ftc {n : ℕ} {p : StressParams} {a : StressPaths n} (ha : StressData p a)
    (Tn : ℝ) (hTn : Tn ≠ 0) (cb : Phase) (i : Fin n) {c r : ℝ}
    (hc : c ∈ Icc 0 p.T) (hr : r ∈ Icc 0 p.T) (hcr : c ≤ r) :
    positiveBump (freeCoordinate Tn r (a.x r i, a.v r i) - cb) =
      positiveBump (freeCoordinate Tn c (a.x c i, a.v c i) - cb) +
      ∫ t in Icc c r, fderiv ℝ (fun u : Pos => positiveBump (freeCoordinate Tn t (a.x t i, u) - cb))
        (a.v t i) (dimAccel p a t i) ∧
    IntervalIntegrable (fun t => fderiv ℝ (fun u : Pos => positiveBump (freeCoordinate Tn t (a.x t i, u) - cb))
        (a.v t i) (dimAccel p a t i)) volume c r := by
  have hT0 : 0 ≤ p.T := ha.valid.2.2.1
  have hγ : IntervalIntegrable (fun t => dimAccel p a t i) volume 0 p.T :=
    dimAccel_intervalIntegrable ha ⟨hT0, le_rfl⟩ i
  have hrep : ∀ t ∈ Icc (0:ℝ) p.T, a.v t i = a.v 0 i + ∫ s in (0:ℝ)..t, dimAccel p a s i := by
    intro t ht
    rw [ha.vel_ode i t ht, integral_Icc_zero_eq (fun u => dimAccel p a u i) ht.1]
  have hvd : ∀ᵐ t, t ∈ Ioo (0:ℝ) p.T → HasDerivAt (fun s => a.v s i) (dimAccel p a t i) t :=
    hasDerivAt_ae_of_integral_repr hγ (fun t ht => hrep t ht)
  have hAC := (bumpTraj_ac ha Tn hTn cb i).mono
    (by rw [uIcc_of_le hcr, uIcc_of_le hT0]; exact Icc_subset_Icc hc.1 hr.2)
  have hd : ∀ᵐ t, t ∈ Ioo c r → HasDerivAt
      (fun s => positiveBump (freeCoordinate Tn s (a.x s i, a.v s i) - cb))
      (fderiv ℝ (fun u : Pos => positiveBump (freeCoordinate Tn t (a.x t i, u) - cb))
        (a.v t i) (dimAccel p a t i)) t := by
    filter_upwards [hvd] with t ht hmem
    have hT : t ∈ Ioo (0:ℝ) p.T := ⟨lt_of_le_of_lt hc.1 hmem.1, lt_of_lt_of_le hmem.2 hr.2⟩
    have hx : HasDerivAt (fun s => a.x s i) (a.v t i) t :=
      (ha.pos_ode i t (Ioo_subset_Icc_self hT)).hasDerivAt (Icc_mem_nhds hT.1 hT.2)
    exact bumpTime_traj_hasDerivAt Tn cb t (fun s => a.x s i) (fun s => a.v s i) (dimAccel p a t i) hx
      (ht hT)
  have key := ac_ftc hcr hAC hd
  have e1 : ∫ t in Icc c r, fderiv ℝ (fun u : Pos => positiveBump (freeCoordinate Tn t (a.x t i, u) - cb))
        (a.v t i) (dimAccel p a t i) =
      ∫ t in c..r, fderiv ℝ (fun u : Pos => positiveBump (freeCoordinate Tn t (a.x t i, u) - cb))
        (a.v t i) (dimAccel p a t i) := by
    rw [intervalIntegral.integral_of_le hcr, integral_Icc_eq_integral_Ioc]
  refine ⟨?_, key.1⟩
  rw [e1, key.2]
  ring

end RepulsiveChaos
end
