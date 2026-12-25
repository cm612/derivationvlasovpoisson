module
public import RepulsiveChaos.Stress.Rest.Removable.PairFTC
public import RepulsiveChaos.Stress.Rest.Removable.JumpCount
public import RepulsiveChaos.Stress.Rest.Removable.Defs

/-! # Removable work: removed value and entry times (blueprint `R5`, nominal form).

`nominalRemovableMajorant Tn b` is the majorant of `removableTest` with free coordinate `Tn` (`Tn = p.T` gives
`removableMajorant`). `nominalRemovedValue Tn p a m b α` is the bump `α` summed over the labels present at its removal.
`entryTime p m i` is the first time in `[0, T]` at which label `i` is present. -/

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [RepulsiveChaos.ProfileFamily]
namespace RepulsiveChaos
open MeasureTheory Set

/-- Majorant of the removable test with free coordinate scale `Tn`. -/
noncomputable def nominalRemovableMajorant (Tn : ℝ) (b : RemovableBumps) (tz : ℝ × Phase) : ℝ :=
  ∑ i, if tz.1 < b.removal i then positiveBump (freeCoordinate Tn tz.1 tz.2 - b.center i) else 0

/-- Removed value of the nominal majorant at the removal of bump `α`. -/
noncomputable def nominalRemovedValue {n : ℕ} (Tn : ℝ) (p : StressParams) (a : StressPaths n)
    (m : ℝ → Finset (Fin n)) (b : RemovableBumps) (α : Fin b.m) : ℝ :=
  ∑ i ∈ m (b.removal α), positiveBump (freeCoordinate Tn (b.removal α)
    (a.x (b.removal α) i, a.v (b.removal α) i) - b.center α)

/-- First time in `[0, T]` at which label `i` is present. -/
noncomputable def entryTime {n : ℕ} (p : StressParams) (m : ℝ → Finset (Fin n)) (i : Fin n) : ℝ :=
  sInf {t | t ∈ Icc 0 p.T ∧ i ∈ m t}

theorem entryTime_nonneg {n : ℕ} (p : StressParams) (m : ℝ → Finset (Fin n)) (i : Fin n) :
    0 ≤ entryTime p m i :=
  Real.sInf_nonneg (fun _ hx => hx.1.1)

/-- If label `i` is present at `t ∈ [0, T]`, the entry time is at most `t`. -/
theorem entryTime_le {n : ℕ} (p : StressParams) (m : ℝ → Finset (Fin n)) {i : Fin n} {t : ℝ}
    (ht : t ∈ Icc 0 p.T) (hit : i ∈ m t) : entryTime p m i ≤ t :=
  csInf_le ⟨0, fun _ hx => hx.1.1⟩ ⟨ht, hit⟩

/-- Strictly between the entry time and a presence time `r` the label is present. -/
theorem present_of_entry_lt {n : ℕ} {p : StressParams} {m : ℝ → Finset (Fin n)} (hm : GrowingList p m)
    {i : Fin n} {r t : ℝ} (hr : r ∈ Icc 0 p.T) (hi : i ∈ m r)
    (ht : t ∈ Icc 0 p.T) (hlo : entryTime p m i < t) (hhi : t < r) : i ∈ m t := by
  have hne : ({t | t ∈ Icc 0 p.T ∧ i ∈ m t} : Set ℝ).Nonempty := ⟨r, hr, hi⟩
  obtain ⟨s, hs, hst⟩ := exists_lt_of_csInf_lt hne hlo
  exact hm.1 s t hs.1 ht hst.le hs.2

/-- Entry-time lemma for the removal identity: the integrand of the pair identity is the indicator of
`{t | t < r ∧ i ∈ m t}` on `[0, T]`, which equals the indicator of `[c, r]` up to the two endpoints. -/
theorem removal_pair_identity {n : ℕ} {p : StressParams} {a : StressPaths n} (ha : StressData p a)
    {m : ℝ → Finset (Fin n)} (hm : GrowingList p m) (Tn : ℝ) (hTn : Tn ≠ 0) (cb : Phase) (i : Fin n)
    {r : ℝ} (hr : r ∈ Icc 0 p.T) (hi : i ∈ m r) :
    positiveBump (freeCoordinate Tn r (a.x r i, a.v r i) - cb) =
      positiveBump (freeCoordinate Tn (entryTime p m i) (a.x (entryTime p m i) i, a.v (entryTime p m i) i) - cb) +
      ∫ t in Icc 0 p.T, (if t < r ∧ i ∈ m t then
        fderiv ℝ (fun u : Pos => positiveBump (freeCoordinate Tn t (a.x t i, u) - cb)) (a.v t i) (dimAccel p a t i)
        else 0) := by
  set c := entryTime p m i with hcdef
  have hT0 : 0 ≤ p.T := ha.valid.2.2.1
  have hc0 : 0 ≤ c := entryTime_nonneg p m i
  have hcr : c ≤ r := entryTime_le p m hr hi
  have hc : c ∈ Icc 0 p.T := ⟨hc0, hcr.trans hr.2⟩
  obtain ⟨hpair, hint⟩ := bump_pair_ftc ha Tn hTn cb i hc hr hcr
  rw [hpair]
  congr 1
  have hcongr : (∫ t in Icc 0 p.T, (if t < r ∧ i ∈ m t then
      fderiv ℝ (fun u : Pos => positiveBump (freeCoordinate Tn t (a.x t i, u) - cb)) (a.v t i) (dimAccel p a t i)
      else 0)) = ∫ t in Icc 0 p.T, (Icc c r).indicator (fun t =>
        fderiv ℝ (fun u : Pos => positiveBump (freeCoordinate Tn t (a.x t i, u) - cb)) (a.v t i) (dimAccel p a t i)) t := by
    refine setIntegral_congr_ae measurableSet_Icc ?_
    filter_upwards [Measure.ae_ne volume c, Measure.ae_ne volume r] with x hxc hxr hx
    by_cases h1 : x < r ∧ i ∈ m x
    · have hxI : x ∈ Icc c r := ⟨entryTime_le p m hx h1.2, h1.1.le⟩
      simp [h1, hxI]
    · have hxI : x ∉ Icc c r := by
        intro hxI
        apply h1
        have hlo : c < x := lt_of_le_of_ne hxI.1 (Ne.symm hxc)
        have hhi : x < r := lt_of_le_of_ne hxI.2 hxr
        exact ⟨hhi, present_of_entry_lt hm hr hi hx hlo hhi⟩
      simp [h1, hxI]
  rw [hcongr, setIntegral_indicator measurableSet_Icc,
    Set.inter_eq_right.mpr (Icc_subset_Icc hc0 hr.2)]

end RepulsiveChaos
end
