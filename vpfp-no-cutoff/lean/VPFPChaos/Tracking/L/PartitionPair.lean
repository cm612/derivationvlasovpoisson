module

public import VPFPChaos.Tracking.L.Basic
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Algebra.Order.Chebyshev

/-!
# Block L: pair lower bound from a finite partition

This file proves the elementary Cauchy--Schwarz lower bound for the product probability
that two points are within distance `r`, starting from a finite measurable partition of a
set `Q` into pieces of diameter at most `r`.
-/

@[expose] public section

namespace VPFPChaos.Tracking

open CoulombCutoff MeasureTheory Set
open scoped NNReal ENNReal

/-- Cauchy--Schwarz on a finite partition: if `Q` is covered by `m > 0` measurable sets
`C k` of diameter at most `r`, then the `μ × μ` mass of pairs in `Q` at distance at most `r`
is at least `(μ Q)² / m`. -/
theorem trkL_pair_lower_of_cover {μ : Measure Pos} [IsFiniteMeasure μ] {m : ℕ} (hm : 0 < m)
    {Q : Set Pos} {r : ℝ} (C : Fin m → Set Pos)
    (hCmeas : ∀ k, MeasurableSet (C k)) (hCsub : ∀ k, C k ⊆ Q)
    (hcover : Q ⊆ ⋃ k, C k)
    (hdiam : ∀ k, ∀ x ∈ C k, ∀ y ∈ C k, ‖x - y‖ ≤ r) :
    (μ Q) ^ 2 / (m : ℝ≥0∞) ≤
      (μ.prod μ) {p : Pos × Pos | p.1 ∈ Q ∧ p.2 ∈ Q ∧ ‖p.1 - p.2‖ ≤ r} := by
  classical
  let D : Fin m → Set Pos := fun k =>
    C k \ ⋃ l ∈ Finset.univ.filter (fun l : Fin m => l < k), C l
  have hDmeas : ∀ k, MeasurableSet (D k) := by
    intro k
    refine (hCmeas k).diff ?_
    exact Finset.measurableSet_biUnion _ (fun l _ => hCmeas l)
  have hDsubC : ∀ k, D k ⊆ C k := fun k => Set.sdiff_subset
  have hDsubQ : ∀ k, D k ⊆ Q := fun k => (hDsubC k).trans (hCsub k)
  have hDdisj : Pairwise (Function.onFun Disjoint D) := by
    intro k l hkl
    rw [Function.onFun]
    rcases lt_or_gt_of_ne hkl with hlt | hgt
    · refine Set.disjoint_left.mpr fun x hx hx' => ?_
      have hxl : x ∈ ⋃ l' ∈ Finset.univ.filter (fun l' : Fin m => l' < l), C l' := by
        refine Set.mem_iUnion.2 ⟨k, ?_⟩
        refine Set.mem_iUnion.2 ⟨by simp [hlt], ?_⟩
        exact hDsubC k hx
      exact (hx'.2 hxl)
    · refine Set.disjoint_left.mpr fun x hx hx' => ?_
      have hxk : x ∈ ⋃ l' ∈ Finset.univ.filter (fun l' : Fin m => l' < k), C l' := by
        refine Set.mem_iUnion.2 ⟨l, ?_⟩
        refine Set.mem_iUnion.2 ⟨by simp [hgt], ?_⟩
        exact hDsubC l hx'
      exact (hx.2 hxk)
  have hDcover : Q ⊆ ⋃ k, D k := by
    intro x hx
    obtain ⟨k0, hk0⟩ := Set.mem_iUnion.mp (hcover hx)
    let S : Finset (Fin m) := Finset.univ.filter (fun l : Fin m => x ∈ C l)
    have hSne : S.Nonempty := ⟨k0, by simp [S, hk0]⟩
    refine Set.mem_iUnion.2 ⟨S.min' hSne, ?_⟩
    have hminmem : S.min' hSne ∈ S := Finset.min'_mem S hSne
    refine ⟨(Finset.mem_filter.mp hminmem).2, ?_⟩
    simp only [Set.mem_iUnion, exists_prop, not_exists, not_and]
    intro l hl hxl
    have hle : S.min' hSne ≤ l := Finset.min'_le S l (by simp [S, hxl])
    exact (not_lt_of_ge hle) (by simpa using hl)
  have hDunion : (⋃ k, D k) = Q := by
    apply Set.Subset.antisymm
    · exact Set.iUnion_subset hDsubQ
    · exact hDcover
  let E : Set (Pos × Pos) := {p : Pos × Pos | p.1 ∈ Q ∧ p.2 ∈ Q ∧ ‖p.1 - p.2‖ ≤ r}
  have hunion_le : ⋃ k : Fin m, D k ×ˢ D k ⊆ E := by
    intro p hp
    obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hp
    rcases hk with ⟨hp1, hp2⟩
    refine ⟨hDsubQ k hp1, hDsubQ k hp2, ?_⟩
    exact hdiam k p.1 (hDsubC k hp1) p.2 (hDsubC k hp2)
  have hrect_disj : Pairwise (Function.onFun Disjoint (fun k : Fin m => D k ×ˢ D k)) := by
    intro k l hkl
    rw [Function.onFun]
    refine Set.disjoint_left.mpr fun p hk hl => ?_
    rcases hk with ⟨hk1, _⟩
    rcases hl with ⟨hl1, _⟩
    exact Set.disjoint_left.mp (hDdisj hkl) hk1 hl1
  have hrect_meas : ∀ k, MeasurableSet (D k ×ˢ D k) := fun k =>
    (hDmeas k).prod (hDmeas k)
  have hmeasure_union : (μ.prod μ) (⋃ k : Fin m, D k ×ˢ D k) = ∑ k, (μ (D k)) ^ 2 := by
    rw [measure_iUnion hrect_disj hrect_meas]
    simp only [tsum_fintype]
    congr with k
    rw [Measure.prod_prod, sq]
  have hsum_le : ∑ k : Fin m, (μ (D k)) ^ 2 ≤ (μ.prod μ) E := by
    rw [← hmeasure_union]
    exact measure_mono hunion_le
  -- Cauchy--Schwarz in real measure
  have hunion_measure : μ Q = ∑ k : Fin m, μ (D k) := by
    rw [← hDunion, measure_iUnion hDdisj hDmeas]
    simp
  have hQreal_sum : ∑ k : Fin m, μ.real (D k) = μ.real Q := by
    calc ∑ k : Fin m, μ.real (D k)
        = ∑ k : Fin m, (μ (D k)).toReal := by simp [measureReal_def]
      _ = (∑ k : Fin m, μ (D k)).toReal := by
          rw [ENNReal.toReal_sum (fun k _ => measure_ne_top μ (D k))]
      _ = (μ Q).toReal := by rw [← hunion_measure]
      _ = μ.real Q := by rw [measureReal_def]
  have hcs : (μ.real Q) ^ 2 ≤ (m : ℝ) * ∑ k : Fin m, (μ.real (D k)) ^ 2 := by
    rw [← hQreal_sum]
    have h := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin m)))
      (f := fun k => μ.real (D k))
    simpa using h
  have hreal_le : (μ.real Q) ^ 2 / (m : ℝ) ≤ ∑ k : Fin m, (μ.real (D k)) ^ 2 := by
    have hmpos : (0 : ℝ) < m := by exact_mod_cast hm
    rw [div_le_iff₀ hmpos]
    nlinarith
  have hsumENN : ∑ k : Fin m, (μ (D k)) ^ 2
      = ENNReal.ofReal (∑ k : Fin m, (μ.real (D k)) ^ 2) := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun k _ => sq_nonneg _)]
    congr with k
    have hDk_eq : μ (D k) = ENNReal.ofReal (μ.real (D k)) := by
      rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top μ (D k))]
    rw [hDk_eq, ENNReal.ofReal_pow (measureReal_nonneg)]
  have hQENN : μ Q = ENNReal.ofReal (μ.real Q) := by
    rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top μ Q)]
  have hENN_le : (μ Q) ^ 2 / (m : ℝ≥0∞)
      ≤ ENNReal.ofReal (∑ k : Fin m, (μ.real (D k)) ^ 2) := by
    rw [hQENN, ← ENNReal.ofReal_pow (measureReal_nonneg)]
    rw [← ENNReal.ofReal_natCast m]
    rw [← ENNReal.ofReal_div_of_pos (by exact_mod_cast hm : (0 : ℝ) < m)]
    exact ENNReal.ofReal_le_ofReal hreal_le
  calc (μ Q) ^ 2 / (m : ℝ≥0∞)
      ≤ ENNReal.ofReal (∑ k : Fin m, (μ.real (D k)) ^ 2) := hENN_le
    _ = ∑ k : Fin m, (μ (D k)) ^ 2 := hsumENN.symm
    _ ≤ (μ.prod μ) E := hsum_le

end VPFPChaos.Tracking
