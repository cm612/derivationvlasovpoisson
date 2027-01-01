module

public import VPFPChaos.Tracking.H2.GeneratorBase

/-!
# H2 sum reindexing tools

Elementary reindexings of sums over `Fin n` used when splitting retained and exterior
labels in the weighted forward identity.
-/

@[expose] public section

namespace VPFPChaos.Tracking.H2

open CoulombCutoff MeasureTheory Set

/-- The labels below `k` are the image of `Fin k` under `Fin.castLEEmb`. -/
lemma trkH2_filter_lt_eq_map_castLEEmb {n k : ℕ} (hk : k ≤ n) :
    (Finset.univ.filter (fun j : Fin n => j.val < k)) =
      (Finset.univ : Finset (Fin k)).map (Fin.castLEEmb hk) := by
  ext j
  constructor
  · intro hj
    rw [Finset.mem_filter] at hj
    rcases hj with ⟨_, hjlt⟩
    refine Finset.mem_map.mpr ⟨⟨j.val, hjlt⟩, Finset.mem_univ _, ?_⟩
    apply Fin.ext
    simp [Fin.castLEEmb_apply]
  · intro hj
    rcases Finset.mem_map.mp hj with ⟨i, _, rfl⟩
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, by simpa [Fin.castLEEmb_apply] using i.isLt⟩

/-- A sum over the inactive labels (`j < k`) reindexes over `Fin k`. -/
lemma trkH2_sum_inactive_eq_castLE {n k : ℕ} (hk : k ≤ n) (f : Fin n → ℝ) :
    (∑ j : Fin n, if ¬ k ≤ (j : ℕ) then f j else 0) =
      ∑ i : Fin k, f (Fin.castLE hk i) := by
  have hif : (∑ j : Fin n, if ¬ k ≤ (j : ℕ) then f j else 0) =
      ∑ j : Fin n, if j.val < k then f j else 0 := by
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hkj : k ≤ (j : ℕ)
    · have hnot : ¬ j.val < k := by omega
      simp [hkj, hnot]
    · have hlt : j.val < k := by omega
      simp [hkj, hlt]
  rw [hif, ← Finset.sum_filter, trkH2_filter_lt_eq_map_castLEEmb hk, Finset.sum_map]
  simp [Fin.castLEEmb_apply]

/-- A sum over an erased point equals the sum with an indicator `i ≠ j`. -/
lemma trkH2_sum_erase_eq_ite_ne {n : ℕ} {M : Type*} [AddCommMonoid M]
    (j : Fin n) (f : Fin n → M) :
    (∑ i ∈ Finset.univ.erase j, f i) =
      ∑ i : Fin n, if i ≠ j then f i else 0 := by
  rw [← Finset.sum_filter]
  refine Finset.sum_congr ?_ (fun _ _ => rfl)
  ext i
  simp [Finset.mem_erase]

end VPFPChaos.Tracking.H2
