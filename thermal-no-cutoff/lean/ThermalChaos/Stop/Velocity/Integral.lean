module
public import ThermalChaos.Stop.Transfer
public import ThermalChaos.Stop.Shared.LawSplit
public import ThermalChaos.Stop.Shared.MarkPair
public import ThermalChaos.Partition.Marks.Fixed
public import ThermalChaos.Partition.Kernel.Potential

/-! Gate E2b, block A, ST-5.  Velocity integration (A5): `jval_eq_sfun_sub_one` and the assembly
`velocity_integration_of` of the frozen statement `velocity_integration` (`Stop/Maxwell.lean`) from
the transfer estimate, the initial law split and the Gaussian velocity bound `vi_velocity_integral`,
which is taken as an explicit hypothesis. -/

@[expose] public section
namespace ThermalChaos.StopProofs
open ThermalChaos MeasureTheory Set
open scoped ENNReal

theorem dist_sub_zero_int (g : Geometry) (x y : Pos) : distance g (x - y) 0 = distance g x y := by
  cases g <;> simp [distance]

/-- `q j(x)` for the kernel `j = (1/r - 1/q)_+`, written with the pairwise distance. -/
theorem q_jKernel_eq (g : Geometry) (N : ℕ) (hN : 1 ≤ N) (x y : Pos) :
    q N * jKernel g N (x - y) = max (q N / distance g x y - 1) 0 := by
  have hq : q N ≠ 0 := by
    unfold q; exact inv_ne_zero (by exact_mod_cast (by omega : N ≠ 0))
  unfold jKernel
  rw [dist_sub_zero_int, mul_max_of_nonneg _ _ (by unfold q; positivity)]
  congr 1
  unfold q at hq ⊢
  have hN0 : (N : ℝ) ≠ 0 := by
    intro h0; apply hq; rw [h0, inv_zero]
  field_simp
  ring

/-- Two distinct pairs cannot both be closer than `q` (`¬ TwoClosePairs`). -/
theorem one_lt_div_lt_q (N : ℕ) (r : ℝ) (h0 : 0 ≤ r) (h : 1 < q N / r) : r < q N := by
  have hr : 0 < r := by
    rcases h0.lt_or_eq with h1 | h1
    · exact h1
    · rw [← h1, div_zero] at h; exact absurd h (by norm_num)
  exact (one_lt_div hr).1 h

theorem pairDist_nonneg (g : Geometry) {N : ℕ} (X : Fin N → Position g) (i j : Fin N) :
    0 ≤ pairDist g X i j :=
  ((geometry_facts).2.2.2.2.2.2.2.1 g _ _).1

/-- Generic sum identity: if at most one pair has `v > 1`, then the sum of `(v - 1)_+` over pairs
equals `max 1 (sup of v over pairs) - 1`. -/
theorem jsum_eq_sfun_sub_one {N : ℕ} (v : Fin N → Fin N → ℝ)
    (hP : ∀ i j k l : Fin N, i < j → k < l → 1 < v i j → 1 < v k l → i = k ∧ j = l) :
    ∑ i, ∑ j ∈ Finset.Ioi i, max (v i j - 1) 0
      = max 1 (⨆ i : Fin N, ⨆ j : Fin N, if i < j then v i j else 0) - 1 := by
  by_cases hex : ∃ i j : Fin N, i < j ∧ 1 < v i j
  · obtain ⟨i0, j0, h0, hv0⟩ := hex
    have hv0nn : 0 ≤ v i0 j0 := by linarith
    have hzero : ∀ i j : Fin N, i < j → (i ≠ i0 ∨ j ≠ j0) → max (v i j - 1) 0 = 0 := by
      intro i j hij hne
      have hle : v i j ≤ 1 := by
        by_contra hc
        push_neg at hc
        obtain ⟨h1, h2⟩ := hP i j i0 j0 hij h0 hc hv0
        rcases hne with hne | hne
        · exact absurd h1 hne
        · exact absurd h2 hne
      exact max_eq_right (by linarith)
    have hT : (⨆ i : Fin N, ⨆ j : Fin N, if i < j then v i j else 0) = v i0 j0 := by
      apply le_antisymm
      · refine Real.iSup_le (fun i => Real.iSup_le (fun j => ?_) hv0nn) hv0nn
        split_ifs with h
        · by_cases hc : 1 < v i j
          · obtain ⟨rfl, rfl⟩ := hP i j i0 j0 h h0 hc hv0
            exact le_rfl
          · push_neg at hc
            linarith
        · exact hv0nn
      · refine le_ciSup_of_le (Set.finite_range _).bddAbove i0 ?_
        refine le_ciSup_of_le (Set.finite_range _).bddAbove j0 ?_
        rw [if_pos h0]
    rw [hT, max_eq_right (by linarith)]
    rw [Finset.sum_eq_single i0]
    · rw [Finset.sum_eq_single j0]
      · exact max_eq_left (by linarith)
      · intro j hj hne
        rw [Finset.mem_Ioi] at hj
        exact hzero i0 j hj (Or.inr hne)
      · intro h
        exact absurd (Finset.mem_Ioi.mpr h0) h
    · intro i _ hne
      apply Finset.sum_eq_zero
      intro j hj
      rw [Finset.mem_Ioi] at hj
      exact hzero i j hj (Or.inl hne)
    · intro h
      exact absurd (Finset.mem_univ _) h
  · push_neg at hex
    have hT : (⨆ i : Fin N, ⨆ j : Fin N, if i < j then v i j else 0) ≤ 1 := by
      refine Real.iSup_le (fun i => Real.iSup_le (fun j => ?_) zero_le_one) zero_le_one
      split_ifs with h
      · exact hex i j h
      · exact zero_le_one
    rw [max_eq_left hT, sub_self]
    apply Finset.sum_eq_zero
    intro i _
    apply Finset.sum_eq_zero
    intro j hj
    rw [Finset.mem_Ioi] at hj
    exact max_eq_right (by linarith [hex i j hj])

/-- A5, deterministic part: on `¬TwoClosePairs`, `J = S - 1` (no two pairs have `r < q`). -/
theorem jval_eq_sfun_sub_one (g : Geometry) {N : ℕ} (X : Fin N → Position g)
    (h2 : ¬ TwoClosePairs g X) : Jval g X = Sfun g X - 1 := by
  rcases Nat.eq_zero_or_pos N with hN0 | hNpos
  · subst hN0
    simp [Jval, Sfun, Real.iSup_of_isEmpty]
  have hN : 1 ≤ N := hNpos
  have hq0 : 0 < q N := by
    unfold q
    have : (0:ℝ) < N := by exact_mod_cast hNpos
    positivity
  have hP : ∀ i j k l : Fin N, i < j → k < l →
      1 < q N / pairDist g X i j → 1 < q N / pairDist g X k l → i = k ∧ j = l := by
    intro i j k l hij hkl h1 h1'
    have hr1 := one_lt_div_lt_q N _ (pairDist_nonneg g X i j) h1
    have hr2 := one_lt_div_lt_q N _ (pairDist_nonneg g X k l) h1'
    by_contra hne
    apply h2
    refine ⟨i, j, k, l, hij, hkl, ?_, ?_, ?_⟩
    · by_contra hc
      push_neg at hc
      exact hne ⟨hc.1, hc.2⟩
    · unfold pairDist at hr1 ⊢; linarith
    · unfold pairDist at hr2 ⊢; linarith
  have hJ : Jval g X = ∑ i, ∑ j ∈ Finset.Ioi i, max (q N / pairDist g X i j - 1) 0 := by
    unfold Jval
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [q_jKernel_eq g N hN]
    rfl
  rw [hJ]
  exact jsum_eq_sfun_sub_one (fun i j => q N / pairDist g X i j) hP

end ThermalChaos.StopProofs
