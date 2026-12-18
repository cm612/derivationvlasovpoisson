module

public import CoulombCutoff.Long.S5Paths.SecondTransferAux
public import CoulombCutoff.Long.S5Paths.MultiplicityAux

/-!
# rev3 §5.5: auxiliary facts for the third-particle estimate (node B.5.10)

Auxiliary file for `third_particle_of_estimates` and `third_particle_det` (`ProofPaths.lean`,
rev3 L1806-1918, L1976-2016).

* `thirdAux_Fnet_ge_one`, `thirdAux_Dstar_pos`, `thirdAux_extLevel_pos`: the truncation levels
  `D_* = L^{0.005}(F + N K W (l + Hξ)² min(U³,1))` and `L^{0.005}(F + L^{x} min(1, U/W))` (the
  unfolded `extSecondLevel`) are positive (`F ≥ 1`).
* `thirdAux_Dstar_le`, `thirdAux_extLevel_le`: passing to the grid test `(w̄, l̄)` changes the
  levels by a factor `≤ 3`.
* `secondBadSetLvl_anti`: the exceptional set of the second estimate decreases when its constant
  increases (for a nonnegative level), so one constant serves the two levels.
* `thirdAux_pair_count`, `thirdAux_pigeonhole`: the double counting of L1884-1893 (pairs with
  `k ∈ I` by the multiplicity on the intervals of length `K`; pairs with `k ∉ I` on the grid
  intervals of length `K̄ ≤ K`, each meeting two intervals of length `K`, by the truncated second
  estimate) and the choice of `I` (L1910-1912).
* The leaves of `third_particle_det`: `third_restart` (stability from a grid start),
  `third_grid` (the grid test), `third_ext_level` (the extended multiplicity level),
  `third_cost_large` (`W > V 2^N` is trivial), `third_cost_std`, `third_cost_ext` (the exponent
  arithmetic of L1894-1908, L1964-1974, L2011-2015: the linear exponent inequalities
  `thirdAux_expo(4,8)`, their power form `thirdAux_atoms`, and the term-by-term bounds
  `thirdAux_A_std/ext`, `thirdAux_B1`, `thirdAux_B2_std/ext`).

Differs from the paper: the second estimate is applied on a grid of tests `W̄ = V 2^m`,
`l̄ = min(ε 2^j, b)` and on the smaller intervals of length `K̄ = K(w̄)` (the start of an interval
moves with `w`), at the cost of a factor `≤ 3` in the levels and of two intervals of length `K` per
interval of length `K̄`; in the extended range with `h < 3`, `l ≥ Hξ` the level `D_*` is kept (its
multiplicity term costs `L^{0.01+z_*} Hb/ξ`) instead of the paper's trivial multiplicity `n`.

Main declarations: `thirdAux_pair_count`, `thirdAux_pigeonhole`, `secondBadSetLvl_anti`,
`ThirdRestartStatement`, `ThirdGridStatement`, `ThirdExtLevelStatement`,
`ThirdCostLargeStatement`, `ThirdCostStdStatement`, `ThirdCostExtStatement` and their proofs.
-/

@[expose] public section

namespace CoulombCutoff

/-- `0 ≤ η = (N ε)^{-1/2}`. -/
theorem thirdAux_eta_nonneg (β : ℝ) (N : ℕ) : 0 ≤ etaScale β N :=
  Real.rpow_nonneg (mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)) _

/-- `0 ≤ L^x`. -/
theorem thirdAux_lpow_nonneg (N : ℕ) (x : ℝ) : 0 ≤ lScale N ^ x :=
  Real.rpow_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) _

/-- `0 < L^x` for `N ≥ 1`. -/
theorem thirdAux_lpow_pos {N : ℕ} (hN : 1 ≤ N) (x : ℝ) : 0 < lScale N ^ x :=
  Real.rpow_pos_of_pos (Real.rpow_pos_of_pos (by exact_mod_cast hN) _) _

/-- `F = 1 + Kη/(Hξ) ≥ 1` (for `H ≥ 0`). -/
theorem thirdAux_Fnet_ge_one (r : PathRange) (β : ℝ) (N : ℕ) {H : ℝ} (hH : 0 ≤ H) (U w : ℝ) :
    1 ≤ r.Fnet β N H U w := by
  unfold PathRange.Fnet
  have hK : 0 ≤ r.Ksc N H U w := thirdAux_lpow_nonneg N _
  have hxi : 0 ≤ r.xi β N H U :=
    mul_nonneg (thirdAux_eta_nonneg β N) (thirdAux_lpow_nonneg N _)
  have : 0 ≤ r.Ksc N H U w * etaScale β N / (H * r.xi β N H U) :=
    div_nonneg (mul_nonneg hK (thirdAux_eta_nonneg β N)) (mul_nonneg hH hxi)
  linarith

/-- `D_* > 0` for `N ≥ 1`, `H, U ≥ 0`. -/
theorem thirdAux_Dstar_pos (r : PathRange) (β : ℝ) {N : ℕ} (hN : 1 ≤ N) {H U : ℝ} (hH : 0 ≤ H)
    (hU : 0 ≤ U) (w l : ℝ) : 0 < r.Dstar β N H U w l := by
  unfold PathRange.Dstar
  have hF := thirdAux_Fnet_ge_one r β N hH U w
  have hK : 0 ≤ r.Ksc N H U w := thirdAux_lpow_nonneg N _
  have hW : 0 ≤ lScale N ^ (-w) := thirdAux_lpow_nonneg N _
  have hm : 0 ≤ min (U ^ 3) 1 := le_min (pow_nonneg hU 3) zero_le_one
  have h2 : 0 ≤ (N : ℝ) * r.Ksc N H U w * lScale N ^ (-w) * (l + H * r.xi β N H U) ^ 2 *
      min (U ^ 3) 1 := by
    have := Nat.cast_nonneg (α := ℝ) N
    positivity
  exact mul_pos (thirdAux_lpow_pos hN _) (by linarith)

/-- The unfolded `extSecondLevel` `L^{0.005}(F + L^x min(1, U/W)) > 0` for `N ≥ 1`, `H, U ≥ 0`. -/
theorem thirdAux_extLevel_pos (r : PathRange) (β : ℝ) {N : ℕ} (hN : 1 ≤ N) {H U : ℝ}
    (hH : 0 ≤ H) (hU : 0 ≤ U) (w x : ℝ) :
    0 < lScale N ^ (0.005 : ℝ) * (r.Fnet β N H U w +
      lScale N ^ x * min 1 (U / lScale N ^ (-w))) := by
  have hF := thirdAux_Fnet_ge_one r β N hH U w
  have hm : 0 ≤ min 1 (U / lScale N ^ (-w)) :=
    le_min zero_le_one (div_nonneg hU (thirdAux_lpow_nonneg N _))
  have h2 : 0 ≤ lScale N ^ x * min 1 (U / lScale N ^ (-w)) :=
    mul_nonneg (thirdAux_lpow_nonneg N _) hm
  exact mul_pos (thirdAux_lpow_pos hN _) (by linarith)

/-- `F(w) ≤ 3 F(w')` for `K(w) ≤ 3 K(w')`. -/
theorem thirdAux_Fnet_le (r : PathRange) (β : ℝ) (N : ℕ) {H U w w' : ℝ} (hH : 0 ≤ H)
    (hK : r.Ksc N H U w ≤ 3 * r.Ksc N H U w') : r.Fnet β N H U w ≤ 3 * r.Fnet β N H U w' := by
  unfold PathRange.Fnet
  have hη := thirdAux_eta_nonneg β N
  have hxi : 0 ≤ H * r.xi β N H U :=
    mul_nonneg hH (mul_nonneg (thirdAux_eta_nonneg β N) (thirdAux_lpow_nonneg N _))
  have hK' : 0 ≤ r.Ksc N H U w' := thirdAux_lpow_nonneg N _
  have h1 : r.Ksc N H U w * etaScale β N / (H * r.xi β N H U) ≤
      3 * (r.Ksc N H U w' * etaScale β N / (H * r.xi β N H U)) := by
    rw [← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ hxi
    nlinarith
  have h2 : 0 ≤ r.Ksc N H U w' * etaScale β N / (H * r.xi β N H U) :=
    div_nonneg (mul_nonneg hK' hη) hxi
  linarith

/-- `D_*(w, l) ≤ 3 D_*(w', l')` for `W ≤ W'`, `K(w) ≤ 3 K(w')`, `0 ≤ l ≤ l'`. -/
theorem thirdAux_Dstar_le (r : PathRange) (β : ℝ) (N : ℕ) {H U w w' l l' : ℝ} (hH : 0 ≤ H)
    (hU : 0 ≤ U) (hl : 0 ≤ l) (hll : l ≤ l') (hW : lScale N ^ (-w) ≤ lScale N ^ (-w'))
    (hK : r.Ksc N H U w ≤ 3 * r.Ksc N H U w') :
    r.Dstar β N H U w l ≤ 3 * r.Dstar β N H U w' l' := by
  unfold PathRange.Dstar
  have hF := thirdAux_Fnet_le r β N hH hK (U := U)
  have hxi : 0 ≤ H * r.xi β N H U :=
    mul_nonneg hH (mul_nonneg (thirdAux_eta_nonneg β N) (thirdAux_lpow_nonneg N _))
  have hK0 : 0 ≤ r.Ksc N H U w := thirdAux_lpow_nonneg N _
  have hW0 : 0 ≤ lScale N ^ (-w) := thirdAux_lpow_nonneg N _
  have hm : 0 ≤ min (U ^ 3) 1 := le_min (pow_nonneg hU 3) zero_le_one
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  have hsq : (l + H * r.xi β N H U) ^ 2 ≤ (l' + H * r.xi β N H U) ^ 2 := by
    have : 0 ≤ l + H * r.xi β N H U := by linarith
    exact pow_le_pow_left₀ this (by linarith) 2
  have h2 : (N : ℝ) * r.Ksc N H U w * lScale N ^ (-w) * (l + H * r.xi β N H U) ^ 2 *
        min (U ^ 3) 1 ≤
      3 * ((N : ℝ) * r.Ksc N H U w' * lScale N ^ (-w') * (l' + H * r.xi β N H U) ^ 2 *
        min (U ^ 3) 1) := by
    have e : 3 * ((N : ℝ) * r.Ksc N H U w' * lScale N ^ (-w') * (l' + H * r.xi β N H U) ^ 2 *
        min (U ^ 3) 1) = (N : ℝ) * (3 * r.Ksc N H U w') * lScale N ^ (-w') *
          (l' + H * r.xi β N H U) ^ 2 * min (U ^ 3) 1 := by ring
    rw [e]
    have hK0' : 0 ≤ r.Ksc N H U w' := thirdAux_lpow_nonneg N _
    have hW0' : 0 ≤ lScale N ^ (-w') := thirdAux_lpow_nonneg N _
    gcongr
  have hL : 0 ≤ lScale N ^ (0.005 : ℝ) := thirdAux_lpow_nonneg N _
  nlinarith

/-- The unfolded `extSecondLevel`: `E(w) ≤ 3 E(w')` for `W' ≤ 2W` and `K(w) ≤ 3 K(w')`. -/
theorem thirdAux_extLevel_le (r : PathRange) (β : ℝ) {N : ℕ} (hN : 1 ≤ N) {H U w w' : ℝ}
    (x : ℝ) (hH : 0 ≤ H) (hU : 0 ≤ U) (hW : lScale N ^ (-w') ≤ 2 * lScale N ^ (-w))
    (hK : r.Ksc N H U w ≤ 3 * r.Ksc N H U w') :
    lScale N ^ (0.005 : ℝ) * (r.Fnet β N H U w + lScale N ^ x * min 1 (U / lScale N ^ (-w))) ≤
      3 * (lScale N ^ (0.005 : ℝ) * (r.Fnet β N H U w' +
        lScale N ^ x * min 1 (U / lScale N ^ (-w')))) := by
  have hF := thirdAux_Fnet_le r β N hH hK (U := U)
  have hW0 : 0 < lScale N ^ (-w) := thirdAux_lpow_pos hN _
  have hW0' : 0 < lScale N ^ (-w') := thirdAux_lpow_pos hN _
  have hdiv : U / lScale N ^ (-w) ≤ 2 * (U / lScale N ^ (-w')) := by
    rw [div_le_iff₀ hW0]
    calc U = U / lScale N ^ (-w') * lScale N ^ (-w') := (div_mul_cancel₀ U hW0'.ne').symm
      _ ≤ U / lScale N ^ (-w') * (2 * lScale N ^ (-w)) :=
          mul_le_mul_of_nonneg_left hW (div_nonneg hU hW0'.le)
      _ = 2 * (U / lScale N ^ (-w')) * lScale N ^ (-w) := by ring
  have hmin : min 1 (U / lScale N ^ (-w)) ≤ 2 * min 1 (U / lScale N ^ (-w')) := by
    rw [mul_min_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2)]
    exact min_le_min (by norm_num) hdiv
  have hLx : 0 ≤ lScale N ^ x := thirdAux_lpow_nonneg N _
  have hL : 0 ≤ lScale N ^ (0.005 : ℝ) := thirdAux_lpow_nonneg N _
  have hm0 : 0 ≤ min 1 (U / lScale N ^ (-w')) :=
    le_min zero_le_one (div_nonneg hU hW0'.le)
  have h3 : lScale N ^ x * min 1 (U / lScale N ^ (-w)) ≤
      3 * (lScale N ^ x * min 1 (U / lScale N ^ (-w'))) := by
    nlinarith [mul_le_mul_of_nonneg_left hmin hLx]
  nlinarith

/-- The exceptional set of the second estimate decreases in its constant: for a level `D ≥ 0` and
`C ≤ C'`, `secondBadSetLvl … C' … ⊆ secondBadSetLvl … C …` (the bracket is `≥ 0`). -/
theorem secondBadSetLvl_anti (β : ℝ) (N : ℕ) (φ : ℝ → ℝ → Phase → Phase) (Cc : ℝ) {C C' : ℝ}
    (U H a w l : ℝ) {D : ℝ} (q : ℕ) (hD : 0 ≤ D) (hC : C ≤ C') :
    secondBadSetLvl β N φ Cc C' U H a w l D q ⊆ secondBadSetLvl β N φ Cc C U H a w l D q := by
  rintro Z ⟨I, hI, hlt⟩
  refine ⟨I, hI, lt_of_le_of_lt ?_ hlt⟩
  refine mul_le_mul_of_nonneg_right hC ?_
  have hK : 0 ≤ (rangeOf β).Ksc N H U w := thirdAux_lpow_nonneg N _
  have hW : 0 ≤ lScale N ^ (-w) := thirdAux_lpow_nonneg N _
  have hP : 0 ≤ (rangeOf β).Pcal N := thirdAux_lpow_nonneg N _
  have hm : 0 ≤ min ((lScale N ^ (-w)) ^ 3) 1 := le_min (pow_nonneg hW 3) zero_le_one
  have := Nat.cast_nonneg (α := ℝ) N
  have := Nat.cast_nonneg (α := ℝ) ((rangeOf β).nSet N H U)
  positivity

/-! ### Counting -/

open Classical in
/-- Double counting of ordered pairs. -/
theorem thirdAux_double_count {N : ℕ} (I KK : Finset (Fin N)) (R : Fin N → Fin N → Prop) :
    ∑ j ∈ I, (((KK.erase j).filter (fun k => R j k)).card : ℝ) =
      ∑ k ∈ KK, (((I.erase k).filter (fun j => R j k)).card : ℝ) := by
  have h : ∑ j ∈ I, ((KK.erase j).filter (fun k => R j k)).card =
      ∑ k ∈ KK, ((I.erase k).filter (fun j => R j k)).card := by
    simp only [← Finset.filter_ne', Finset.filter_filter, Finset.card_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
    by_cases h1 : R j k
    · by_cases h2 : j = k
      · simp [h2]
      · have h3 : k ≠ j := fun h => h2 h.symm
        simp [h1, h2, h3]
    · simp [h1]
  exact_mod_cast h

/-- An elapsed time of `[0, S]` lies in one of the `⌊S/κ⌋ + 1` smaller intervals
`[qκ, min((q+1)κ, S)]`. -/
theorem thirdAux_interval_of {S κ s : ℝ} (hκ : 0 < κ) (hs : s ∈ Set.Icc (0 : ℝ) S) :
    ⌊s / κ⌋₊ < ⌊S / κ⌋₊ + 1 ∧
      s ∈ Set.Icc ((⌊s / κ⌋₊ : ℝ) * κ) (min (((⌊s / κ⌋₊ : ℝ) + 1) * κ) S) := by
  have h0 : 0 ≤ s / κ := div_nonneg hs.1 hκ.le
  have h1 := Nat.floor_le h0
  have h2 := Nat.lt_floor_add_one (s / κ)
  refine ⟨Nat.lt_succ_of_le (Nat.floor_le_floor (div_le_div_of_nonneg_right hs.2 hκ.le)),
    ?_, le_min ?_ hs.2⟩
  · rwa [le_div_iff₀ hκ] at h1
  · rw [div_lt_iff₀ hκ] at h2; exact h2.le

open Classical in
/-- Splitting `[0, S]` into the smaller intervals of length `κ`. -/
theorem thirdAux_card_split {N : ℕ} (J : Finset (Fin N)) (E : Fin N → ℝ → Prop) {S κ : ℝ}
    (hκ : 0 < κ) :
    ((J.filter (fun j => ∃ s ∈ Set.Icc (0 : ℝ) S, E j s)).card : ℝ) ≤
      ∑ q ∈ Finset.range (⌊S / κ⌋₊ + 1),
        ((J.filter (fun j => ∃ s ∈ Set.Icc ((q : ℝ) * κ) (min (((q : ℝ) + 1) * κ) S),
          E j s)).card : ℝ) := by
  have hsub : J.filter (fun j => ∃ s ∈ Set.Icc (0 : ℝ) S, E j s) ⊆
      (Finset.range (⌊S / κ⌋₊ + 1)).biUnion (fun q => J.filter (fun j =>
        ∃ s ∈ Set.Icc ((q : ℝ) * κ) (min (((q : ℝ) + 1) * κ) S), E j s)) := by
    intro j hj
    obtain ⟨hjJ, s, hs, hE⟩ := Finset.mem_filter.1 hj
    obtain ⟨hq, hs'⟩ := thirdAux_interval_of hκ hs
    exact Finset.mem_biUnion.2 ⟨⌊s / κ⌋₊, Finset.mem_range.2 hq,
      Finset.mem_filter.2 ⟨hjJ, s, hs', hE⟩⟩
  have := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  exact_mod_cast this

/-- A smaller interval of length `K' ≤ K` meets at most two smaller intervals of length `K`. -/
theorem thirdAux_two_cover {S K K' s : ℝ} (hK : 0 < K) (hK' : 0 < K') (hKK : K' ≤ K) (q : ℕ)
    (hs : s ∈ Set.Icc ((q : ℝ) * K') (min (((q : ℝ) + 1) * K') S)) :
    (⌊s / K⌋₊ = ⌊(q : ℝ) * K' / K⌋₊ ∨ ⌊s / K⌋₊ = ⌊(q : ℝ) * K' / K⌋₊ + 1) ∧
      s ∈ Set.Icc ((⌊s / K⌋₊ : ℝ) * K) (min (((⌊s / K⌋₊ : ℝ) + 1) * K) S) := by
  have hq0 : 0 ≤ (q : ℝ) * K' := mul_nonneg (Nat.cast_nonneg _) hK'.le
  have hs0 : 0 ≤ s := hq0.trans hs.1
  have hsS : s ≤ S := hs.2.trans (min_le_right _ _)
  have hsq : s ≤ (q : ℝ) * K' + K := by
    have := hs.2.trans (min_le_left _ _); nlinarith
  have hlo : ⌊(q : ℝ) * K' / K⌋₊ ≤ ⌊s / K⌋₊ :=
    Nat.floor_le_floor (div_le_div_of_nonneg_right hs.1 hK.le)
  have hhi : ⌊s / K⌋₊ ≤ ⌊(q : ℝ) * K' / K⌋₊ + 1 := by
    rw [← Nat.floor_add_one (div_nonneg hq0 hK.le)]
    refine Nat.floor_le_floor ?_
    rw [div_add_one hK.ne']
    exact div_le_div_of_nonneg_right hsq hK.le
  refine ⟨by omega, (thirdAux_interval_of hK ⟨hs0, hsS⟩).2⟩

open Classical in
/-- **The pair count of the third-particle estimate** (rev3 L1884-1893): for `I`, the counted
third particles `KK` and the encounter predicate `E j k s`, the ordered pairs `(j, k)`, `j ∈ I`,
`k ∈ KK`, `k ≠ j`, meeting at some time of `[0, S]` are at most
`(S/K + 1) |I| B + (S/K' + 1) X` if (i) on each smaller interval of length `K` at most `B` labels
`j ∈ I` meet a fixed `k ∈ KK`, (ii) a meeting on the `q`-th smaller interval of length `K' ≤ K`
gives the test `A q k j` of the second estimate, and (iii) the truncated test counts
`∑_{k ∉ I} min(lev, #{j ∈ I | A q k j})` are `≤ X`, with `2B ≤ lev`. -/
theorem thirdAux_pair_count {N : ℕ} (I KK : Finset (Fin N)) (E : Fin N → Fin N → ℝ → Prop)
    (A : ℕ → Fin N → Fin N → Prop) {S K K' Bnd lev X : ℝ} (hS : 0 ≤ S) (hK : 0 < K)
    (hK' : 0 < K') (hKK : K' ≤ K) (hB : 0 ≤ Bnd)
    (hin : ∀ q : ℕ, (q : ℝ) * K ≤ S → ∀ k ∈ KK,
      (((I.erase k).filter (fun j => ∃ s ∈ Set.Icc ((q : ℝ) * K) (min (((q : ℝ) + 1) * K) S),
        E j k s)).card : ℝ) ≤ Bnd)
    (hA : ∀ q : ℕ, ∀ k j, (∃ s ∈ Set.Icc ((q : ℝ) * K') (min (((q : ℝ) + 1) * K') S), E j k s) →
      A q k j)
    (hsec : ∀ q : ℕ, (q : ℝ) * K' ≤ S →
      ∑ k ∈ Iᶜ, min lev ((I.filter (fun j => A q k j)).card : ℝ) ≤ X)
    (hlev : 2 * Bnd ≤ lev) :
    ∑ j ∈ I, (((KK.erase j).filter (fun k => ∃ s ∈ Set.Icc (0 : ℝ) S, E j k s)).card : ℝ) ≤
      (S / K + 1) * (I.card * Bnd) + (S / K' + 1) * X := by
  have hlev0 : 0 ≤ lev := by linarith
  -- the bound on every interval of length `K`
  have hin' : ∀ p : ℕ, ∀ k ∈ KK,
      (((I.erase k).filter (fun j => ∃ s ∈ Set.Icc ((p : ℝ) * K) (min (((p : ℝ) + 1) * K) S),
        E j k s)).card : ℝ) ≤ Bnd := by
    intro p k hk
    by_cases hp : (p : ℝ) * K ≤ S
    · exact hin p hp k hk
    · have : (I.erase k).filter (fun j => ∃ s ∈ Set.Icc ((p : ℝ) * K)
          (min (((p : ℝ) + 1) * K) S), E j k s) = ∅ := by
        refine Finset.filter_eq_empty_iff.2 fun j _ => ?_
        rintro ⟨s, hs, -⟩
        exact hp (hs.1.trans (hs.2.trans (min_le_right _ _)))
      rw [this, Finset.card_empty, Nat.cast_zero]; exact hB
  have hX0 : 0 ≤ X := le_trans (Finset.sum_nonneg fun k _ => le_min hlev0 (Nat.cast_nonneg _))
    (hsec 0 (by simpa using hS))
  rw [thirdAux_double_count I KK (fun j k => ∃ s ∈ Set.Icc (0 : ℝ) S, E j k s),
    ← Finset.sum_filter_add_sum_filter_not KK (fun k => k ∈ I)]
  refine add_le_add ?_ ?_
  · -- `k ∈ I`
    have hQ : ((⌊S / K⌋₊ + 1 : ℕ) : ℝ) ≤ S / K + 1 := by
      push_cast; linarith [Nat.floor_le (div_nonneg hS hK.le)]
    calc ∑ k ∈ KK.filter (fun k => k ∈ I),
          (((I.erase k).filter (fun j => ∃ s ∈ Set.Icc (0 : ℝ) S, E j k s)).card : ℝ)
        ≤ ∑ k ∈ KK.filter (fun k => k ∈ I), ((⌊S / K⌋₊ + 1 : ℕ) : ℝ) * Bnd := by
          refine Finset.sum_le_sum fun k hk => ?_
          refine (thirdAux_card_split (I.erase k) (fun j s => E j k s) hK).trans ?_
          refine (Finset.sum_le_sum fun p _ => hin' p k (Finset.mem_filter.1 hk).1).trans ?_
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ = ((KK.filter (fun k => k ∈ I)).card : ℝ) * (((⌊S / K⌋₊ + 1 : ℕ) : ℝ) * Bnd) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (I.card : ℝ) * ((S / K + 1) * Bnd) := by
          have hc : ((KK.filter (fun k => k ∈ I)).card : ℝ) ≤ I.card := by
            exact_mod_cast Finset.card_le_card (fun k hk => (Finset.mem_filter.1 hk).2)
          exact mul_le_mul hc (mul_le_mul_of_nonneg_right hQ hB)
            (mul_nonneg (Nat.cast_nonneg _) hB) (Nat.cast_nonneg _)
      _ = (S / K + 1) * (I.card * Bnd) := by ring
  · -- `k ∉ I`
    have hQ : ((⌊S / K'⌋₊ + 1 : ℕ) : ℝ) ≤ S / K' + 1 := by
      push_cast; linarith [Nat.floor_le (div_nonneg hS hK'.le)]
    have hcell : ∀ q : ℕ, ∀ k ∈ KK.filter (fun k => k ∉ I),
        ((I.filter (fun j => ∃ s ∈ Set.Icc ((q : ℝ) * K') (min (((q : ℝ) + 1) * K') S),
          E j k s)).card : ℝ) ≤ min lev ((I.filter (fun j => A q k j)).card : ℝ) := by
      intro q k hk
      obtain ⟨hkK, hkI⟩ := Finset.mem_filter.1 hk
      refine le_min ?_ ?_
      · set p₀ := ⌊(q : ℝ) * K' / K⌋₊ with hp₀
        have hsub : I.filter (fun j => ∃ s ∈ Set.Icc ((q : ℝ) * K') (min (((q : ℝ) + 1) * K') S),
            E j k s) ⊆
            (I.erase k).filter (fun j => ∃ s ∈ Set.Icc ((p₀ : ℝ) * K)
              (min (((p₀ : ℝ) + 1) * K) S), E j k s) ∪
            (I.erase k).filter (fun j => ∃ s ∈ Set.Icc (((p₀ + 1 : ℕ) : ℝ) * K)
              (min ((((p₀ + 1 : ℕ) : ℝ) + 1) * K) S), E j k s) := by
          intro j hj
          obtain ⟨hjI, s, hs, hE⟩ := Finset.mem_filter.1 hj
          have hjk : j ≠ k := fun h => hkI (h ▸ hjI)
          obtain ⟨hp, hs'⟩ := thirdAux_two_cover hK hK' hKK q hs
          rcases hp with hp | hp
          · rw [hp] at hs'
            exact Finset.mem_union_left _
              (Finset.mem_filter.2 ⟨Finset.mem_erase.2 ⟨hjk, hjI⟩, s, hs', hE⟩)
          · rw [hp] at hs'
            exact Finset.mem_union_right _
              (Finset.mem_filter.2 ⟨Finset.mem_erase.2 ⟨hjk, hjI⟩, s, hs', hE⟩)
        have h1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
        have h1' : ((I.filter (fun j => ∃ s ∈ Set.Icc ((q : ℝ) * K')
            (min (((q : ℝ) + 1) * K') S), E j k s)).card : ℝ) ≤
            (((I.erase k).filter (fun j => ∃ s ∈ Set.Icc ((p₀ : ℝ) * K)
              (min (((p₀ : ℝ) + 1) * K) S), E j k s)).card : ℝ) +
            (((I.erase k).filter (fun j => ∃ s ∈ Set.Icc (((p₀ + 1 : ℕ) : ℝ) * K)
              (min ((((p₀ + 1 : ℕ) : ℝ) + 1) * K) S), E j k s)).card : ℝ) := by
          exact_mod_cast h1
        have := hin' p₀ k hkK
        have := hin' (p₀ + 1) k hkK
        linarith
      · exact_mod_cast Finset.card_le_card (Finset.monotone_filter_right I
          (fun j _ hj => hA q k j hj))
    calc ∑ k ∈ KK.filter (fun k => k ∉ I),
          (((I.erase k).filter (fun j => ∃ s ∈ Set.Icc (0 : ℝ) S, E j k s)).card : ℝ)
        ≤ ∑ k ∈ KK.filter (fun k => k ∉ I), ∑ q ∈ Finset.range (⌊S / K'⌋₊ + 1),
            ((I.filter (fun j => ∃ s ∈ Set.Icc ((q : ℝ) * K') (min (((q : ℝ) + 1) * K') S),
              E j k s)).card : ℝ) := by
          refine Finset.sum_le_sum fun k hk => ?_
          rw [Finset.erase_eq_of_notMem (Finset.mem_filter.1 hk).2]
          exact thirdAux_card_split I (fun j s => E j k s) hK'
      _ = ∑ q ∈ Finset.range (⌊S / K'⌋₊ + 1), ∑ k ∈ KK.filter (fun k => k ∉ I),
            ((I.filter (fun j => ∃ s ∈ Set.Icc ((q : ℝ) * K') (min (((q : ℝ) + 1) * K') S),
              E j k s)).card : ℝ) := Finset.sum_comm
      _ ≤ ∑ q ∈ Finset.range (⌊S / K'⌋₊ + 1), X := by
          refine Finset.sum_le_sum fun q hq => ?_
          have hqS : (q : ℝ) * K' ≤ S := by
            have : q ≤ ⌊S / K'⌋₊ := Nat.lt_succ_iff.1 (Finset.mem_range.1 hq)
            have h2 : (q : ℝ) ≤ S / K' :=
              (Nat.cast_le.2 this).trans (Nat.floor_le (div_nonneg hS hK'.le))
            rwa [le_div_iff₀ hK'] at h2
          refine le_trans (Finset.sum_le_sum (hcell q)) (le_trans ?_ (hsec q hqS))
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun k _ _ =>
            le_min hlev0 (Nat.cast_nonneg _)
          intro k hk
          exact Finset.mem_compl.2 (Finset.mem_filter.1 hk).2
      _ = ((⌊S / K'⌋₊ + 1 : ℕ) : ℝ) * X := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ (S / K' + 1) * X := mul_le_mul_of_nonneg_right hQ hX0

open Classical in
/-- **Pigeonhole** (rev3 L1910-1912): if every `n`-subset `I` of `P` has
`∑_{j ∈ I} c_j ≤ n t`, then fewer than `n ≥ 1` elements of `P` have `c_j > t`. -/
theorem thirdAux_pigeonhole {N : ℕ} (P : Finset (Fin N)) (cnt : Fin N → ℝ) (t : ℝ) {n : ℕ}
    (hn : 0 < n) (h : ∀ I ⊆ P.filter (fun j => t < cnt j), I.card = n → ∑ j ∈ I, cnt j ≤ n * t) :
    ((P.filter (fun j => t < cnt j)).card : ℝ) < n := by
  by_contra hcon
  have hle : n ≤ (P.filter (fun j => t < cnt j)).card := by exact_mod_cast not_lt.1 hcon
  obtain ⟨I, hI, hcard⟩ := Finset.exists_subset_card_eq hle
  have h1 := h I hI hcard
  have hne : I.Nonempty := Finset.card_pos.1 (hcard ▸ hn)
  have h2 : ∑ j ∈ I, t < ∑ j ∈ I, cnt j :=
    Finset.sum_lt_sum_of_nonempty hne fun j hj => (Finset.mem_filter.1 (hI hj)).2
  rw [Finset.sum_const, hcard, nsmul_eq_mul] at h2
  linarith


/-! ### The leaves of `third_particle_det` -/

/-- **Restart from a grid start** (rev3 L1873-1875, "stability from the new start"): for the datum
and `B, C_s, Δ` there is `C_st ≥ 1` such that, up to the stops, an encounter of `j` and `k` at the
elapsed time `s` (positions within `l`, relative speed `≤ 2W`, `W ≥ V`, `l ≤ b`) gives, at any
earlier start `a + σ` (`0 ≤ σ ≤ s`), `d(Z_j, Z_k) ≤ C_st W` and new reference positions within
`l + C_st η (s - σ)` at the elapsed time `s - σ`. -/
def ThirdRestartStatement : Prop :=
  ∀ ω T β c C₀ κ : ℝ, ∀ χ : ℝ → ℝ, ∀ W : Phase → ℝ, ∀ n : ℝ, ∀ fin : Phase → ℝ,
  ∀ ϕ : Phase → ℝ, ∀ Cg : ℝ, PairDatum ω T β c C₀ κ χ W n fin ϕ Cg →
  ∀ B Cs Δ : ℝ, 0 < B → 0 < Cs → 0 < Δ →
  ∃ Cst : ℝ, 1 ≤ Cst ∧
    ∀ f : ℝ → Phase → ℝ, ∀ φ : ℝ → ℝ → Phase → Phase, ∀ N : ℕ, ∀ Kε : Pos → Pos,
    PairSol ω T β c C₀ fin f φ N Kε → ∀ Φ : ℝ → Config N → Config N,
    IsParticleFlow Kε Φ → ∀ Z₀ : Config N, ∀ ts ∈ Set.Icc (0 : ℝ) T,
    (⟨β, κ, T, fin, f, referenceDensity ϕ Cg W fin φ N, φ, Kε, χ, Φ⟩ : PathData N).BeforeStop
      B Cs ts Z₀ →
    ∀ U H a LJ : ℝ, IsPathScale (rangeOf β) N T Δ U H a LJ → a ≤ ts → ∀ w l : ℝ,
      (rangeOf β).Vcut N H U ≤ lScale N ^ (-w) → l ≤ (rangeOf β).bsc N →
    ∀ j k : Fin N, ∀ σ s : ℝ, 0 ≤ σ → σ ≤ s → a + s ≤ ts →
      ‖(Φ (a + s) Z₀ j).1 - (Φ (a + s) Z₀ k).1‖ ≤ l →
      ‖(Φ (a + s) Z₀ j).2 - (Φ (a + s) Z₀ k).2‖ ≤ 2 * lScale N ^ (-w) →
      phaseDist (Φ (a + σ) Z₀ j) (Φ (a + σ) Z₀ k) ≤ Cst * lScale N ^ (-w) ∧
      ‖refPos φ (a + σ) (s - σ) (Φ (a + σ) Z₀ j) - refPos φ (a + σ) (s - σ) (Φ (a + σ) Z₀ k)‖ ≤
        l + Cst * etaScale β N * (s - σ)

/-- **The grid tests** (rev3 L1870-1882): for `V ≤ W ≤ V 2^N` and `ε ≤ l ≤ b` there are
`m, j ≤ N` with `W ≤ W̄ = V 2^m ≤ 2W`, `K̄ ≤ K ≤ 3 K̄` (`K̄ = K(w̄)`, `γ_1` is `3/2`-Lipschitz in
`max(w, 0)`) and `l ≤ l̄ = min(ε 2^j, b) ≤ 2l`. -/
def ThirdGridStatement : Prop :=
  ∀ β : ℝ, β ∈ Set.Icc (1 / 2 : ℝ) (14 / 25) → ∀ N : ℕ, 2 ≤ N → ∀ T Δ U H a LJ : ℝ,
    IsPathScale (rangeOf β) N T Δ U H a LJ → ∀ w l : ℝ,
    (rangeOf β).Vcut N H U ≤ lScale N ^ (-w) →
    lScale N ^ (-w) ≤ (rangeOf β).Vcut N H U * 2 ^ N →
    cutoffScale β N ≤ l → l ≤ (rangeOf β).bsc N →
    ∃ m j : ℕ, m ≤ N ∧ j ≤ N ∧
      lScale N ^ (-w) ≤ lScale N ^ (-wGrid β N H U m) ∧
      lScale N ^ (-wGrid β N H U m) ≤ 2 * lScale N ^ (-w) ∧
      (rangeOf β).Ksc N H U (wGrid β N H U m) ≤ (rangeOf β).Ksc N H U w ∧
      (rangeOf β).Ksc N H U w ≤ 3 * (rangeOf β).Ksc N H U (wGrid β N H U m) ∧
      l ≤ lGrid β N j ∧ lGrid β N j ≤ 2 * l

/-- **The multiplicity level in the extended range** (rev3 L2006-2011): for `67/120 < β`,
`h < 3`, a counted centre `k` (`d(z_i, z_k) ≥ L^{-6.35}`) met by a possible partner `j` of `i`
at relative speed `≥ W` (up to the stops) has the bound of `extMultGood`
`L^{0.005}(F + N ρ (ρ')² U³ max(1, U/D_1))` at most `C_e` times the level
`L^{0.005}(F + L^{2.29-z_*} min(1, U/W))` (`extSecondLevel`). -/
def ThirdExtLevelStatement : Prop :=
  ∀ ω T β c C₀ κ : ℝ, ∀ χ : ℝ → ℝ, ∀ W : Phase → ℝ, ∀ n : ℝ, ∀ fin : Phase → ℝ,
  ∀ ϕ : Phase → ℝ, ∀ Cg : ℝ, PairDatum ω T β c C₀ κ χ W n fin ϕ Cg →
  ∀ B Cs Δ Cc : ℝ, 0 < B → 0 < Cs → 0 < Δ → 1 ≤ Cc →
  ∃ Ce : ℝ, 1 ≤ Ce ∧ ∃ N₀ : ℕ,
    ∀ f : ℝ → Phase → ℝ, ∀ φ : ℝ → ℝ → Phase → Phase, ∀ N : ℕ, ∀ Kε : Pos → Pos,
    PairSol ω T β c C₀ fin f φ N Kε → N₀ ≤ N → ∀ Φ : ℝ → Config N → Config N,
    IsParticleFlow Kε Φ → ∀ Z₀ : Config N, ∀ ts ∈ Set.Icc (0 : ℝ) T,
    (⟨β, κ, T, fin, f, referenceDensity ϕ Cg W fin φ N, φ, Kε, χ, Φ⟩ : PathData N).BeforeStop
      B Cs ts Z₀ →
    ∀ U H a LJ : ℝ, IsPathScale (rangeOf β) N T Δ U H a LJ → a ≤ ts →
    67 / 120 < β → hExpo N H < 3 → ∀ w : ℝ, (rangeOf β).Vcut N H U ≤ lScale N ^ (-w) →
    ∀ i j k : Fin N,
      j ∈ (⟨β, κ, T, fin, f, referenceDensity ϕ Cg W fin φ N, φ, Kε, χ, Φ⟩ : PathData N).partners
        Z₀ Cc U H a LJ i →
      lScale N ^ (-(6.35 : ℝ)) ≤ phaseDist (Φ a Z₀ i) (Φ a Z₀ k) →
    ∀ s : ℝ, 0 ≤ s → a + s ≤ ts →
      lScale N ^ (-w) ≤ ‖(Φ (a + s) Z₀ j).2 - (Φ (a + s) Z₀ k).2‖ →
      lScale N ^ (0.005 : ℝ) * ((rangeOf β).Fnet β N H U w +
          N * (H * etaScale β N) * (H * (rangeOf β).xi β N H U) ^ 2 * U ^ 3 *
            max 1 (U / phaseDist (Φ a Z₀ i) (Φ a Z₀ k))) ≤
        Ce * (lScale N ^ (0.005 : ℝ) * ((rangeOf β).Fnet β N H U w +
          lScale N ^ (2.29 - (rangeOf β).zStar N H U) * min 1 (U / lScale N ^ (-w))))

/-- **Large relative speeds are trivial** (rev3 L1910-1912): for `W > V 2^N` the threshold
`L^{-0.005} N l W ξ` of the conclusion exceeds `N` (`V ε ξ ≥ L^{-63}`, `2^N ≫ N^{3/2}`). -/
def ThirdCostLargeStatement : Prop :=
  ∀ β : ℝ, β ∈ Set.Icc (1 / 2 : ℝ) (14 / 25) → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    ∀ T Δ U H a LJ : ℝ, IsPathScale (rangeOf β) N T Δ U H a LJ → ∀ w l : ℝ,
    (rangeOf β).Vcut N H U * 2 ^ N < lScale N ^ (-w) → cutoffScale β N ≤ l →
    (N : ℝ) ≤ lScale N ^ (-(0.005 : ℝ)) * N * l * lScale N ^ (-w) * (rangeOf β).xi β N H U

/-- **The cost of the pair count, level `D_*`** (rev3 L1888-1908, L1964-1974): outside the
special case `67/120 < β`, `h < 3`, `l < Hξ`, for `N ≥ N₀(C₂, C_l)`,
`(T' H/K + 1) n D_*(w, l) + (T' H/K̄ + 1) C₂ (n N K̄ W̄ min(W̄³,1)(l̄ + K̄η)² + 𝒫 C_l D_*(w̄, l̄))`
is `< n L^{-0.005} N l W ξ` (`T' = max(T, 1)`; `W ≤ W̄ ≤ 2W`, `K̄ ≤ K ≤ 3K̄`, `l ≤ l̄ ≤ 2l`). -/
def ThirdCostStdStatement : Prop :=
  ∀ β T : ℝ, β ∈ Set.Icc (1 / 2 : ℝ) (14 / 25) → 0 < T → ∀ C₂ Cl : ℝ, 0 ≤ C₂ → 0 ≤ Cl →
  ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ Δ U H a LJ : ℝ, IsPathScale (rangeOf β) N T Δ U H a LJ →
    ∀ w l w' l' : ℝ, (rangeOf β).Vcut N H U ≤ lScale N ^ (-w) → cutoffScale β N ≤ l →
      l ≤ (rangeOf β).bsc N →
      lScale N ^ (-w) ≤ lScale N ^ (-w') → lScale N ^ (-w') ≤ 2 * lScale N ^ (-w) →
      (rangeOf β).Ksc N H U w' ≤ (rangeOf β).Ksc N H U w →
      (rangeOf β).Ksc N H U w ≤ 3 * (rangeOf β).Ksc N H U w' → l ≤ l' → l' ≤ 2 * l →
      ¬ (67 / 120 < β ∧ hExpo N H < 3 ∧ l < H * (rangeOf β).xi β N H U) →
      (max T 1 * H / (rangeOf β).Ksc N H U w + 1) *
          ((rangeOf β).nSet N H U * (rangeOf β).Dstar β N H U w l) +
        (max T 1 * H / (rangeOf β).Ksc N H U w' + 1) *
          (C₂ * ((rangeOf β).nSet N H U * N * (rangeOf β).Ksc N H U w' * lScale N ^ (-w') *
              min ((lScale N ^ (-w')) ^ 3) 1 * (l' + (rangeOf β).Ksc N H U w' * etaScale β N) ^ 2 +
            (rangeOf β).Pcal N * (Cl * (rangeOf β).Dstar β N H U w' l'))) <
      (rangeOf β).nSet N H U *
        (lScale N ^ (-(0.005 : ℝ)) * N * l * lScale N ^ (-w) * (rangeOf β).xi β N H U)

/-- **The cost of the pair count, extended level** (rev3 L2006-2015): in the special case
`67/120 < β`, `h < 3`, `l < Hξ`, the same bound with `D_*` replaced by `C_e` times
`E(w) = L^{0.005}(F + L^{2.29-z_*} min(1, U/W))` and by `C_l E(w̄)` (`ext_final`,
`third_particle_cost_ext`, `NH3_eta4_V3_ext`, `Hb_over_xi_ext`). -/
def ThirdCostExtStatement : Prop :=
  ∀ β T : ℝ, β ∈ Set.Icc (1 / 2 : ℝ) (14 / 25) → 0 < T → ∀ C₂ Cl Ce : ℝ, 0 ≤ C₂ → 0 ≤ Cl →
  0 ≤ Ce →
  ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ Δ U H a LJ : ℝ, IsPathScale (rangeOf β) N T Δ U H a LJ →
    ∀ w l w' l' : ℝ, (rangeOf β).Vcut N H U ≤ lScale N ^ (-w) → cutoffScale β N ≤ l →
      l ≤ (rangeOf β).bsc N →
      lScale N ^ (-w) ≤ lScale N ^ (-w') → lScale N ^ (-w') ≤ 2 * lScale N ^ (-w) →
      (rangeOf β).Ksc N H U w' ≤ (rangeOf β).Ksc N H U w →
      (rangeOf β).Ksc N H U w ≤ 3 * (rangeOf β).Ksc N H U w' → l ≤ l' → l' ≤ 2 * l →
      67 / 120 < β → hExpo N H < 3 → l < H * (rangeOf β).xi β N H U →
      (max T 1 * H / (rangeOf β).Ksc N H U w + 1) *
          ((rangeOf β).nSet N H U * (Ce * (lScale N ^ (0.005 : ℝ) * ((rangeOf β).Fnet β N H U w +
            lScale N ^ (2.29 - (rangeOf β).zStar N H U) * min 1 (U / lScale N ^ (-w)))))) +
        (max T 1 * H / (rangeOf β).Ksc N H U w' + 1) *
          (C₂ * ((rangeOf β).nSet N H U * N * (rangeOf β).Ksc N H U w' * lScale N ^ (-w') *
              min ((lScale N ^ (-w')) ^ 3) 1 * (l' + (rangeOf β).Ksc N H U w' * etaScale β N) ^ 2 +
            (rangeOf β).Pcal N * (Cl * (lScale N ^ (0.005 : ℝ) * ((rangeOf β).Fnet β N H U w' +
              lScale N ^ (2.29 - (rangeOf β).zStar N H U) * min 1 (U / lScale N ^ (-w'))))))) <
      (rangeOf β).nSet N H U *
        (lScale N ^ (-(0.005 : ℝ)) * N * l * lScale N ^ (-w) * (rangeOf β).xi β N H U)

/-- rev3 L1873-1875 (B.5.10).  Proof: stability from the start `a + σ` (`multAux_stab`,
`C_1 = (1 + 2L_p) C_s`); `d(z_j, z_k) ≤ 2L_p(2C_1η + l + 2W) ≤ 2L_p(2C_1 + 3)W`
(`multAux_encounter_dist`, `l ≤ b ≤ η ≤ W`); the errors from the new start vanish at `0` and are
`C_1η`-Lipschitz (`multAux_errPos_lip`), so the new reference positions differ from the actual
ones by `≤ C_1 η (s - σ)` each. -/
theorem third_restart : ThirdRestartStatement := by
  intro ω T β c C₀ κ χ W n fin ϕ Cg hP B Cs Δ hB hCs hΔ
  obtain ⟨_, _, Lip, -, -, -, hcon⟩ := pathAux_consts hP
  have hT := hP.T_pos
  have hω : ω = 1 ∨ ω = -1 := by simpa using hP.ω_mem
  obtain ⟨Lp, hLp⟩ : ∃ Lp : ℝ, Lp = max Lip 1 := ⟨_, rfl⟩
  have hLp1 : 1 ≤ Lp := by rw [hLp]; exact le_max_right _ _
  have hLipLp : Lip ≤ Lp := by rw [hLp]; exact le_max_left _ _
  have hLp0 : 0 ≤ Lp := by linarith
  obtain ⟨C1, hC1⟩ : ∃ C1 : ℝ, C1 = (1 + 2 * Lp) * Cs := ⟨_, rfl⟩
  have hC10 : 0 ≤ C1 := by rw [hC1]; exact mul_nonneg (by linarith) hCs.le
  obtain ⟨Cst, hCst⟩ : ∃ Cst : ℝ, Cst = max (max 1 (2 * C1)) (2 * Lp * (2 * C1 + 3)) :=
    ⟨_, rfl⟩
  have hc1 : 1 ≤ Cst := by rw [hCst]; exact (le_max_left _ _).trans (le_max_left _ _)
  have hc2 : 2 * C1 ≤ Cst := by rw [hCst]; exact (le_max_right _ _).trans (le_max_left _ _)
  have hc3 : 2 * Lp * (2 * C1 + 3) ≤ Cst := by rw [hCst]; exact le_max_right _ _
  refine ⟨Cst, hc1, ?_⟩
  intro f φ N Kε hS Φ hΦ Z₀ ts hts hbs U H a LJ hsc hat w l hV hb j k σ s hσ0 hσs hsts hxl hvW
  set pd : PathData N := ⟨β, κ, T, fin, f, referenceDensity ϕ Cg W fin φ N, φ, Kε, χ, Φ⟩
    with hpd
  have hN2 : 2 ≤ N := hS.two_le
  obtain ⟨-, -, hLipφ⟩ := hcon f φ N Kε hS
  have hLipφ' : ∀ s ∈ Set.Icc (-1 : ℝ) (T + 1), ∀ t ∈ Set.Icc (-1 : ℝ) (T + 1),
      ∀ z z' : Phase, ‖φ s t z - φ s t z'‖ ≤ Lp * ‖z - z'‖ := fun s hs t ht z z' =>
    (hLipφ s hs t ht z z').trans (mul_le_mul_of_nonneg_right hLipLp (norm_nonneg _))
  have hcomp : ∀ s t r z, φ s t (φ t r z) = φ s r z :=
    IsVlasovCharacteristic.comp hω hS.sol hS.char
  have hself : ∀ t z, φ t t z = z := hS.char.self
  have hrr : rangeOf β = stdRange ∨ rangeOf β = extRange := by
    unfold rangeOf; split_ifs <;> simp
  obtain ⟨hH0, -, -, -, -, -, -, -⟩ := scale_exponents hrr hN2 hsc
  obtain ⟨hbη, hηW, -, -⟩ := multAux_scales hP.β_mem hN2 hsc hV
  obtain ⟨ha0, -⟩ := secAux_scale_basic hsc hH0 hΔ hT
  set η := etaScale β N with hη
  set Wv := lScale N ^ (-w) with hWv
  have hη0 : 0 ≤ η := thirdAux_eta_nonneg β N
  have hlW : l ≤ Wv := hb.trans (hbη.trans hηW)
  have htsT : ts ≤ T := hts.2
  have ha' : 0 ≤ a + σ := by linarith
  -- stability from the start `a + σ`
  have hstab : ∀ r ∈ Set.Icc (0 : ℝ) (s - σ), ∀ j,
      phaseDist (Φ (a + σ + r) Z₀ j) (φ (a + σ + r) (a + σ) (Φ (a + σ) Z₀ j)) ≤ C1 * η := by
    intro r hr j
    have := multAux_stab hLipφ' hLp0 hcomp (fun t ht j => (hbs t ht).2 j) htsT ha'
      (t := a + σ + r) (by linarith [hr.1]) (by linarith [hr.2]) j (Φ := Φ) (Z₀ := Z₀)
    rw [hC1]
    calc phaseDist (Φ (a + σ + r) Z₀ j) (φ (a + σ + r) (a + σ) (Φ (a + σ) Z₀ j))
        ≤ (1 + 2 * Lp) * (Cs * η) := this
      _ = (1 + 2 * Lp) * Cs * η := by ring
  have he : a + σ + (s - σ) = a + s := by ring
  have hsσ : s - σ ∈ Set.Icc (0 : ℝ) (s - σ) := ⟨by linarith, le_rfl⟩
  have hstj := hstab (s - σ) hsσ j
  have hstk := hstab (s - σ) hsσ k
  rw [he] at hstj hstk
  refine ⟨?_, ?_⟩
  · obtain ⟨-, hd⟩ := multAux_encounter_dist hLipφ' hLp0 hcomp hself (a := a + σ) (t := a + s)
      ⟨ha', by linarith⟩ ⟨by linarith, by linarith⟩ hstj hstk
    have hD : phaseDist (Φ (a + s) Z₀ j) (Φ (a + s) Z₀ k) ≤ l + 2 * Wv := by
      unfold phaseDist; linarith
    calc phaseDist (Φ (a + σ) Z₀ j) (Φ (a + σ) Z₀ k)
        ≤ 2 * Lp * (2 * (C1 * η) + phaseDist (Φ (a + s) Z₀ j) (Φ (a + s) Z₀ k)) := hd
      _ ≤ 2 * Lp * (2 * (C1 * Wv) + (Wv + 2 * Wv)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have : C1 * η ≤ C1 * Wv := mul_le_mul_of_nonneg_left hηW hC10
          linarith
      _ = 2 * Lp * (2 * C1 + 3) * Wv := by ring
      _ ≤ Cst * Wv := mul_le_mul_of_nonneg_right hc3 (thirdAux_lpow_nonneg N _)
  · have hlip : ∀ j, ‖pd.errPos Z₀ (a + σ) (s - σ) j‖ ≤ C1 * η * (s - σ) := by
      intro j
      have h := multAux_errPos_lip pd hΦ hS.char Z₀ (a + σ) (s - σ) (C1 * η) j
        (fun r hr => hstab r hr j) (s - σ) hsσ 0 ⟨le_rfl, by linarith⟩
      have h0 : pd.errPos Z₀ (a + σ) 0 j = 0 := by
        simp only [hpd, PathData.errPos, refPos, add_zero, hself, sub_self]
      rw [h0, sub_zero, sub_zero, abs_of_nonneg (by linarith)] at h
      exact h
    have hid : refPos φ (a + σ) (s - σ) (Φ (a + σ) Z₀ j) -
        refPos φ (a + σ) (s - σ) (Φ (a + σ) Z₀ k) =
        ((Φ (a + s) Z₀ j).1 - (Φ (a + s) Z₀ k).1) - pd.errPos Z₀ (a + σ) (s - σ) j +
          pd.errPos Z₀ (a + σ) (s - σ) k := by
      simp only [hpd, PathData.errPos, he]; abel
    rw [hid]
    have h1 := hlip j
    have h2 := hlip k
    have h3 : 0 ≤ C1 * η * (s - σ) := mul_nonneg (mul_nonneg hC10 hη0) (by linarith)
    calc ‖((Φ (a + s) Z₀ j).1 - (Φ (a + s) Z₀ k).1) - pd.errPos Z₀ (a + σ) (s - σ) j +
          pd.errPos Z₀ (a + σ) (s - σ) k‖
        ≤ ‖(Φ (a + s) Z₀ j).1 - (Φ (a + s) Z₀ k).1‖ + ‖pd.errPos Z₀ (a + σ) (s - σ) j‖ +
            ‖pd.errPos Z₀ (a + σ) (s - σ) k‖ := by
          refine (norm_add_le _ _).trans ?_
          linarith [norm_sub_le ((Φ (a + s) Z₀ j).1 - (Φ (a + s) Z₀ k).1)
            (pd.errPos Z₀ (a + σ) (s - σ) j)]
      _ ≤ l + 2 * C1 * η * (s - σ) := by linarith
      _ ≤ l + Cst * η * (s - σ) := by
          have : 2 * C1 * η * (s - σ) ≤ Cst * η * (s - σ) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc2 hη0) (by linarith)
          linarith

/-- `2^{3/2} ≤ 3`. -/
theorem thirdAux_two_rpow : (2 : ℝ) ^ (3 / 2 : ℝ) ≤ 3 := by
  have h0 : 0 ≤ (2 : ℝ) ^ (3 / 2 : ℝ) := Real.rpow_nonneg (by norm_num) _
  have h : ((2 : ℝ) ^ (3 / 2 : ℝ)) ^ 2 = 8 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
      show (3 / 2 : ℝ) * ((2 : ℕ) : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    norm_num
  nlinarith

/-- A dyadic step: for `0 < x ≤ y ≤ x 2^N` there is `m ≤ N` with `y ≤ x 2^m ≤ 2y`. -/
theorem thirdAux_dyadic {x y : ℝ} {N : ℕ} (hx : 0 < x) (hxy : x ≤ y) (hyN : y ≤ x * 2 ^ N) :
    ∃ m : ℕ, m ≤ N ∧ y ≤ x * 2 ^ m ∧ x * 2 ^ m ≤ 2 * y := by
  have hy : 0 < y := hx.trans_le hxy
  have hq1 : 1 ≤ y / x := by rw [le_div_iff₀ hx]; linarith
  have hq0 : 0 < y / x := by linarith
  set t := Real.logb 2 (y / x) with ht
  have ht0 : 0 ≤ t := Real.logb_nonneg (by norm_num) hq1
  have htN : t ≤ N := by
    rw [ht, Real.logb_le_iff_le_rpow (by norm_num) hq0, Real.rpow_natCast, div_le_iff₀ hx]
    linarith
  have h2t : (2 : ℝ) ^ t = y / x := Real.rpow_logb (by norm_num) (by norm_num) hq0
  refine ⟨⌈t⌉₊, Nat.ceil_le.2 htN, ?_, ?_⟩
  · have h1 : (2 : ℝ) ^ t ≤ (2 : ℝ) ^ (⌈t⌉₊ : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.le_ceil t)
    rw [h2t, Real.rpow_natCast, div_le_iff₀ hx] at h1
    linarith
  · have h1 : (2 : ℝ) ^ (⌈t⌉₊ : ℝ) ≤ (2 : ℝ) ^ (t + 1) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.ceil_lt_add_one ht0).le
    rw [Real.rpow_add (by norm_num), Real.rpow_one, h2t, Real.rpow_natCast] at h1
    have : x * 2 ^ ⌈t⌉₊ ≤ x * (y / x * 2) := mul_le_mul_of_nonneg_left h1 hx.le
    rw [show x * (y / x * 2) = 2 * y by field_simp] at this
    exact this

/-- rev3 L1870-1882 (B.5.10).  Proof: `thirdAux_dyadic` for `W/V ∈ [1, 2^N]` and for
`l/ε ∈ [1, 2^N]` (`l ≤ b ≤ 1`, `ε ≥ 1/N`, `N < 2^N`); `L^{-w̄} = V 2^m` (`wGrid`), so
`0 ≤ w - w̄ ≤ log_L 2` and `K/K̄ = L^{3(max(w,0) - max(w̄,0))/2} ≤ 2^{3/2} ≤ 3`. -/
theorem third_grid : ThirdGridStatement := by
  intro β hβ N hN2 T Δ U H a LJ hsc w l hV hWN hε hb
  have hL : 1 < lScale N := one_lt_lScale hN2
  have hL0 : 0 < lScale N := by linarith
  have hrr : rangeOf β = stdRange ∨ rangeOf β = extRange := by
    unfold rangeOf; split_ifs <;> simp
  obtain ⟨hH0, -, -, -, -, -, -, -⟩ := scale_exponents hrr hN2 hsc
  have hV0 : 0 < (rangeOf β).Vcut N H U := by
    unfold PathRange.Vcut; exact mul_pos (inv_pos.2 hH0) (Real.rpow_pos_of_pos hL0 _)
  obtain ⟨m, hm, hm1, hm2⟩ := thirdAux_dyadic hV0 hV hWN
  have hWg : lScale N ^ (-wGrid β N H U m) = (rangeOf β).Vcut N H U * 2 ^ m := by
    unfold wGrid
    rw [neg_neg, Real.rpow_logb hL0 hL.ne' (by positivity)]
  -- the radius
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hε0 : 0 < cutoffScale β N := by unfold cutoffScale; positivity
  have hb1 : (rangeOf β).bsc N ≤ 1 := by
    unfold PathRange.bsc
    refine Real.rpow_le_one_of_one_le_of_nonpos hL.le ?_
    rcases hrr with h | h <;> rw [h] <;> norm_num [stdRange, extRange]
  have hεN : (1 : ℝ) ≤ cutoffScale β N * 2 ^ N := by
    have h1 : (N : ℝ) ^ (-1 : ℝ) ≤ cutoffScale β N := by
      unfold cutoffScale
      exact Real.rpow_le_rpow_of_exponent_le hNr (by linarith [hβ.2])
    have h2 : (N : ℝ) < 2 ^ N := by exact_mod_cast Nat.lt_two_pow_self
    rw [Real.rpow_neg_one] at h1
    have h3 : (N : ℝ)⁻¹ * 2 ^ N ≤ cutoffScale β N * 2 ^ N :=
      mul_le_mul_of_nonneg_right h1 (by positivity)
    have h4 : 1 ≤ (N : ℝ)⁻¹ * 2 ^ N := by
      rw [inv_mul_eq_div, le_div_iff₀ (by linarith)]; linarith
    linarith
  obtain ⟨jg, hj, hj1, hj2⟩ := thirdAux_dyadic (N := N) hε0 hε (by linarith)
  -- the smaller intervals
  have hww : wGrid β N H U m ≤ w := by
    have h := hm1
    rw [← hWg] at h
    exact neg_le_neg_iff.1 ((Real.rpow_le_rpow_left_iff hL).1 h)
  have hww2 : w - wGrid β N H U m ≤ Real.logb (lScale N) 2 := by
    have h : lScale N ^ (-wGrid β N H U m) ≤ lScale N ^ (Real.logb (lScale N) 2 + -w) := by
      rw [Real.rpow_add hL0, Real.rpow_logb hL0 hL.ne' (by norm_num), hWg]; exact hm2
    have := (Real.rpow_le_rpow_left_iff hL).1 h
    linarith
  have hmax1 : max (wGrid β N H U m) 0 ≤ max w 0 := max_le_max hww le_rfl
  have hmax2 : max w 0 - max (wGrid β N H U m) 0 ≤ Real.logb (lScale N) 2 := by
    have hl2 : 0 ≤ Real.logb (lScale N) 2 := Real.logb_nonneg hL (by norm_num)
    rcases le_total w 0 with h | h
    · rw [max_eq_right h]; have := le_max_right (wGrid β N H U m) 0; linarith
    · rw [max_eq_left h]; have := le_max_left (wGrid β N H U m) 0; linarith
  have hKeq : ∀ v, (rangeOf β).Ksc N H U v = lScale N ^ (-(((rangeOf β).eV +
      (rangeOf β).theta N H U - hExpo N H - 3 * max v 0) / 2)) := fun v => rfl
  refine ⟨m, jg, hm, hj, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hWg]; exact hm1
  · rw [hWg]; exact hm2
  · rw [hKeq, hKeq]
    exact Real.rpow_le_rpow_of_exponent_le hL.le (by linarith)
  · rw [hKeq, hKeq]
    set g' := ((rangeOf β).eV + (rangeOf β).theta N H U - hExpo N H -
      3 * max (wGrid β N H U m) 0) / 2
    set g := ((rangeOf β).eV + (rangeOf β).theta N H U - hExpo N H - 3 * max w 0) / 2
    have hsplit : lScale N ^ (-g) = lScale N ^ (-g') * lScale N ^ (g' - g) := by
      rw [← Real.rpow_add hL0]; ring_nf
    have hx : lScale N ^ (g' - g) ≤ 3 := by
      have h1 : lScale N ^ (g' - g) ≤ lScale N ^ (Real.logb (lScale N) 2 * (3 / 2)) :=
        Real.rpow_le_rpow_of_exponent_le hL.le (by simp only [g, g']; linarith)
      rw [Real.rpow_mul hL0.le, Real.rpow_logb hL0 hL.ne' (by norm_num)] at h1
      exact h1.trans thirdAux_two_rpow
    rw [hsplit]
    have := Real.rpow_pos_of_pos hL0 (-g')
    nlinarith
  · exact le_min hj1 hb
  · exact (min_le_left _ _).trans hj2

/-- `N² ≤ 2^N` for `N ≥ 4`. -/
theorem thirdAux_sq_le_two_pow {N : ℕ} (hN : 4 ≤ N) : N ^ 2 ≤ 2 ^ N := by
  induction N, hN using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    rw [pow_succ 2 k]
    nlinarith

/-- `N = L^{42}`. -/
theorem thirdAux_N_eq (N : ℕ) : lScale N ^ (42 : ℝ) = N := by
  unfold lScale
  rw [← Real.rpow_mul (Nat.cast_nonneg _), show (1 / 42 : ℝ) * 42 = 1 by norm_num, Real.rpow_one]

/-- `H = L^{-h}` for `H > 0`, `N ≥ 2`. -/
theorem thirdAux_H_eq {N : ℕ} (hN : 2 ≤ N) {H : ℝ} (hH : 0 < H) :
    H = lScale N ^ (-hExpo N H) := by
  have hL := one_lt_lScale hN
  unfold hExpo
  rw [neg_neg, Real.rpow_logb (by linarith) hL.ne' hH]

/-- `ε = L^{-42β}`. -/
theorem thirdAux_eps_eq (β : ℝ) (N : ℕ) : cutoffScale β N = lScale N ^ (-(42 * β)) := by
  have hL0 : 0 ≤ lScale N := Real.rpow_nonneg (Nat.cast_nonneg _) _
  unfold cutoffScale
  rw [← thirdAux_N_eq N, ← Real.rpow_mul hL0]
  ring_nf

/-- rev3 L1910-1912 (B.5.10).  Proof: `L^{-0.005} ε V ξ = L^E` with
`E = -0.005 - 42β + h - (e_V + θ)/3 - Q - θ ≥ -44` (`θ ≤ 3.56`), and `L^{44} ≤ L^{84} = N² ≤ 2^N`
(`N ≥ 4`), so `L^{-0.005} l W ξ ≥ L^E 2^N ≥ 1`. -/
theorem third_cost_large : ThirdCostLargeStatement := by
  intro β hβ
  refine ⟨4, fun N hN T Δ U H a LJ hsc w l hWl hε => ?_⟩
  have hN2 : 2 ≤ N := by omega
  have hL : 1 < lScale N := one_lt_lScale hN2
  have hL0 : 0 < lScale N := by linarith
  have hrr : rangeOf β = stdRange ∨ rangeOf β = extRange := by
    unfold rangeOf; split_ifs <;> simp
  obtain ⟨hH0, -, h0, h1, z0, -, -, -⟩ := scale_exponents hrr hN2 hsc
  obtain ⟨-, heV, -, heT, hzO, -, -, -⟩ := secAux_range_consts (β := β)
  set h := hExpo N H with hh
  set z := (rangeOf β).zStar N H U with hz
  set θ := (rangeOf β).theta N H U with hθ
  have hθe : θ = (rangeOf β).eTheta + h / 2 - 3 * z / 2 := rfl
  have hHe := thirdAux_H_eq hN2 hH0
  have hV : (rangeOf β).Vcut N H U = lScale N ^ (h + -((rangeOf β).eV + θ) / 3) := by
    unfold PathRange.Vcut
    rw [Real.rpow_add hL0]
    nth_rewrite 1 [hHe]
    rw [← hh, Real.rpow_neg hL0.le, inv_inv]
  have hξ : (rangeOf β).xi β N H U = lScale N ^ (-QExp β + -θ) := by
    unfold PathRange.xi
    rw [etaScale_eq β (by omega), Real.rpow_add hL0]
  have hε0 : 0 < cutoffScale β N := by unfold cutoffScale; positivity
  have hξ0 : 0 ≤ (rangeOf β).xi β N H U := by rw [hξ]; positivity
  have hV0 : 0 < (rangeOf β).Vcut N H U := by rw [hV]; positivity
  have hQ : QExp β ≤ 10.5 := by unfold QExp; linarith [hβ.1]
  -- the threshold is at least `L^{-44} 2^N`
  set E := -(0.005 : ℝ) + -(42 * β) + (h + -((rangeOf β).eV + θ) / 3) + (-QExp β + -θ) with hE
  have hE44 : -44 ≤ E := by rw [hE, hθe]; linarith [hβ.2]
  have hprod : lScale N ^ (-(0.005 : ℝ)) * cutoffScale β N * (rangeOf β).Vcut N H U *
      (rangeOf β).xi β N H U = lScale N ^ E := by
    rw [thirdAux_eps_eq, hV, hξ, hE]
    simp only [Real.rpow_add hL0]
  have h44 : lScale N ^ (44 : ℝ) ≤ 2 ^ N := by
    have h84 : lScale N ^ (44 : ℝ) ≤ lScale N ^ ((42 : ℝ) * 2) :=
      Real.rpow_le_rpow_of_exponent_le hL.le (by norm_num)
    rw [Real.rpow_mul hL0.le, thirdAux_N_eq, Real.rpow_two] at h84
    have : ((N : ℝ) ^ 2) ≤ 2 ^ N := by exact_mod_cast thirdAux_sq_le_two_pow hN
    nlinarith
  have hge : 1 ≤ lScale N ^ E * 2 ^ N := by
    have h1 : lScale N ^ (-44 : ℝ) ≤ lScale N ^ E := Real.rpow_le_rpow_of_exponent_le hL.le hE44
    have h2 : lScale N ^ (-44 : ℝ) * lScale N ^ (44 : ℝ) = 1 := by
      rw [← Real.rpow_add hL0]; norm_num
    have h3 : 0 ≤ lScale N ^ (-44 : ℝ) := by positivity
    calc (1 : ℝ) = lScale N ^ (-44 : ℝ) * lScale N ^ (44 : ℝ) := h2.symm
      _ ≤ lScale N ^ (-44 : ℝ) * 2 ^ N := mul_le_mul_of_nonneg_left h44 h3
      _ ≤ lScale N ^ E * 2 ^ N := mul_le_mul_of_nonneg_right h1 (by positivity)
  have hmono : lScale N ^ (-(0.005 : ℝ)) * cutoffScale β N * ((rangeOf β).Vcut N H U * 2 ^ N) *
      (rangeOf β).xi β N H U ≤
      lScale N ^ (-(0.005 : ℝ)) * l * lScale N ^ (-w) * (rangeOf β).xi β N H U := by
    have hl0 : 0 < l := hε0.trans_le hε
    gcongr
  have hNn : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  have : 1 ≤ lScale N ^ (-(0.005 : ℝ)) * l * lScale N ^ (-w) * (rangeOf β).xi β N H U := by
    refine le_trans ?_ hmono
    calc (1 : ℝ) ≤ lScale N ^ E * 2 ^ N := hge
      _ = _ := by rw [← hprod]; ring
  calc (N : ℝ) = N * 1 := (mul_one _).symm
    _ ≤ N * (lScale N ^ (-(0.005 : ℝ)) * l * lScale N ^ (-w) * (rangeOf β).xi β N H U) :=
        mul_le_mul_of_nonneg_left this hNn
    _ = _ := by ring

/-- `log_L min(U, 1) = min(log_L U, 0)`. -/
theorem thirdAux_logb_min {L U : ℝ} (hL : 1 < L) (hU : 0 < U) :
    Real.logb L (min U 1) = min (Real.logb L U) 0 := by
  rcases le_total U 1 with h | h
  · rw [min_eq_left h, min_eq_left (Real.logb_nonpos hL hU.le h)]
  · rw [min_eq_right h, Real.logb_one, min_eq_right (Real.logb_nonneg hL h)]

/-- **The joint term in the extended range** (`joint_term_ext`): for `67/120 < β`, `h < 3`,
`J = N (Hη)(Hξ)² U³` satisfies `J ≤ 1` and `J U L^{6.35} ≤ L^{2.29 - z_*}`; also `η ≤ U`. -/
theorem thirdAux_joint {β : ℝ} (hβ : 67 / 120 < β) (hβ2 : β ≤ 14 / 25) {N : ℕ} (hN : 2 ≤ N)
    {T Δ U H a LJ : ℝ} (hsc : IsPathScale (rangeOf β) N T Δ U H a LJ) (h3 : hExpo N H < 3) :
    N * (H * etaScale β N) * (H * (rangeOf β).xi β N H U) ^ 2 * U ^ 3 ≤ 1 ∧
      N * (H * etaScale β N) * (H * (rangeOf β).xi β N H U) ^ 2 * U ^ 3 *
        (U * lScale N ^ (6.35 : ℝ)) ≤ lScale N ^ (2.29 - (rangeOf β).zStar N H U) ∧
      etaScale β N ≤ U := by
  have hL : 1 < lScale N := one_lt_lScale hN
  have hL0 : 0 < lScale N := by linarith
  have hr : rangeOf β = extRange := by simp [rangeOf, not_le.2 hβ]
  obtain ⟨hH0, hU0, h0, h1, z0, z1, -, hhz⟩ := scale_exponents (Or.inr hr) hN hsc
  set h := hExpo N H with hh
  set z := (rangeOf β).zStar N H U with hz
  set u := Real.logb (lScale N) U with hu
  set Q := QExp β with hQ
  obtain ⟨q0, q1⟩ := QExp_ext hβ hβ2
  have hzO : (rangeOf β).zOff = extRange.zOff := by rw [hr]
  have hzS : (rangeOf β).eSlow = extRange.eSlow := by rw [hr]
  have e1 : extRange.zOff = 4.02 := rfl
  have e2 : extRange.eSlow = 4.77 := rfl
  have hs : ExtExp Q h z := ⟨q0, q1, h0, by rw [hzO, e1] at h1; exact h1,
    z0, by rw [hzS, hzO, e1, e2] at z1; linarith⟩
  have hm : h - min u 0 = z + extRange.zOff := by
    rw [← hzO, ← hhz, thirdAux_logb_min hL hU0]
  obtain ⟨hJ1, hJ2⟩ := joint_term_ext hs hm h3
  have hθ : (rangeOf β).theta N H U = extRange.thetaE h z := by
    have hT : (rangeOf β).eTheta = extRange.eTheta := by rw [hr]
    show (rangeOf β).eTheta + h / 2 - 3 * z / 2 = _
    rw [hT]; rfl
  have hHe : H = lScale N ^ (-h) := thirdAux_H_eq hN hH0
  have hUe : U = lScale N ^ u := (Real.rpow_logb hL0 hL.ne' hU0).symm
  have hηe : etaScale β N = lScale N ^ (-Q) := etaScale_eq β (by omega)
  have hξe : (rangeOf β).xi β N H U = lScale N ^ (-Q + -extRange.thetaE h z) := by
    unfold PathRange.xi; rw [hηe, hθ, Real.rpow_add hL0]
  have hNe : (N : ℝ) = lScale N ^ (42 : ℝ) := (thirdAux_N_eq N).symm
  have hJe : N * (H * etaScale β N) * (H * (rangeOf β).xi β N H U) ^ 2 * U ^ 3 =
      lScale N ^ (42 + (-h + -Q) + (-h + (-Q + -extRange.thetaE h z)) +
        (-h + (-Q + -extRange.thetaE h z)) + u + u + u) := by
    rw [hξe, hηe, hNe]
    nth_rewrite 1 [hHe]; nth_rewrite 1 [hHe]
    nth_rewrite 1 [hUe]
    simp only [Real.rpow_add hL0]
    ring
  refine ⟨?_, ?_, ?_⟩
  · rw [hJe]
    exact Real.rpow_le_one_of_one_le_of_nonpos hL.le (by linarith)
  · rw [hJe]
    nth_rewrite 1 [hUe]
    rw [← Real.rpow_add hL0, ← Real.rpow_add hL0]
    exact Real.rpow_le_rpow_of_exponent_le hL.le (by linarith)
  · rw [hηe, hUe]
    refine Real.rpow_le_rpow_of_exponent_le hL.le ?_
    have : min u 0 ≤ u := min_le_left _ _
    simp only [ExtExp, extRange] at hs hm
    linarith [hs.2.2.2.2.2]

open Classical in
/-- rev3 L2006-2011 (B.5.10).  Proof: `J = N(Hη)(Hξ)²U³ ≤ 1` and
`J U L^{6.35} ≤ L^{2.29-z_*}` (`thirdAux_joint`, `joint_term_ext`).  If `D_1 ≥ U` the bound is
`≤ L^{0.005}(F + 1) ≤ 2 L^{0.005} F`.  If `D_1 < U`, stability gives
`W ≤ |V_j - V_k| ≤ 2C_1η + 2L_p((C_c + 1)U) ≤ C_w U` (`η ≤ U`), so `min(1, U/W) ≥ 1/C_w`, and
`J max(1, U/D_1) ≤ 1 + L^{2.29-z_*}`; `C_e = max(2, C_w)`. -/
theorem third_ext_level : ThirdExtLevelStatement := by
  intro ω T β c C₀ κ χ W n fin ϕ Cg hP B Cs Δ Cc hB hCs hΔ hCc
  obtain ⟨_, _, Lip, -, -, -, hcon⟩ := pathAux_consts hP
  have hT := hP.T_pos
  have hω : ω = 1 ∨ ω = -1 := by simpa using hP.ω_mem
  obtain ⟨Lp, hLp⟩ : ∃ Lp : ℝ, Lp = max Lip 1 := ⟨_, rfl⟩
  have hLp1 : 1 ≤ Lp := by rw [hLp]; exact le_max_right _ _
  have hLipLp : Lip ≤ Lp := by rw [hLp]; exact le_max_left _ _
  have hLp0 : 0 ≤ Lp := by linarith
  obtain ⟨C1, hC1⟩ : ∃ C1 : ℝ, C1 = (1 + 2 * Lp) * Cs := ⟨_, rfl⟩
  have hC10 : 0 ≤ C1 := by rw [hC1]; exact mul_nonneg (by linarith) hCs.le
  obtain ⟨Cw, hCw⟩ : ∃ Cw : ℝ, Cw = 2 * C1 + 2 * Lp * (Cc + 1) := ⟨_, rfl⟩
  have hCw1 : 1 ≤ Cw := by rw [hCw]; nlinarith
  refine ⟨max 2 Cw, by linarith [le_max_left (2 : ℝ) Cw], 0, ?_⟩
  intro f φ N Kε hS _ Φ hΦ Z₀ ts hts hbs U H a LJ hsc hat hβ h3 w hV i j k hj hdk s hs0 hsts
    hvW
  set pd : PathData N := ⟨β, κ, T, fin, f, referenceDensity ϕ Cg W fin φ N, φ, Kε, χ, Φ⟩
    with hpd
  have hN2 : 2 ≤ N := hS.two_le
  have hL : 1 < lScale N := one_lt_lScale hN2
  have hL0 : 0 < lScale N := by linarith
  obtain ⟨hJ1, hJ2, hηU⟩ := thirdAux_joint hβ hP.β_mem.2 hN2 hsc h3
  have hrr : rangeOf β = stdRange ∨ rangeOf β = extRange := by
    unfold rangeOf; split_ifs <;> simp
  obtain ⟨hH0, hU0, -, -, -, -, -, -⟩ := scale_exponents hrr hN2 hsc
  obtain ⟨ha0, -⟩ := secAux_scale_basic hsc hH0 hΔ hT
  set J := (N : ℝ) * (H * etaScale β N) * (H * (rangeOf β).xi β N H U) ^ 2 * U ^ 3 with hJ
  set d := phaseDist (Φ a Z₀ i) (Φ a Z₀ k) with hd
  set F := (rangeOf β).Fnet β N H U w with hF
  set X := lScale N ^ (2.29 - (rangeOf β).zStar N H U) with hX
  set P := lScale N ^ (0.005 : ℝ) with hPd
  set Wv := lScale N ^ (-w) with hWv
  have hF1 : 1 ≤ F := thirdAux_Fnet_ge_one _ β N hH0.le U w
  have hJ0 : 0 ≤ J := by
    have := thirdAux_eta_nonneg β N
    have : 0 ≤ (rangeOf β).xi β N H U :=
      mul_nonneg (thirdAux_eta_nonneg β N) (thirdAux_lpow_nonneg N _)
    positivity
  have hX0 : 0 ≤ X := thirdAux_lpow_nonneg N _
  have hP0 : 0 < P := thirdAux_lpow_pos (by omega) _
  have hW0 : 0 < Wv := thirdAux_lpow_pos (by omega) _
  have hd0 : 0 < d := lt_of_lt_of_le (thirdAux_lpow_pos (by omega) _) hdk
  have hm0 : 0 ≤ min 1 (U / Wv) := le_min zero_le_one (div_nonneg hU0.le hW0.le)
  have hR : 0 ≤ P * (F + X * min 1 (U / Wv)) := by positivity
  rcases le_or_gt U d with hUd | hUd
  · -- `D_1 ≥ U`
    have hmax : max 1 (U / d) = 1 := max_eq_left ((div_le_one hd0).2 hUd)
    rw [hmax, mul_one]
    calc P * (F + J) ≤ P * (2 * F) := mul_le_mul_of_nonneg_left (by linarith) hP0.le
      _ ≤ 2 * (P * (F + X * min 1 (U / Wv))) := by nlinarith [mul_nonneg hX0 hm0]
      _ ≤ max 2 Cw * (P * (F + X * min 1 (U / Wv))) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) hR
  · -- `D_1 < U`: `W ≤ C_w U`
    obtain ⟨_, _, hLipφ⟩ := hcon f φ N Kε hS
    have hLipφ' : ∀ s ∈ Set.Icc (-1 : ℝ) (T + 1), ∀ t ∈ Set.Icc (-1 : ℝ) (T + 1),
        ∀ z z' : Phase, ‖φ s t z - φ s t z'‖ ≤ Lp * ‖z - z'‖ := fun s hs t ht z z' =>
      (hLipφ s hs t ht z z').trans (mul_le_mul_of_nonneg_right hLipLp (norm_nonneg _))
    have hcomp : ∀ s t r z, φ s t (φ t r z) = φ s r z :=
      IsVlasovCharacteristic.comp hω hS.sol hS.char
    have hself : ∀ t z, φ t t z = z := hS.char.self
    have htsT : ts ≤ T := hts.2
    have hstab : ∀ j, phaseDist (Φ (a + s) Z₀ j) (φ (a + s) a (Φ a Z₀ j)) ≤
        C1 * etaScale β N := by
      intro j
      have := multAux_stab hLipφ' hLp0 hcomp (fun t ht j => (hbs t ht).2 j) htsT ha0
        (t := a + s) (by linarith) hsts j (Φ := Φ) (Z₀ := Z₀)
      rw [hC1]
      calc phaseDist (Φ (a + s) Z₀ j) (φ (a + s) a (Φ a Z₀ j))
          ≤ (1 + 2 * Lp) * (Cs * etaScale β N) := this
        _ = (1 + 2 * Lp) * Cs * etaScale β N := by ring
    obtain ⟨hd1, -⟩ := multAux_encounter_dist hLipφ' hLp0 hcomp hself (a := a) (t := a + s)
      ⟨ha0, by linarith⟩ ⟨by linarith, by linarith⟩ (hstab j) (hstab k)
    have hjp := (Finset.mem_filter.1 hj).2
    obtain ⟨-, -, hdij, -⟩ := hjp
    have hdjk : phaseDist (Φ a Z₀ j) (Φ a Z₀ k) ≤ (Cc + 1) * U := by
      have h1 := multAux_dist_triangle (Φ a Z₀ j) (Φ a Z₀ i) (Φ a Z₀ k)
      have h2 : phaseDist (Φ a Z₀ j) (Φ a Z₀ i) ≤ Cc * U := by
        rw [multAux_dist_comm]; exact hdij
      have h3 : phaseDist (Φ a Z₀ i) (Φ a Z₀ k) < U := hUd
      linarith
    have hvd : ‖(Φ (a + s) Z₀ j).2 - (Φ (a + s) Z₀ k).2‖ ≤
        phaseDist (Φ (a + s) Z₀ j) (Φ (a + s) Z₀ k) := by
      unfold phaseDist; linarith [norm_nonneg ((Φ (a + s) Z₀ j).1 - (Φ (a + s) Z₀ k).1)]
    have hWU : Wv ≤ Cw * U := by
      have h1 : C1 * etaScale β N ≤ C1 * U := mul_le_mul_of_nonneg_left hηU hC10
      have h2 : 2 * Lp * phaseDist (Φ a Z₀ j) (Φ a Z₀ k) ≤ 2 * Lp * ((Cc + 1) * U) :=
        mul_le_mul_of_nonneg_left hdjk (by linarith)
      rw [hCw]; nlinarith
    have hmin : 1 / Cw ≤ min 1 (U / Wv) := by
      refine le_min ((div_le_one (by linarith)).2 hCw1) ?_
      rw [div_le_div_iff₀ (by linarith) hW0]; linarith
    have hmax : max 1 (U / d) ≤ 1 + U * lScale N ^ (6.35 : ℝ) := by
      refine max_le (by nlinarith [thirdAux_lpow_pos (N := N) (by omega) (6.35 : ℝ)]) ?_
      have : U / d ≤ U / lScale N ^ (-(6.35 : ℝ)) :=
        div_le_div_of_nonneg_left hU0.le (thirdAux_lpow_pos (by omega) _) hdk
      rw [Real.rpow_neg hL0.le, div_inv_eq_mul] at this
      linarith
    have hJm : J * max 1 (U / d) ≤ 1 + X := by
      calc J * max 1 (U / d) ≤ J * (1 + U * lScale N ^ (6.35 : ℝ)) :=
            mul_le_mul_of_nonneg_left hmax hJ0
        _ = J + J * (U * lScale N ^ (6.35 : ℝ)) := by ring
        _ ≤ 1 + X := add_le_add hJ1 hJ2
    have hXm : X ≤ Cw * (X * min 1 (U / Wv)) := by
      have : X * (1 / Cw) ≤ X * min 1 (U / Wv) := mul_le_mul_of_nonneg_left hmin hX0
      have e : Cw * (X * (1 / Cw)) = X := by field_simp
      calc X = Cw * (X * (1 / Cw)) := e.symm
        _ ≤ Cw * (X * min 1 (U / Wv)) := mul_le_mul_of_nonneg_left this (by linarith)
    calc P * (F + J * max 1 (U / d)) ≤ P * (F + (1 + X)) :=
          mul_le_mul_of_nonneg_left (by linarith) hP0.le
      _ ≤ P * (max 2 Cw * (F + X * min 1 (U / Wv))) := by
          refine mul_le_mul_of_nonneg_left ?_ hP0.le
          have h2 : 2 ≤ max 2 Cw := le_max_left _ _
          have hc : Cw ≤ max 2 Cw := le_max_right _ _
          have hXm0 : 0 ≤ X * min 1 (U / Wv) := mul_nonneg hX0 hm0
          have i1 : 2 * F ≤ max 2 Cw * F := mul_le_mul_of_nonneg_right h2 (by linarith)
          have i2 : Cw * (X * min 1 (U / Wv)) ≤ max 2 Cw * (X * min 1 (U / Wv)) :=
            mul_le_mul_of_nonneg_right hc hXm0
          have e : max 2 Cw * (F + X * min 1 (U / Wv)) =
              max 2 Cw * F + max 2 Cw * (X * min 1 (U / Wv)) := by ring
          rw [e]
          linarith
      _ = max 2 Cw * (P * (F + X * min 1 (U / Wv))) := by ring

/-! ### The exponent arithmetic of the cost (`third_cost_std`, `third_cost_ext`) -/
/-- The parameter values of the two ranges. -/
theorem thirdAux_range {β : ℝ} (hβ : β ∈ Set.Icc (1 / 2 : ℝ) (14 / 25)) :
    (β ≤ 67 / 120 ∧ (rangeOf β).eV = 14.19 ∧ (rangeOf β).eTheta = 1.43 ∧
      (rangeOf β).zOff = 4.26 ∧ (rangeOf β).eSlow = 4.73 ∧ (rangeOf β).eb = -12.5 ∧
      9.275 ≤ QExp β ∧ QExp β ≤ 10.5) ∨
    (67 / 120 < β ∧ (rangeOf β).eV = 14.31 ∧ (rangeOf β).eTheta = 1.13 ∧
      (rangeOf β).zOff = 4.02 ∧ (rangeOf β).eSlow = 4.77 ∧ (rangeOf β).eb = -12.5 ∧
      9.24 ≤ QExp β ∧ QExp β ≤ 9.275) := by
  rcases le_or_gt β (67 / 120) with hb | hb
  · left
    have hr : rangeOf β = stdRange := by simp [rangeOf, hb]
    obtain ⟨q0, q1⟩ := QExp_std hβ.1 hb
    rw [hr]; exact ⟨hb, rfl, rfl, rfl, rfl, rfl, q0, q1⟩
  · right
    have hr : rangeOf β = extRange := by simp [rangeOf, not_le.2 hb]
    obtain ⟨q0, q1⟩ := QExp_ext hb hβ.2
    rw [hr]; exact ⟨hb, rfl, rfl, rfl, rfl, rfl, q0, q1⟩

/-- The exponent inequalities of the cost (both ranges): `γ_1 ≥ h`; the `F`-terms with the
factor `L^{0.025+z_*}`; `Hb/ξ`; `N H K̄² min(W̄³,1) η⁴/ξ`. -/
theorem thirdAux_expo {eV eT zOff eSlow eb Q h z θ v : ℝ}
    (hR : (eV = 14.19 ∧ eT = 1.43 ∧ zOff = 4.26 ∧ eSlow = 4.73 ∧ eb = -12.5 ∧ 9.275 ≤ Q ∧
        Q ≤ 10.5) ∨
      (eV = 14.31 ∧ eT = 1.13 ∧ zOff = 4.02 ∧ eSlow = 4.77 ∧ eb = -12.5 ∧ 9.24 ≤ Q ∧ Q ≤ 9.275))
    (h0 : 0 ≤ h) (h1 : h ≤ zOff) (z0 : 0 ≤ z) (z1 : z ≤ eSlow - zOff)
    (hθ : θ = eT + h / 2 - 3 * z / 2) (hv : v ≤ (eV + θ) / 3 - h) :
    h ≤ (eV + θ - h - 3 * max v 0) / 2 ∧
      0.025 + z + θ - Q + (eV + θ - h - 3 * max v 0) / 2 - h + v ≤ 0 ∧
      0.025 + z + 2 * θ - Q + v ≤ 0 ∧ 0.025 + z - h + eb + Q + θ ≤ 0 ∧
      0.015 + 42 - eV - 3 * Q ≤ 0 := by
  subst hθ
  rcases le_total v 0 with hv0 | hv0
  · rw [max_eq_right hv0]
    rcases hR with ⟨rfl, rfl, rfl, rfl, rfl, q0, q1⟩ | ⟨rfl, rfl, rfl, rfl, rfl, q0, q1⟩ <;>
      refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> linarith
  · rw [max_eq_left hv0]
    rcases hR with ⟨rfl, rfl, rfl, rfl, rfl, q0, q1⟩ | ⟨rfl, rfl, rfl, rfl, rfl, q0, q1⟩ <;>
      refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> linarith

/-- The exponent of `N H³ min(U³,1) η³ L^{-θ}` with the factor `L^{0.025+z_*}` (standard range,
or extended range with `h ≥ 3`). -/
theorem thirdAux_expo4 {eT zOff Q h z θ : ℝ}
    (hR : (eT = 1.43 ∧ zOff = 4.26 ∧ 9.275 ≤ Q) ∨ (eT = 1.13 ∧ zOff = 4.02 ∧ 9.24 ≤ Q ∧ 3 ≤ h))
    (h0 : 0 ≤ h) (z0 : 0 ≤ z) (hθ : θ = eT + h / 2 - 3 * z / 2) :
    0.025 + 42 - 2 * z - 3 * zOff - 3 * Q - θ ≤ 0 := by
  subst hθ
  rcases hR with ⟨rfl, rfl, q0⟩ | ⟨rfl, rfl, q0, h3⟩ <;> linarith

/-- The exponent of the extended level term (`ext_final`, with `min(1, U/W̄) ≤ (U/W̄)^{1/2}`). -/
theorem thirdAux_expo8 {Q h z θ v u : ℝ} (q0 : 9.24 ≤ Q) (h0 : 0 ≤ h) (z0 : 0 ≤ z)
    (hθ : θ = 1.13 + h / 2 - 3 * z / 2) (hu : u ≤ h - z - 4.02) :
    2.315 + θ - Q + (14.31 + θ - h - 3 * max v 0) / 2 - h + v + (u + v) / 2 ≤ 0 := by
  subst hθ
  rcases le_total v 0 with hv0 | hv0
  · rw [max_eq_right hv0]; linarith
  · rw [max_eq_left hv0]; linarith


/-- The scales as powers of `L`. -/
theorem thirdAux_forms {β : ℝ} {N : ℕ} (hN : 2 ≤ N)
    {T Δ U H a LJ : ℝ} (hsc : IsPathScale (rangeOf β) N T Δ U H a LJ) :
    H = lScale N ^ (-hExpo N H) ∧ etaScale β N = lScale N ^ (-QExp β) ∧
      (rangeOf β).xi β N H U = lScale N ^ (-QExp β + -(rangeOf β).theta N H U) ∧
      cutoffScale β N = lScale N ^ (2 * QExp β - 42) ∧ (N : ℝ) = lScale N ^ (42 : ℝ) ∧
      min U 1 = lScale N ^ (hExpo N H - (rangeOf β).zStar N H U - (rangeOf β).zOff) ∧
      (rangeOf β).Vcut N H U =
        lScale N ^ (hExpo N H + -((rangeOf β).eV + (rangeOf β).theta N H U) / 3) := by
  have hL : 1 < lScale N := one_lt_lScale hN
  have hL0 : 0 < lScale N := by linarith
  have hrr : rangeOf β = stdRange ∨ rangeOf β = extRange := by
    unfold rangeOf; split_ifs <;> simp
  obtain ⟨hH0, hU0, -, -, -, -, -, hhz⟩ := scale_exponents hrr hN hsc
  have hHe := thirdAux_H_eq hN hH0
  refine ⟨hHe, etaScale_eq β (by omega), ?_, ?_, (thirdAux_N_eq N).symm, ?_, ?_⟩
  · unfold PathRange.xi
    rw [etaScale_eq β (by omega), Real.rpow_add hL0]
  · rw [thirdAux_eps_eq]; congr 1; unfold QExp; ring
  · calc min U 1 = lScale N ^ (Real.logb (lScale N) (min U 1)) :=
          (Real.rpow_logb hL0 hL.ne' (lt_min hU0 one_pos)).symm
      _ = _ := by congr 1; linarith
  · have hinv : H⁻¹ = lScale N ^ hExpo N H := by
      conv_lhs => rw [hHe]
      rw [Real.rpow_neg hL0.le, inv_inv]
    unfold PathRange.Vcut
    rw [Real.rpow_add hL0, hinv]

/-- `min(U³, 1) = min(U, 1)³`. -/
theorem thirdAux_min_cube {U : ℝ} (hU : 0 ≤ U) : min (U ^ 3) 1 = (min U 1) ^ 3 := by
  rcases le_total U 1 with h | h
  · rw [min_eq_left h, min_eq_left (pow_le_one₀ hU h)]
  · rw [min_eq_right h, min_eq_right (one_le_pow₀ h), one_pow]

/-- `min(1, L^x) ≤ L^{x/2}`. -/
theorem thirdAux_min_sqrt {L x : ℝ} (hL : 1 < L) : min 1 (L ^ x) ≤ L ^ (x / 2) := by
  rcases le_total x 0 with h | h
  · exact (min_le_right _ _).trans (Real.rpow_le_rpow_of_exponent_le hL.le (by linarith))
  · refine (min_le_left _ _).trans ?_
    exact Real.one_le_rpow hL.le (by linarith)

/-- `min((L^{-v})³, 1) ≤ L^{-3 max(v,0)}`. -/
theorem thirdAux_min_W {L v : ℝ} (hL : 1 < L) :
    min ((L ^ (-v)) ^ 3) 1 ≤ L ^ (-(3 * max v 0)) := by
  have hL0 : 0 < L := by linarith
  rcases le_total v 0 with h | h
  · rw [max_eq_right h]; simp
  · rw [max_eq_left h]
    refine (min_le_left _ _).trans (le_of_eq ?_)
    rw [← Real.rpow_natCast, ← Real.rpow_mul hL0.le]; congr 1; push_cast; ring

/-- Comparison of products of powers of `L > 1` (shape of the `F`-terms). -/
theorem thirdAux_cmp1 {L k a b s c d e f : ℝ} (hL : 1 < L)
    (E : k + (a - b) ≤ s + (c + d + e + f)) :
    L ^ k * (L ^ a / L ^ b) ≤ L ^ s * (L ^ c * L ^ d * L ^ e * L ^ f) := by
  have hL0 : 0 < L := by linarith
  rw [← Real.rpow_sub hL0, ← Real.rpow_add hL0, ← Real.rpow_add hL0, ← Real.rpow_add hL0,
    ← Real.rpow_add hL0, ← Real.rpow_add hL0]
  exact Real.rpow_le_rpow_of_exponent_le hL.le E

/-- Comparison of products of powers of `L > 1` (shape of `Hb/ξ`). -/
theorem thirdAux_cmp2 {L k a b s c : ℝ} (hL : 1 < L) (E : k + (a + b) ≤ s + c) :
    L ^ k * (L ^ a * L ^ b) ≤ L ^ s * L ^ c := by
  have hL0 : 0 < L := by linarith
  rw [← Real.rpow_add hL0, ← Real.rpow_add hL0, ← Real.rpow_add hL0]
  exact Real.rpow_le_rpow_of_exponent_le hL.le E

/-- Comparison of products of powers of `L > 1` (shape of `H³ min(U³,1) ξ`). -/
theorem thirdAux_cmp3 {L k a b c s d : ℝ} (hL : 1 < L) (E : k + (3 * a + 3 * b + c) ≤ s + d) :
    L ^ k * ((L ^ a) ^ 3 * (L ^ b) ^ 3 * L ^ c) ≤ L ^ s * L ^ d := by
  have hL0 : 0 < L := by linarith
  simp only [← Real.rpow_natCast, ← Real.rpow_mul hL0.le, ← Real.rpow_add hL0]
  exact Real.rpow_le_rpow_of_exponent_le hL.le (by push_cast; linarith)

/-- Comparison of products of powers of `L > 1` (shape of `H min(W̄³,1) K̄² η²`). -/
theorem thirdAux_cmp4 {L a b c d s e f : ℝ} (hL : 1 < L) (E : a + b + 2 * c + 2 * d ≤ s + (e + f)) :
    L ^ a * L ^ b * (L ^ c) ^ 2 * (L ^ d) ^ 2 ≤ L ^ s * (L ^ e * L ^ f) := by
  have hL0 : 0 < L := by linarith
  simp only [← Real.rpow_natCast, ← Real.rpow_mul hL0.le, ← Real.rpow_add hL0]
  exact Real.rpow_le_rpow_of_exponent_le hL.le (by push_cast; linarith)

/-- Comparison of products of powers of `L > 1` (shape of the extended level term). -/
theorem thirdAux_cmp5 {L k a b c d s e f g i : ℝ} (hL : 1 < L)
    (E : k + (a - b + (c + d)) ≤ s + (e + f + g + i)) :
    L ^ k * (L ^ a / L ^ b * (L ^ c * L ^ d)) ≤ L ^ s * (L ^ e * L ^ f * L ^ g * L ^ i) := by
  have hL0 : 0 < L := by linarith
  rw [← Real.rpow_sub hL0, ← Real.rpow_add hL0, ← Real.rpow_add hL0, ← Real.rpow_add hL0,
    ← Real.rpow_add hL0, ← Real.rpow_add hL0, ← Real.rpow_add hL0, ← Real.rpow_add hL0]
  exact Real.rpow_le_rpow_of_exponent_le hL.le E


/-- **The atomic bounds of the cost** (rev3 L1894-1908, L1964-1974, L2011-2015), with
`κ = L^{0.01+z_*}`, `S = L^{-0.015}`, `P₀(v) = N ε L^{-v} ξ`: for `V ≤ L^{-v}`, `K(v) ≤ H`,
`κ H/K(v) ≤ S P₀(v)`, `κ η/ξ ≤ S P₀(v)`; `κ H b ≤ S ξ`; `H min(L^{-3v},1) K(v)² η² ≤ S ε ξ`;
`𝒫 ≤ L^{0.005+z_*} n`; `κ H³ min(U³,1) ξ ≤ S ε` (standard range or `h ≥ 3`); and in the
extended range with `h < 3`, `κ (H/K(v)) L^{2.29-z_*} min(1, U L^v) ≤ S P₀(v)`. -/
theorem thirdAux_atoms {β : ℝ} (hβ : β ∈ Set.Icc (1 / 2 : ℝ) (14 / 25)) {N : ℕ} (hN : 2 ≤ N)
    {T Δ U H a LJ : ℝ} (hsc : IsPathScale (rangeOf β) N T Δ U H a LJ) :
    (∀ v : ℝ, (rangeOf β).Vcut N H U ≤ lScale N ^ (-v) →
      (rangeOf β).Ksc N H U v ≤ H ∧
      lScale N ^ (0.01 + (rangeOf β).zStar N H U) * (H / (rangeOf β).Ksc N H U v) ≤
        lScale N ^ (-(0.015 : ℝ)) *
          (N * cutoffScale β N * lScale N ^ (-v) * (rangeOf β).xi β N H U) ∧
      lScale N ^ (0.01 + (rangeOf β).zStar N H U) * (etaScale β N / (rangeOf β).xi β N H U) ≤
        lScale N ^ (-(0.015 : ℝ)) *
          (N * cutoffScale β N * lScale N ^ (-v) * (rangeOf β).xi β N H U)) ∧
    lScale N ^ (0.01 + (rangeOf β).zStar N H U) * (H * (rangeOf β).bsc N) ≤
      lScale N ^ (-(0.015 : ℝ)) * (rangeOf β).xi β N H U ∧
    (∀ v : ℝ, H * min ((lScale N ^ (-v)) ^ 3) 1 * (rangeOf β).Ksc N H U v ^ 2 *
        etaScale β N ^ 2 ≤
      lScale N ^ (-(0.015 : ℝ)) * (cutoffScale β N * (rangeOf β).xi β N H U)) ∧
    (rangeOf β).Pcal N ≤
      lScale N ^ (0.005 + (rangeOf β).zStar N H U) * ((rangeOf β).nSet N H U : ℝ) ∧
    (β ≤ 67 / 120 ∨ 3 ≤ hExpo N H →
      lScale N ^ (0.01 + (rangeOf β).zStar N H U) *
          (H ^ 3 * min (U ^ 3) 1 * (rangeOf β).xi β N H U) ≤
        lScale N ^ (-(0.015 : ℝ)) * cutoffScale β N) ∧
    (67 / 120 < β → hExpo N H < 3 → ∀ v : ℝ, (rangeOf β).Vcut N H U ≤ lScale N ^ (-v) →
      lScale N ^ (0.01 + (rangeOf β).zStar N H U) * (H / (rangeOf β).Ksc N H U v *
          (lScale N ^ (2.29 - (rangeOf β).zStar N H U) * min 1 (U / lScale N ^ (-v)))) ≤
        lScale N ^ (-(0.015 : ℝ)) *
          (N * cutoffScale β N * lScale N ^ (-v) * (rangeOf β).xi β N H U)) := by
  have hL : 1 < lScale N := one_lt_lScale hN
  have hL0 : 0 < lScale N := by linarith
  obtain ⟨hHe, hηe, hξe, hεe, hNe, hme, hVe⟩ := thirdAux_forms hN hsc
  have hrr : rangeOf β = stdRange ∨ rangeOf β = extRange := by
    unfold rangeOf; split_ifs <;> simp
  obtain ⟨hH0, hU0, h0, h1, z0, z1, -, hhz⟩ := scale_exponents hrr hN hsc
  obtain ⟨-, -, -, -, -, -, heP, -⟩ := secAux_range_consts (β := β)
  have hθ : (rangeOf β).theta N H U =
      (rangeOf β).eTheta + hExpo N H / 2 - 3 * (rangeOf β).zStar N H U / 2 := rfl
  have hR := thirdAux_range hβ
  have hR' : ((rangeOf β).eV = 14.19 ∧ (rangeOf β).eTheta = 1.43 ∧ (rangeOf β).zOff = 4.26 ∧
      (rangeOf β).eSlow = 4.73 ∧ (rangeOf β).eb = -12.5 ∧ 9.275 ≤ QExp β ∧ QExp β ≤ 10.5) ∨
      ((rangeOf β).eV = 14.31 ∧ (rangeOf β).eTheta = 1.13 ∧ (rangeOf β).zOff = 4.02 ∧
      (rangeOf β).eSlow = 4.77 ∧ (rangeOf β).eb = -12.5 ∧ 9.24 ≤ QExp β ∧ QExp β ≤ 9.275) := by
    rcases hR with ⟨-, h⟩ | ⟨-, h⟩
    · exact Or.inl h
    · exact Or.inr h
  have hvb : ∀ v : ℝ, (rangeOf β).Vcut N H U ≤ lScale N ^ (-v) →
      v ≤ ((rangeOf β).eV + (rangeOf β).theta N H U) / 3 - hExpo N H := by
    intro v hv
    rw [hVe] at hv
    have := (Real.rpow_le_rpow_left_iff hL).1 hv
    linarith
  have hγ : ∀ v : ℝ, (rangeOf β).Ksc N H U v = lScale N ^ (-(((rangeOf β).eV +
      (rangeOf β).theta N H U - hExpo N H - 3 * max v 0) / 2)) := fun v => rfl
  obtain ⟨-, -, -, E3, E5⟩ := thirdAux_expo hR' h0 h1 z0 z1 hθ
    (v := ((rangeOf β).eV + (rangeOf β).theta N H U) / 3 - hExpo N H) le_rfl
  refine ⟨fun v hv => ?_, ?_, fun v => ?_, ?_, fun hcase => ?_, fun hb h3 v hv => ?_⟩
  · obtain ⟨G, E1, E2, -, -⟩ := thirdAux_expo hR' h0 h1 z0 z1 hθ (hvb v hv)
    refine ⟨?_, ?_, ?_⟩
    · rw [hγ v]
      conv_rhs => rw [hHe]
      exact Real.rpow_le_rpow_of_exponent_le hL.le (by linarith)
    · have key := thirdAux_cmp1 (k := 0.01 + (rangeOf β).zStar N H U) (s := -(0.015 : ℝ))
        (a := -hExpo N H) (b := -(((rangeOf β).eV + (rangeOf β).theta N H U - hExpo N H -
          3 * max v 0) / 2)) (c := 42) (d := 2 * QExp β - 42) (e := -v)
        (f := -QExp β + -(rangeOf β).theta N H U) hL (by linarith)
      rw [← hHe, ← hNe, ← hεe, ← hξe, ← hγ v] at key
      exact key
    · have key := thirdAux_cmp1 (k := 0.01 + (rangeOf β).zStar N H U) (s := -(0.015 : ℝ))
        (a := -QExp β) (b := -QExp β + -(rangeOf β).theta N H U) (c := 42)
        (d := 2 * QExp β - 42) (e := -v) (f := -QExp β + -(rangeOf β).theta N H U) hL
        (by linarith)
      rw [← hηe, ← hNe, ← hεe, ← hξe] at key
      exact key
  · have key := thirdAux_cmp2 (k := 0.01 + (rangeOf β).zStar N H U) (s := -(0.015 : ℝ))
      (a := -hExpo N H) (b := (rangeOf β).eb) (c := -QExp β + -(rangeOf β).theta N H U) hL
      (by linarith)
    rw [← hHe, ← hξe] at key
    exact key
  · have hm := thirdAux_min_W (v := v) hL
    have h1' := mul_le_mul_of_nonneg_left hm hH0.le
    have h2' := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1'
      (sq_nonneg ((rangeOf β).Ksc N H U v))) (sq_nonneg (etaScale β N))
    refine h2'.trans ?_
    have key := thirdAux_cmp4 (a := -hExpo N H) (b := -(3 * max v 0))
      (c := -(((rangeOf β).eV + (rangeOf β).theta N H U - hExpo N H - 3 * max v 0) / 2))
      (d := -QExp β) (s := -(0.015 : ℝ)) (e := 2 * QExp β - 42)
      (f := -QExp β + -(rangeOf β).theta N H U) hL (by linarith)
    rw [← hHe, ← hηe, ← hεe, ← hξe, ← hγ v] at key
    exact key
  · unfold PathRange.Pcal PathRange.nSet
    calc lScale N ^ (rangeOf β).eP = lScale N ^ (0.005 + (rangeOf β).zStar N H U) *
          lScale N ^ ((rangeOf β).eN - (rangeOf β).zStar N H U) := by
          rw [← Real.rpow_add hL0, heP]; congr 1; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (Nat.le_ceil _) (thirdAux_lpow_nonneg N _)
  · have hR4 : ((rangeOf β).eTheta = 1.43 ∧ (rangeOf β).zOff = 4.26 ∧ 9.275 ≤ QExp β) ∨
        ((rangeOf β).eTheta = 1.13 ∧ (rangeOf β).zOff = 4.02 ∧ 9.24 ≤ QExp β ∧
          3 ≤ hExpo N H) := by
      rcases hR with ⟨-, -, e2, e3, -, -, q0, -⟩ | ⟨hb, -, e2, e3, -, -, q0, -⟩
      · exact Or.inl ⟨e2, e3, q0⟩
      · refine Or.inr ⟨e2, e3, q0, ?_⟩
        rcases hcase with hc | hc
        · linarith
        · exact hc
    have E4 := thirdAux_expo4 hR4 h0 z0 hθ
    rw [thirdAux_min_cube hU0.le, hme]
    have key := thirdAux_cmp3 (k := 0.01 + (rangeOf β).zStar N H U) (s := -(0.015 : ℝ))
      (a := -hExpo N H)
      (b := hExpo N H - (rangeOf β).zStar N H U - (rangeOf β).zOff)
      (c := -QExp β + -(rangeOf β).theta N H U) (d := 2 * QExp β - 42) hL (by linarith)
    rw [← hHe, ← hξe, ← hεe] at key
    exact key
  · obtain ⟨e1, e2, e3, -, -, q0, -⟩ : (rangeOf β).eV = 14.31 ∧ (rangeOf β).eTheta = 1.13 ∧
        (rangeOf β).zOff = 4.02 ∧ (rangeOf β).eSlow = 4.77 ∧ (rangeOf β).eb = -12.5 ∧
        9.24 ≤ QExp β ∧ QExp β ≤ 9.275 := by
      rcases hR with ⟨hb', -⟩ | ⟨-, h⟩
      · linarith
      · exact h
    set u := Real.logb (lScale N) U with hu
    have hUe : U = lScale N ^ u := (Real.rpow_logb hL0 hL.ne' hU0).symm
    have hmu : min u 0 = hExpo N H - (rangeOf β).zStar N H U - (rangeOf β).zOff := by
      rw [← thirdAux_logb_min hL hU0]; linarith
    have hub : u ≤ hExpo N H - (rangeOf β).zStar N H U - 4.02 := by
      rcases min_choice u 0 with hm | hm
      · rw [hm, e3] at hmu; linarith
      · rw [hm, e3] at hmu; linarith
    have hθ' : (rangeOf β).theta N H U =
        1.13 + hExpo N H / 2 - 3 * (rangeOf β).zStar N H U / 2 := by rw [hθ, e2]
    have E8 := thirdAux_expo8 (v := v) q0 h0 z0 hθ' hub
    have hmin : min 1 (U / lScale N ^ (-v)) ≤ lScale N ^ ((u + v) / 2) := by
      have : U / lScale N ^ (-v) = lScale N ^ (u + v) := by
        rw [hUe, ← Real.rpow_sub hL0]; congr 1; ring
      rw [this]; exact thirdAux_min_sqrt hL
    have hK0 : 0 < (rangeOf β).Ksc N H U v := thirdAux_lpow_pos (by omega) _
    have hstep := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hmin (thirdAux_lpow_nonneg N (2.29 - (rangeOf β).zStar N H U)))
      (div_nonneg hH0.le hK0.le)) (thirdAux_lpow_nonneg N (0.01 + (rangeOf β).zStar N H U))
    refine hstep.trans ?_
    have key := thirdAux_cmp5 (k := 0.01 + (rangeOf β).zStar N H U) (s := -(0.015 : ℝ))
      (a := -hExpo N H)
      (b := -(((rangeOf β).eV + (rangeOf β).theta N H U - hExpo N H - 3 * max v 0) / 2))
      (c := 2.29 - (rangeOf β).zStar N H U) (d := (u + v) / 2) (e := 42)
      (f := 2 * QExp β - 42) (g := -v) (i := -QExp β + -(rangeOf β).theta N H U) hL
      (by rw [e1]; linarith)
    rw [← hHe, ← hNe, ← hεe, ← hξe, ← hγ v] at key
    exact key


/-- `L^{0.01} → ∞`: `M L^{-0.01} < 1` eventually. -/
theorem thirdAux_eventually_small (M : ℝ) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → M * lScale N ^ (-(0.01 : ℝ)) < 1 := by
  have h : Filter.Tendsto (fun N : ℕ => (N : ℝ) ^ ((0.01 : ℝ) / 42)) Filter.atTop
      Filter.atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.1 (h.eventually_ge_atTop (M + 1))
  refine ⟨max N₀ 2, fun N hN => ?_⟩
  have hN2 : 2 ≤ N := le_trans (le_max_right _ _) hN
  have hL0 : 0 < lScale N := by linarith [one_lt_lScale hN2]
  have h1 : M + 1 ≤ lScale N ^ (0.01 : ℝ) := by
    have := hN₀ N (le_trans (le_max_left _ _) hN)
    rw [lScale, ← Real.rpow_mul (Nat.cast_nonneg N)]
    convert this using 2
    ring
  have hp : 0 < lScale N ^ (-(0.01 : ℝ)) := Real.rpow_pos_of_pos hL0 _
  have hprod : lScale N ^ (0.01 : ℝ) * lScale N ^ (-(0.01 : ℝ)) = 1 := by
    rw [← Real.rpow_add hL0]; norm_num
  nlinarith [mul_le_mul_of_nonneg_right h1 hp.le]

/-- `T' H/K + 1 ≤ 2 T' H/K` for `K ≤ H`, `T' ≥ 1`. -/
theorem thirdAux_TT {T' H K : ℝ} (hT : 1 ≤ T') (hK : 0 < K) (hKH : K ≤ H) :
    T' * H / K + 1 ≤ 2 * T' * (H / K) := by
  have hx : 1 ≤ H / K := (one_le_div hK).2 hKH
  have : 1 ≤ T' * (H / K) := one_le_mul_of_one_le_of_one_le hT hx
  rw [mul_div_assoc]; linarith

/-- `(H/K) ρ (F + N K W (l + Hξ)² m) = ρ (H/K + η/ξ + N H W (l + Hξ)² m)`, `F = 1 + Kη/(Hξ)`. -/
theorem thirdAux_HD {H K ρ η ξ NN Wx lx mU : ℝ} (hH : 0 < H) (hK : 0 < K) (hξ : 0 < ξ) :
    H / K * (ρ * (1 + K * η / (H * ξ) + NN * K * Wx * (lx + H * ξ) ^ 2 * mU)) =
      ρ * (H / K + η / ξ + NN * H * Wx * (lx + H * ξ) ^ 2 * mU) := by
  field_simp

/-- `(H/K) ρ (F + X m) = ρ (H/K + η/ξ + (H/K) X m)`, `F = 1 + Kη/(Hξ)`. -/
theorem thirdAux_HDe {H K ρ η ξ X m : ℝ} (hH : 0 < H) (hK : 0 < K) (hξ : 0 < ξ) :
    H / K * (ρ * (1 + K * η / (H * ξ) + X * m)) = ρ * (H / K + η / ξ + H / K * (X * m)) := by
  field_simp

/-- The multiplicity term: `κ N H W̄ (l̄ + Hξ)² min(U³,1) ≤ 18 S N l W ξ` for `l̄ ≤ 2l`,
`W̄ ≤ 2W` (case `l ≥ Hξ` by `κ H b ≤ S ξ`, case `l < Hξ` by `κ H³ min(U³,1) ξ ≤ S ε`). -/
theorem thirdAux_X3 {κ S NN H ξ ε b l W lx Wx mU : ℝ} (hκ : 0 ≤ κ) (hS : 0 ≤ S) (hNN : 0 ≤ NN)
    (hH : 0 ≤ H) (hξ : 0 ≤ ξ) (hε : ε ≤ l) (hlb : l ≤ b) (hl : 0 ≤ l) (hW : 0 ≤ W)
    (hlx0 : 0 ≤ lx) (hlx : lx ≤ 2 * l) (hWx : Wx ≤ 2 * W) (hmU0 : 0 ≤ mU)
    (hmU1 : mU ≤ 1) (A3 : κ * (H * b) ≤ S * ξ) (A4 : l < H * ξ → κ * (H ^ 3 * mU * ξ) ≤ S * ε) :
    κ * (NN * H * Wx * (lx + H * ξ) ^ 2 * mU) ≤ 18 * S * (NN * l * W * ξ) := by
  have hHξ : 0 ≤ H * ξ := mul_nonneg hH hξ
  rcases le_or_gt (H * ξ) l with hc | hc
  · have hs : (lx + H * ξ) ^ 2 ≤ 9 * l ^ 2 := by
      have : lx + H * ξ ≤ 3 * l := by linarith
      nlinarith
    calc κ * (NN * H * Wx * (lx + H * ξ) ^ 2 * mU) ≤ κ * (NN * H * (2 * W) * (9 * l ^ 2) * 1) := by
          gcongr
      _ = 18 * (NN * W * l) * (κ * (H * l)) := by ring
      _ ≤ 18 * (NN * W * l) * (κ * (H * b)) := by gcongr
      _ ≤ 18 * (NN * W * l) * (S * ξ) := by gcongr
      _ = 18 * S * (NN * l * W * ξ) := by ring
  · have hs : (lx + H * ξ) ^ 2 ≤ 9 * (H * ξ) ^ 2 := by
      have : lx + H * ξ ≤ 3 * (H * ξ) := by linarith
      nlinarith
    calc κ * (NN * H * Wx * (lx + H * ξ) ^ 2 * mU) ≤
          κ * (NN * H * (2 * W) * (9 * (H * ξ) ^ 2) * mU) := by gcongr
      _ = 18 * (NN * W * ξ) * (κ * (H ^ 3 * mU * ξ)) := by ring
      _ ≤ 18 * (NN * W * ξ) * (S * ε) := mul_le_mul_of_nonneg_left (A4 hc) (by positivity)
      _ ≤ 18 * (NN * W * ξ) * (S * l) := by gcongr
      _ = 18 * S * (NN * l * W * ξ) := by ring

/-- The second-estimate term of the pairs with `k ∉ I`: `(T' H/K̄ + 1) C₂ n N K̄ W̄ min(W̄³,1)
(l̄ + K̄η)² ≤ 40 T' C₂ n S N l W ξ`. -/
theorem thirdAux_B1 {T' H K' C₂ n NN W W' m' l l' η ξ ε b κ S : ℝ} (hT : 1 ≤ T') (hH : 0 < H)
    (hK' : 0 < K') (hK'H : K' ≤ H) (hC₂ : 0 ≤ C₂) (hn : 0 ≤ n) (hNN : 0 ≤ NN) (hW : 0 ≤ W)
    (hW' : 0 ≤ W') (hW2 : W' ≤ 2 * W) (hm0 : 0 ≤ m') (hm1 : m' ≤ 1) (hε : ε ≤ l) (hlb : l ≤ b)
    (hl : 0 ≤ l) (hll : l ≤ l') (hl2 : l' ≤ 2 * l) (hξ : 0 ≤ ξ) (hS : 0 ≤ S) (hκ : 1 ≤ κ)
    (A3 : κ * (H * b) ≤ S * ξ) (A5 : H * m' * K' ^ 2 * η ^ 2 ≤ S * (ε * ξ)) :
    (T' * H / K' + 1) * (C₂ * (n * NN * K' * W' * m' * (l' + K' * η) ^ 2)) ≤
      40 * T' * C₂ * (n * S * (NN * l * W * ξ)) := by
  have hl' : 0 ≤ l' := hl.trans hll
  have hHl : H * l ≤ S * ξ := by
    calc H * l ≤ H * b := by gcongr
      _ ≤ κ * (H * b) := le_mul_of_one_le_left (mul_nonneg hH.le (hl.trans hlb)) hκ
      _ ≤ S * ξ := A3
  have hY : (l' + K' * η) ^ 2 ≤ 2 * l' ^ 2 + 2 * (K' * η) ^ 2 := by
    nlinarith [sq_nonneg (l' - K' * η)]
  have hmain : NN * H * W' * m' * (l' + K' * η) ^ 2 ≤ 20 * S * (NN * l * W * ξ) := by
    calc NN * H * W' * m' * (l' + K' * η) ^ 2 ≤
          NN * H * W' * m' * (2 * l' ^ 2 + 2 * (K' * η) ^ 2) := by gcongr
      _ = 2 * (NN * W' * m' * H * l' ^ 2) + 2 * (NN * W') * (H * m' * K' ^ 2 * η ^ 2) := by ring
      _ ≤ 2 * (NN * (2 * W) * 1 * H * (2 * l) ^ 2) + 2 * (NN * (2 * W)) * (S * (ε * ξ)) := by
          gcongr
      _ = 16 * (NN * W * l) * (H * l) + 4 * (NN * W * ξ) * S * ε := by ring
      _ ≤ 16 * (NN * W * l) * (S * ξ) + 4 * (NN * W * ξ) * S * l := by gcongr
      _ = 20 * S * (NN * l * W * ξ) := by ring
  have e : (T' * H / K' + 1) * (C₂ * (n * NN * K' * W' * m' * (l' + K' * η) ^ 2)) =
      (T' * H + K') * (C₂ * n * (NN * W' * m' * (l' + K' * η) ^ 2)) := by
    field_simp
  have hTH : T' * H + K' ≤ 2 * T' * H := by
    have : H ≤ T' * H := le_mul_of_one_le_left hH.le hT
    linarith
  rw [e]
  calc (T' * H + K') * (C₂ * n * (NN * W' * m' * (l' + K' * η) ^ 2)) ≤
        (2 * T' * H) * (C₂ * n * (NN * W' * m' * (l' + K' * η) ^ 2)) := by gcongr
    _ = 2 * T' * C₂ * n * (NN * H * W' * m' * (l' + K' * η) ^ 2) := by ring
    _ ≤ 2 * T' * C₂ * n * (20 * S * (NN * l * W * ξ)) := by gcongr
    _ = 40 * T' * C₂ * (n * S * (NN * l * W * ξ)) := by ring


/-- `H/K̄ ≤ 3 H/K` for `K ≤ 3 K̄`. -/
theorem thirdAux_HK3 {H K K' : ℝ} (hH : 0 ≤ H) (hK : 0 < K) (hK' : 0 < K') (hKK : K ≤ 3 * K') :
    H / K' ≤ 3 * (H / K) := by
  have h1 : H / K' = H / K * (K / K') := by field_simp
  have h2 : K / K' ≤ 3 := by rw [div_le_iff₀ hK']; linarith
  rw [h1]
  calc H / K * (K / K') ≤ H / K * 3 := mul_le_mul_of_nonneg_left h2 (div_nonneg hH hK.le)
    _ = 3 * (H / K) := by ring

/-- The pairs with `k ∈ I` (level `D_*`): `(T' H/K + 1) n D_*(w,l) ≤ 40 T' n S N l W ξ`. -/
theorem thirdAux_A_std {T' H K η ξ ε b NN W l mU n ρ κ S : ℝ} (hT : 1 ≤ T') (hH : 0 < H)
    (hK : 0 < K) (hKH : K ≤ H) (hη : 0 ≤ η) (hξ : 0 < ξ) (hNN : 0 ≤ NN) (hW : 0 ≤ W)
    (hε : ε ≤ l) (hlb : l ≤ b) (hl : 0 ≤ l) (hmU0 : 0 ≤ mU) (hmU1 : mU ≤ 1) (hn : 0 ≤ n)
    (hρ : 0 ≤ ρ) (hρκ : ρ ≤ κ) (hS : 0 ≤ S)
    (A1 : κ * (H / K) ≤ S * (NN * ε * W * ξ)) (A2 : κ * (η / ξ) ≤ S * (NN * ε * W * ξ))
    (A3 : κ * (H * b) ≤ S * ξ) (A4 : l < H * ξ → κ * (H ^ 3 * mU * ξ) ≤ S * ε) :
    (T' * H / K + 1) * (n * (ρ * (1 + K * η / (H * ξ) + NN * K * W * (l + H * ξ) ^ 2 * mU))) ≤
      40 * T' * (n * S * (NN * l * W * ξ)) := by
  have hκ0 : 0 ≤ κ := hρ.trans hρκ
  have hX := thirdAux_X3 (lx := l) (Wx := W) hκ0 hS hNN hH.le hξ.le hε hlb hl hW hl
    (by linarith) (by linarith) hmU0 hmU1 A3 A4
  have hP0 : S * (NN * ε * W * ξ) ≤ S * (NN * l * W * ξ) := by gcongr
  have hsum := add_le_add (add_le_add (A1.trans hP0) (A2.trans hP0)) hX
  calc (T' * H / K + 1) * (n * (ρ * (1 + K * η / (H * ξ) + NN * K * W * (l + H * ξ) ^ 2 * mU)))
        ≤ (2 * T' * (H / K)) *
          (n * (ρ * (1 + K * η / (H * ξ) + NN * K * W * (l + H * ξ) ^ 2 * mU))) :=
        mul_le_mul_of_nonneg_right (thirdAux_TT hT hK hKH) (by positivity)
    _ = 2 * T' * n * (H / K * (ρ * (1 + K * η / (H * ξ) + NN * K * W * (l + H * ξ) ^ 2 * mU))) := by
        ring
    _ = 2 * T' * n * (ρ * (H / K + η / ξ + NN * H * W * (l + H * ξ) ^ 2 * mU)) := by
        rw [thirdAux_HD hH hK hξ]
    _ ≤ 2 * T' * n * (κ * (H / K + η / ξ + NN * H * W * (l + H * ξ) ^ 2 * mU)) := by gcongr
    _ = 2 * T' * n * (κ * (H / K) + κ * (η / ξ) + κ * (NN * H * W * (l + H * ξ) ^ 2 * mU)) := by
        ring
    _ ≤ 2 * T' * n * (S * (NN * l * W * ξ) + S * (NN * l * W * ξ) + 18 * S * (NN * l * W * ξ)) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = 40 * T' * (n * S * (NN * l * W * ξ)) := by ring

/-- The pairs with `k ∉ I`, second part (level `D_*`): `(T' H/K̄ + 1) C₂ 𝒫 C_l D_*(w̄,l̄) ≤
44 T' C₂ C_l n S N l W ξ`. -/
theorem thirdAux_B2_std {T' H K K' C₂ Cl P n μ ρ κ S η ξ ε b NN W W' l l' mU : ℝ} (hT : 1 ≤ T')
    (hH : 0 < H) (hK : 0 < K) (hK' : 0 < K') (hK'H : K' ≤ H) (hKK : K ≤ 3 * K') (hC₂ : 0 ≤ C₂)
    (hCl : 0 ≤ Cl) (hP0 : 0 ≤ P) (hP : P ≤ μ * n) (hn : 0 ≤ n) (hρ : 0 ≤ ρ)
    (hμρ : μ * ρ ≤ κ) (hκ : 0 ≤ κ)
    (hS : 0 ≤ S) (hη : 0 ≤ η) (hξ : 0 < ξ) (hNN : 0 ≤ NN) (hW : 0 ≤ W) (hW' : 0 ≤ W')
    (hW2 : W' ≤ 2 * W) (hε : ε ≤ l) (hlb : l ≤ b) (hl : 0 ≤ l) (hll : l ≤ l') (hl2 : l' ≤ 2 * l)
    (hmU0 : 0 ≤ mU) (hmU1 : mU ≤ 1)
    (A1 : κ * (H / K) ≤ S * (NN * ε * W * ξ)) (A2 : κ * (η / ξ) ≤ S * (NN * ε * W * ξ))
    (A3 : κ * (H * b) ≤ S * ξ) (A4 : l < H * ξ → κ * (H ^ 3 * mU * ξ) ≤ S * ε) :
    (T' * H / K' + 1) * (C₂ * (P * (Cl * (ρ * (1 + K' * η / (H * ξ) +
        NN * K' * W' * (l' + H * ξ) ^ 2 * mU))))) ≤
      44 * T' * C₂ * Cl * (n * S * (NN * l * W * ξ)) := by
  have hX := thirdAux_X3 (lx := l') (Wx := W') hκ hS hNN hH.le hξ.le hε hlb hl hW
    (hl.trans hll) hl2 hW2 hmU0 hmU1 A3 A4
  have hP0' : S * (NN * ε * W * ξ) ≤ S * (NN * l * W * ξ) := by gcongr
  have hHK : κ * (H / K') ≤ 3 * (S * (NN * l * W * ξ)) := by
    calc κ * (H / K') ≤ κ * (3 * (H / K)) :=
          mul_le_mul_of_nonneg_left (thirdAux_HK3 hH.le hK hK' hKK) hκ
      _ = 3 * (κ * (H / K)) := by ring
      _ ≤ 3 * (S * (NN * l * W * ξ)) := by linarith
  have hsum := add_le_add (add_le_add hHK (A2.trans hP0')) hX
  have hl' : 0 ≤ l' := hl.trans hll
  have hY : 0 ≤ H / K' + η / ξ + NN * H * W' * (l' + H * ξ) ^ 2 * mU := by positivity
  calc (T' * H / K' + 1) * (C₂ * (P * (Cl * (ρ * (1 + K' * η / (H * ξ) +
        NN * K' * W' * (l' + H * ξ) ^ 2 * mU)))))
        ≤ (2 * T' * (H / K')) * (C₂ * (P * (Cl * (ρ * (1 + K' * η / (H * ξ) +
          NN * K' * W' * (l' + H * ξ) ^ 2 * mU))))) :=
        mul_le_mul_of_nonneg_right (thirdAux_TT hT hK' hK'H) (by positivity)
    _ = 2 * T' * C₂ * Cl * P * (H / K' * (ρ * (1 + K' * η / (H * ξ) +
          NN * K' * W' * (l' + H * ξ) ^ 2 * mU))) := by ring
    _ = 2 * T' * C₂ * Cl * P * (ρ * (H / K' + η / ξ + NN * H * W' * (l' + H * ξ) ^ 2 * mU)) := by
        rw [thirdAux_HD hH hK' hξ]
    _ ≤ 2 * T' * C₂ * Cl * (μ * n) *
          (ρ * (H / K' + η / ξ + NN * H * W' * (l' + H * ξ) ^ 2 * mU)) := by gcongr
    _ = 2 * T' * C₂ * Cl * n *
          ((μ * ρ) * (H / K' + η / ξ + NN * H * W' * (l' + H * ξ) ^ 2 * mU)) := by ring
    _ ≤ 2 * T' * C₂ * Cl * n * (κ * (H / K' + η / ξ + NN * H * W' * (l' + H * ξ) ^ 2 * mU)) := by
        gcongr
    _ = 2 * T' * C₂ * Cl * n *
          (κ * (H / K') + κ * (η / ξ) + κ * (NN * H * W' * (l' + H * ξ) ^ 2 * mU)) := by ring
    _ ≤ 2 * T' * C₂ * Cl * n * (3 * (S * (NN * l * W * ξ)) + S * (NN * l * W * ξ) +
          18 * S * (NN * l * W * ξ)) := mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = 44 * T' * C₂ * Cl * (n * S * (NN * l * W * ξ)) := by ring

/-- The pairs with `k ∈ I` (extended level): `(T' H/K + 1) n C_e L^{0.005}(F + X min(1,U/W)) ≤
6 T' C_e n S N l W ξ`. -/
theorem thirdAux_A_ext {T' H K η ξ ε NN W l n ρ κ S X m Ce : ℝ} (hT : 1 ≤ T') (hH : 0 < H)
    (hK : 0 < K) (hKH : K ≤ H) (hη : 0 ≤ η) (hξ : 0 < ξ) (hNN : 0 ≤ NN) (hW : 0 ≤ W)
    (hε : ε ≤ l) (hn : 0 ≤ n) (hρ : 0 ≤ ρ) (hρκ : ρ ≤ κ) (hS : 0 ≤ S) (hX : 0 ≤ X) (hm : 0 ≤ m)
    (hCe : 0 ≤ Ce)
    (A1 : κ * (H / K) ≤ S * (NN * ε * W * ξ)) (A2 : κ * (η / ξ) ≤ S * (NN * ε * W * ξ))
    (A8 : κ * (H / K * (X * m)) ≤ S * (NN * ε * W * ξ)) :
    (T' * H / K + 1) * (n * (Ce * (ρ * (1 + K * η / (H * ξ) + X * m)))) ≤
      6 * T' * Ce * (n * S * (NN * l * W * ξ)) := by
  have hκ0 : 0 ≤ κ := hρ.trans hρκ
  have hP0 : S * (NN * ε * W * ξ) ≤ S * (NN * l * W * ξ) := by gcongr
  have hsum := add_le_add (add_le_add (A1.trans hP0) (A2.trans hP0)) (A8.trans hP0)
  calc (T' * H / K + 1) * (n * (Ce * (ρ * (1 + K * η / (H * ξ) + X * m))))
        ≤ (2 * T' * (H / K)) * (n * (Ce * (ρ * (1 + K * η / (H * ξ) + X * m)))) :=
        mul_le_mul_of_nonneg_right (thirdAux_TT hT hK hKH) (by positivity)
    _ = 2 * T' * Ce * n * (H / K * (ρ * (1 + K * η / (H * ξ) + X * m))) := by ring
    _ = 2 * T' * Ce * n * (ρ * (H / K + η / ξ + H / K * (X * m))) := by
        rw [thirdAux_HDe hH hK hξ]
    _ ≤ 2 * T' * Ce * n * (κ * (H / K + η / ξ + H / K * (X * m))) := by gcongr
    _ = 2 * T' * Ce * n * (κ * (H / K) + κ * (η / ξ) + κ * (H / K * (X * m))) := by ring
    _ ≤ 2 * T' * Ce * n * (S * (NN * l * W * ξ) + S * (NN * l * W * ξ) +
          S * (NN * l * W * ξ)) := mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = 6 * T' * Ce * (n * S * (NN * l * W * ξ)) := by ring

/-- The pairs with `k ∉ I`, second part (extended level): `(T' H/K̄ + 1) C₂ 𝒫 C_l
L^{0.005}(F̄ + X min(1,U/W̄)) ≤ 12 T' C₂ C_l n S N l W ξ`. -/
theorem thirdAux_B2_ext {T' H K K' C₂ Cl P n μ ρ κ S η ξ ε NN W W' l X m : ℝ} (hT : 1 ≤ T')
    (hH : 0 < H) (hK : 0 < K) (hK' : 0 < K') (hK'H : K' ≤ H) (hKK : K ≤ 3 * K') (hC₂ : 0 ≤ C₂)
    (hCl : 0 ≤ Cl) (hP0 : 0 ≤ P) (hP : P ≤ μ * n) (hn : 0 ≤ n) (hρ : 0 ≤ ρ)
    (hμρ : μ * ρ ≤ κ) (hκ : 0 ≤ κ) (hS : 0 ≤ S) (hη : 0 ≤ η) (hξ : 0 < ξ) (hNN : 0 ≤ NN)
    (hW : 0 ≤ W) (hW' : W' ≤ 2 * W) (hε0 : 0 ≤ ε) (hε : ε ≤ l) (hX : 0 ≤ X) (hm : 0 ≤ m)
    (A1 : κ * (H / K) ≤ S * (NN * ε * W * ξ)) (A2 : κ * (η / ξ) ≤ S * (NN * ε * W * ξ))
    (A8 : κ * (H / K' * (X * m)) ≤ S * (NN * ε * W' * ξ)) :
    (T' * H / K' + 1) * (C₂ * (P * (Cl * (ρ * (1 + K' * η / (H * ξ) + X * m))))) ≤
      12 * T' * C₂ * Cl * (n * S * (NN * l * W * ξ)) := by
  have hP0' : S * (NN * ε * W * ξ) ≤ S * (NN * l * W * ξ) := by gcongr
  have hHK : κ * (H / K') ≤ 3 * (S * (NN * l * W * ξ)) := by
    calc κ * (H / K') ≤ κ * (3 * (H / K)) :=
          mul_le_mul_of_nonneg_left (thirdAux_HK3 hH.le hK hK' hKK) hκ
      _ = 3 * (κ * (H / K)) := by ring
      _ ≤ 3 * (S * (NN * l * W * ξ)) := by linarith
  have hA8 : κ * (H / K' * (X * m)) ≤ 2 * (S * (NN * l * W * ξ)) := by
    calc κ * (H / K' * (X * m)) ≤ S * (NN * ε * W' * ξ) := A8
      _ ≤ S * (NN * ε * (2 * W) * ξ) := by gcongr
      _ = 2 * (S * (NN * ε * W * ξ)) := by ring
      _ ≤ 2 * (S * (NN * l * W * ξ)) := by linarith
  have hsum := add_le_add (add_le_add hHK (A2.trans hP0')) hA8
  calc (T' * H / K' + 1) * (C₂ * (P * (Cl * (ρ * (1 + K' * η / (H * ξ) + X * m)))))
        ≤ (2 * T' * (H / K')) * (C₂ * (P * (Cl * (ρ * (1 + K' * η / (H * ξ) + X * m))))) :=
        mul_le_mul_of_nonneg_right (thirdAux_TT hT hK' hK'H) (by positivity)
    _ = 2 * T' * C₂ * Cl * P * (H / K' * (ρ * (1 + K' * η / (H * ξ) + X * m))) := by ring
    _ = 2 * T' * C₂ * Cl * P * (ρ * (H / K' + η / ξ + H / K' * (X * m))) := by
        rw [thirdAux_HDe hH hK' hξ]
    _ ≤ 2 * T' * C₂ * Cl * (μ * n) * (ρ * (H / K' + η / ξ + H / K' * (X * m))) := by gcongr
    _ = 2 * T' * C₂ * Cl * n * ((μ * ρ) * (H / K' + η / ξ + H / K' * (X * m))) := by ring
    _ ≤ 2 * T' * C₂ * Cl * n * (κ * (H / K' + η / ξ + H / K' * (X * m))) := by gcongr
    _ = 2 * T' * C₂ * Cl * n * (κ * (H / K') + κ * (η / ξ) + κ * (H / K' * (X * m))) := by ring
    _ ≤ 2 * T' * C₂ * Cl * n * (3 * (S * (NN * l * W * ξ)) + S * (NN * l * W * ξ) +
          2 * (S * (NN * l * W * ξ))) := mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = 12 * T' * C₂ * Cl * (n * S * (NN * l * W * ξ)) := by ring


/-- rev3 L1888-1908, L1964-1974 (B.5.10).  Proof: with `S = L^{-0.015}`, `κ = L^{0.01+z_*}`,
`R = N l W ξ`, the atomic bounds `thirdAux_atoms` (`κH/K ≤ S Nε W ξ`, `κη/ξ ≤ S NεWξ`,
`κHb ≤ Sξ`, `H min(W̄³,1) K̄² η² ≤ S εξ`, `𝒫 ≤ L^{0.005+z_*} n`, and `κH³ min(U³,1) ξ ≤ Sε`
when `l < Hξ`, which the hypothesis excludes in the extended range with `h < 3`) give
`T_A ≤ 40T' n S R` (`thirdAux_A_std`), `T_{B1} ≤ 40T'C₂ n S R` (`thirdAux_B1`),
`T_{B2} ≤ 44T'C₂C_l n S R` (`thirdAux_B2_std`); `S = L^{-0.01} L^{-0.005}` and
`M L^{-0.01} < 1` for `N ≥ N₀` (`thirdAux_eventually_small`). -/
theorem third_cost_std : ThirdCostStdStatement := by
  intro β T hβ hT C₂ Cl hC₂ hCl
  obtain ⟨N₁, hN₁⟩ := thirdAux_eventually_small
    (40 * max T 1 + 40 * max T 1 * C₂ + 44 * max T 1 * C₂ * Cl)
  refine ⟨max N₁ 2, fun N hN Δ U H a LJ hsc w l w' l' hVw hεl hlb hWW hW2 hKK hKK3 hll hl2
    hns => ?_⟩
  have hN2 : 2 ≤ N := le_trans (le_max_right _ _) hN
  have hsmall := hN₁ N (le_trans (le_max_left _ _) hN)
  have hL : 1 < lScale N := one_lt_lScale hN2
  have hL0 : 0 < lScale N := by linarith
  have hN1 : 1 ≤ N := by omega
  have hrr : rangeOf β = stdRange ∨ rangeOf β = extRange := by
    unfold rangeOf; split_ifs <;> simp
  obtain ⟨hH0, hU0, -, -, z0, -, -, -⟩ := scale_exponents hrr hN2 hsc
  obtain ⟨hA0, hA3, hA5, hA6, hA4, -⟩ := thirdAux_atoms hβ hN2 hsc
  have hVw' : (rangeOf β).Vcut N H U ≤ lScale N ^ (-w') := hVw.trans hWW
  obtain ⟨hKH, hA1, hA2⟩ := hA0 w hVw
  obtain ⟨hK'H, -, -⟩ := hA0 w' hVw'
  have hT1 : 1 ≤ max T 1 := le_max_right _ _
  have hK0 : 0 < (rangeOf β).Ksc N H U w := thirdAux_lpow_pos hN1 _
  have hK'0 : 0 < (rangeOf β).Ksc N H U w' := thirdAux_lpow_pos hN1 _
  have hη0 : 0 ≤ etaScale β N := thirdAux_eta_nonneg β N
  have hξ0 : 0 < (rangeOf β).xi β N H U := by
    unfold PathRange.xi
    rw [etaScale_eq β (by omega)]
    exact mul_pos (thirdAux_lpow_pos hN1 _) (thirdAux_lpow_pos hN1 _)
  have hε0 : 0 < cutoffScale β N := by unfold cutoffScale; positivity
  have hl0 : 0 < l := hε0.trans_le hεl
  have hNN : (0 : ℝ) < N := Nat.cast_pos.2 (by omega)
  have hW0 : 0 < lScale N ^ (-w) := thirdAux_lpow_pos hN1 _
  have hW'0 : 0 ≤ lScale N ^ (-w') := thirdAux_lpow_nonneg N _
  have hmU0 : 0 ≤ min (U ^ 3) 1 := le_min (pow_nonneg hU0.le 3) zero_le_one
  have hmU1 : min (U ^ 3) 1 ≤ 1 := min_le_right _ _
  have hm'0 : 0 ≤ min ((lScale N ^ (-w')) ^ 3) 1 := le_min (pow_nonneg hW'0 3) zero_le_one
  have hm'1 : min ((lScale N ^ (-w')) ^ 3) 1 ≤ 1 := min_le_right _ _
  have hn0 : (0 : ℝ) < (rangeOf β).nSet N H U := by
    unfold PathRange.nSet
    exact_mod_cast Nat.ceil_pos.2 (thirdAux_lpow_pos hN1 _)
  have hP0 : 0 ≤ (rangeOf β).Pcal N := thirdAux_lpow_nonneg N _
  have hρ0 : 0 ≤ lScale N ^ (0.005 : ℝ) := thirdAux_lpow_nonneg N _
  have hS0 : 0 ≤ lScale N ^ (-(0.015 : ℝ)) := thirdAux_lpow_nonneg N _
  have hκ1 : 1 ≤ lScale N ^ (0.01 + (rangeOf β).zStar N H U) :=
    Real.one_le_rpow hL.le (by linarith)
  have hρκ : lScale N ^ (0.005 : ℝ) ≤ lScale N ^ (0.01 + (rangeOf β).zStar N H U) :=
    Real.rpow_le_rpow_of_exponent_le hL.le (by linarith)
  have hμρ : lScale N ^ (0.005 + (rangeOf β).zStar N H U) * lScale N ^ (0.005 : ℝ) ≤
      lScale N ^ (0.01 + (rangeOf β).zStar N H U) := by
    rw [← Real.rpow_add hL0]
    exact le_of_eq (by congr 1; ring)
  have hA4' : l < H * (rangeOf β).xi β N H U →
      lScale N ^ (0.01 + (rangeOf β).zStar N H U) *
          (H ^ 3 * min (U ^ 3) 1 * (rangeOf β).xi β N H U) ≤
        lScale N ^ (-(0.015 : ℝ)) * cutoffScale β N := by
    intro hc
    refine hA4 ?_
    rcases le_or_gt β (67 / 120) with hb | hb
    · exact Or.inl hb
    rcases le_or_gt 3 (hExpo N H) with h3 | h3
    · exact Or.inr h3
    exact absurd ⟨hb, h3, hc⟩ hns
  have hA := thirdAux_A_std hT1 hH0 hK0 hKH hη0 hξ0 hNN.le hW0.le hεl hlb hl0.le hmU0 hmU1
    hn0.le hρ0 hρκ hS0 hA1 hA2 hA3 hA4'
  have hB1 := thirdAux_B1 hT1 hH0 hK'0 hK'H hC₂ hn0.le hNN.le hW0.le hW'0 hW2 hm'0 hm'1 hεl hlb
    hl0.le hll hl2 hξ0.le hS0 hκ1 hA3 (hA5 w')
  have hB2 := thirdAux_B2_std hT1 hH0 hK0 hK'0 hK'H hKK3 hC₂ hCl hP0 hA6 hn0.le hρ0 hμρ
    (by linarith) hS0 hη0 hξ0 hNN.le hW0.le hW'0 hW2 hεl hlb hl0.le hll hl2 hmU0 hmU1 hA1 hA2 hA3
    hA4'
  have hS : lScale N ^ (-(0.015 : ℝ)) = lScale N ^ (-(0.01 : ℝ)) * lScale N ^ (-(0.005 : ℝ)) := by
    rw [← Real.rpow_add hL0]; norm_num
  have hpos : 0 < ((rangeOf β).nSet N H U : ℝ) * (lScale N ^ (-(0.005 : ℝ)) * N * l *
      lScale N ^ (-w) * (rangeOf β).xi β N H U) := by
    have := thirdAux_lpow_pos hN1 (-(0.005 : ℝ))
    positivity
  unfold PathRange.Dstar PathRange.Fnet
  rw [mul_add C₂, mul_add (max T 1 * H / (rangeOf β).Ksc N H U w' + 1)]
  calc _ ≤ _ := add_le_add hA (add_le_add hB1 hB2)
    _ = ((40 * max T 1 + 40 * max T 1 * C₂ + 44 * max T 1 * C₂ * Cl) *
          lScale N ^ (-(0.01 : ℝ))) * (((rangeOf β).nSet N H U : ℝ) *
          (lScale N ^ (-(0.005 : ℝ)) * N * l * lScale N ^ (-w) * (rangeOf β).xi β N H U)) := by
        rw [hS]; ring
    _ < 1 * (((rangeOf β).nSet N H U : ℝ) *
          (lScale N ^ (-(0.005 : ℝ)) * N * l * lScale N ^ (-w) * (rangeOf β).xi β N H U)) :=
        mul_lt_mul_of_pos_right hsmall hpos
    _ = _ := one_mul _

/-- rev3 L2006-2015 (B.5.10).  Proof: as `third_cost_std`, with the level term
`κ (H/K(v)) L^{2.29-z_*} min(1, U/L^{-v}) ≤ S N ε L^{-v} ξ` (`thirdAux_atoms`, last item: `U < 1`
since `h < 3`, `min(1, U L^v) ≤ (U L^v)^{1/2}`, exponent `≤ -0.085 - h/4 - 2.75 z_*`,
`thirdAux_expo8`) in place of the multiplicity term: `T_A ≤ 6T'C_e n S R` (`thirdAux_A_ext`),
`T_{B1} ≤ 40T'C₂ n S R`, `T_{B2} ≤ 12T'C₂C_l n S R` (`thirdAux_B2_ext`). -/
theorem third_cost_ext : ThirdCostExtStatement := by
  intro β T hβ hT C₂ Cl Ce hC₂ hCl hCe
  obtain ⟨N₁, hN₁⟩ := thirdAux_eventually_small
    (6 * max T 1 * Ce + 40 * max T 1 * C₂ + 12 * max T 1 * C₂ * Cl)
  refine ⟨max N₁ 2, fun N hN Δ U H a LJ hsc w l w' l' hVw hεl hlb hWW hW2 hKK hKK3 hll hl2
    hb h3 _ => ?_⟩
  have hN2 : 2 ≤ N := le_trans (le_max_right _ _) hN
  have hsmall := hN₁ N (le_trans (le_max_left _ _) hN)
  have hL : 1 < lScale N := one_lt_lScale hN2
  have hL0 : 0 < lScale N := by linarith
  have hN1 : 1 ≤ N := by omega
  have hrr : rangeOf β = stdRange ∨ rangeOf β = extRange := by
    unfold rangeOf; split_ifs <;> simp
  obtain ⟨hH0, hU0, -, -, z0, -, -, -⟩ := scale_exponents hrr hN2 hsc
  obtain ⟨hA0, hA3, hA5, hA6, -, hA8⟩ := thirdAux_atoms hβ hN2 hsc
  have hVw' : (rangeOf β).Vcut N H U ≤ lScale N ^ (-w') := hVw.trans hWW
  obtain ⟨hKH, hA1, hA2⟩ := hA0 w hVw
  obtain ⟨hK'H, -, -⟩ := hA0 w' hVw'
  have hT1 : 1 ≤ max T 1 := le_max_right _ _
  have hK0 : 0 < (rangeOf β).Ksc N H U w := thirdAux_lpow_pos hN1 _
  have hK'0 : 0 < (rangeOf β).Ksc N H U w' := thirdAux_lpow_pos hN1 _
  have hη0 : 0 ≤ etaScale β N := thirdAux_eta_nonneg β N
  have hξ0 : 0 < (rangeOf β).xi β N H U := by
    unfold PathRange.xi
    rw [etaScale_eq β (by omega)]
    exact mul_pos (thirdAux_lpow_pos hN1 _) (thirdAux_lpow_pos hN1 _)
  have hε0 : 0 < cutoffScale β N := by unfold cutoffScale; positivity
  have hl0 : 0 < l := hε0.trans_le hεl
  have hNN : (0 : ℝ) < N := Nat.cast_pos.2 (by omega)
  have hW0 : 0 < lScale N ^ (-w) := thirdAux_lpow_pos hN1 _
  have hW'0 : 0 < lScale N ^ (-w') := thirdAux_lpow_pos hN1 _
  have hm'0 : 0 ≤ min ((lScale N ^ (-w')) ^ 3) 1 := le_min (pow_nonneg hW'0.le 3) zero_le_one
  have hm'1 : min ((lScale N ^ (-w')) ^ 3) 1 ≤ 1 := min_le_right _ _
  have hX0 : 0 ≤ lScale N ^ (2.29 - (rangeOf β).zStar N H U) := thirdAux_lpow_nonneg N _
  have hmw : 0 ≤ min 1 (U / lScale N ^ (-w)) := le_min zero_le_one (div_nonneg hU0.le hW0.le)
  have hmw' : 0 ≤ min 1 (U / lScale N ^ (-w')) :=
    le_min zero_le_one (div_nonneg hU0.le hW'0.le)
  have hn0 : (0 : ℝ) < (rangeOf β).nSet N H U := by
    unfold PathRange.nSet
    exact_mod_cast Nat.ceil_pos.2 (thirdAux_lpow_pos hN1 _)
  have hP0 : 0 ≤ (rangeOf β).Pcal N := thirdAux_lpow_nonneg N _
  have hρ0 : 0 ≤ lScale N ^ (0.005 : ℝ) := thirdAux_lpow_nonneg N _
  have hS0 : 0 ≤ lScale N ^ (-(0.015 : ℝ)) := thirdAux_lpow_nonneg N _
  have hκ1 : 1 ≤ lScale N ^ (0.01 + (rangeOf β).zStar N H U) :=
    Real.one_le_rpow hL.le (by linarith)
  have hρκ : lScale N ^ (0.005 : ℝ) ≤ lScale N ^ (0.01 + (rangeOf β).zStar N H U) :=
    Real.rpow_le_rpow_of_exponent_le hL.le (by linarith)
  have hμρ : lScale N ^ (0.005 + (rangeOf β).zStar N H U) * lScale N ^ (0.005 : ℝ) ≤
      lScale N ^ (0.01 + (rangeOf β).zStar N H U) := by
    rw [← Real.rpow_add hL0]
    exact le_of_eq (by congr 1; ring)
  have hA := thirdAux_A_ext hT1 hH0 hK0 hKH hη0 hξ0 hNN.le hW0.le hεl hn0.le hρ0 hρκ hS0 hX0
    hmw hCe hA1 hA2 (hA8 hb h3 w hVw)
  have hB1 := thirdAux_B1 hT1 hH0 hK'0 hK'H hC₂ hn0.le hNN.le hW0.le hW'0.le hW2 hm'0 hm'1 hεl
    hlb hl0.le hll hl2 hξ0.le hS0 hκ1 hA3 (hA5 w')
  have hB2 := thirdAux_B2_ext hT1 hH0 hK0 hK'0 hK'H hKK3 hC₂ hCl hP0 hA6 hn0.le hρ0 hμρ
    (by linarith) hS0 hη0 hξ0 hNN.le hW0.le hW2 hε0.le hεl hX0 hmw' hA1 hA2
    (hA8 hb h3 w' hVw')
  have hS : lScale N ^ (-(0.015 : ℝ)) = lScale N ^ (-(0.01 : ℝ)) * lScale N ^ (-(0.005 : ℝ)) := by
    rw [← Real.rpow_add hL0]; norm_num
  have hpos : 0 < ((rangeOf β).nSet N H U : ℝ) * (lScale N ^ (-(0.005 : ℝ)) * N * l *
      lScale N ^ (-w) * (rangeOf β).xi β N H U) := by
    have := thirdAux_lpow_pos hN1 (-(0.005 : ℝ))
    positivity
  unfold PathRange.Fnet
  rw [mul_add C₂, mul_add (max T 1 * H / (rangeOf β).Ksc N H U w' + 1)]
  calc _ ≤ _ := add_le_add hA (add_le_add hB1 hB2)
    _ = ((6 * max T 1 * Ce + 40 * max T 1 * C₂ + 12 * max T 1 * C₂ * Cl) *
          lScale N ^ (-(0.01 : ℝ))) * (((rangeOf β).nSet N H U : ℝ) *
          (lScale N ^ (-(0.005 : ℝ)) * N * l * lScale N ^ (-w) * (rangeOf β).xi β N H U)) := by
        rw [hS]; ring
    _ < 1 * (((rangeOf β).nSet N H U : ℝ) *
          (lScale N ^ (-(0.005 : ℝ)) * N * l * lScale N ^ (-w) * (rangeOf β).xi β N H U)) :=
        mul_lt_mul_of_pos_right hsmall hpos
    _ = _ := one_mul _

end CoulombCutoff
