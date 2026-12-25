module

public import ChaosF.Final.Proofs.TrjDefs
public import ChaosF.Final.Proofs.TrjLarge

/-! # Part F, `main_trajectories`: the encounter pairs (prefix `trt_`, file TrjTopA).

The pair counts over `[0,T]` are bounded by the sum over the inner steps (`trt_cover`, a covering of `[0,T]` by the
intervals `[startOf l j, endOf l T j]`), and the small, large and trivial ranges of `r` give the bound
`#C(r) ≤ K N² max(r, ε)²` of `TrajectoryGood`. -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory Set Classical Finset

/-- The intervals `[startOf l j, endOf l T j]`, `j < nSteps l T`, cover `[0,T]`. -/
theorem trt_cover_index (T l u : ℝ) (hT : 0 < T) (hl : 0 < l) (hu0 : 0 ≤ u) (huT : u ≤ T) :
    ∃ j, j < nSteps l T ∧ startOf l j ≤ u ∧ u ≤ endOf l T j := by
  set n : ℕ := ⌈T / l⌉₊ with hn
  have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.2 (Nat.pos_iff_ne_zero.1 (Nat.ceil_pos.2 (div_pos hT hl)))
  have hTn : T ≤ (n : ℝ) * l := by
    have h1 : T / l ≤ (n : ℝ) := Nat.le_ceil _
    have h2 := mul_le_mul_of_nonneg_right h1 hl.le
    rwa [div_mul_cancel₀ T hl.ne'] at h2
  set k : ℕ := ⌊u / l⌋₊ with hk
  have hk1 : (k : ℝ) * l ≤ u := by
    have h := Nat.floor_le (div_nonneg hu0 hl.le)
    rw [← hk] at h
    have h2 := mul_le_mul_of_nonneg_right h hl.le
    rwa [div_mul_cancel₀ u hl.ne'] at h2
  have hk2 : u < ((k : ℝ) + 1) * l := by
    have h := Nat.lt_floor_add_one (u / l)
    rw [← hk] at h
    rw [← div_lt_iff₀ hl]
    exact h
  have hkn : k ≤ n := by
    have h1 : (k : ℝ) ≤ (n : ℝ) := by
      have hk' : (k : ℝ) * l ≤ (n : ℝ) * l := le_trans (le_trans hk1 huT) hTn
      exact le_of_mul_le_mul_right hk' hl
    exact_mod_cast h1
  by_cases hlt : k < n
  · refine ⟨k, ?_, hk1, le_min hk2.le huT⟩
    unfold nSteps
    exact hlt
  · have hkeq : k = n := le_antisymm hkn (not_lt.1 hlt)
    have hc : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      rw [Nat.cast_sub hn1]
      norm_num
    refine ⟨n - 1, ?_, ?_, ?_⟩
    · unfold nSteps
      omega
    · have hnu : (n : ℝ) * l ≤ u := by
        have hkr : (k : ℝ) = (n : ℝ) := by exact_mod_cast hkeq
        rw [← hkr]
        exact hk1
      unfold startOf
      rw [hc]
      nlinarith
    · unfold endOf
      rw [hc]
      refine le_min ?_ huT
      rw [sub_add_cancel]
      exact huT.trans hTn

/-- Covering: the pairs which come within `r` on `[0,T]` are, up to multiplicity, pairs of an inner step. -/
theorem trt_cover {N : ℕ} (Z : ℝ → Config N) (T l r : ℝ) (hT : 0 < T) (hl : 0 < l) :
    (trjPairCount Z 0 T r : ℝ) ≤ ∑ j ∈ Finset.range (nSteps l T), (trjPairCount Z (startOf l j) (endOf l T j) r : ℝ) := by
  have hsub : (Finset.univ.filter fun p : Fin N × Fin N => p.1 < p.2 ∧ ∃ u ∈ Icc 0 T, ‖(Z u p.1).1 - (Z u p.2).1‖ ≤ r) ⊆
      (Finset.range (nSteps l T)).biUnion (fun j => Finset.univ.filter fun p : Fin N × Fin N =>
        p.1 < p.2 ∧ ∃ u ∈ Icc (startOf l j) (endOf l T j), ‖(Z u p.1).1 - (Z u p.2).1‖ ≤ r) := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    obtain ⟨h1, u, hu, hd⟩ := hp
    obtain ⟨j, hj, hs, he⟩ := trt_cover_index T l u hT hl hu.1 hu.2
    simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨j, hj, h1, u, ⟨hs, he⟩, hd⟩
  have h1 := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  unfold trjPairCount
  exact_mod_cast h1

/-- **Encounter bound (deterministic, from the four families).** For `r ≥ 0`, the pairs coming within `r` on `[0,T]`
are at most `K N² max(r, ε)²`, `ε = coreRadius β N`, `K = max Cs (max Cl 1)`, given the small-scale bound on the inner
steps (for `ε ≤ r ≤ 2N^{-1/2}`) and the large-scale bound (for `N^{-1/2} ≤ r ≤ 2`). -/
theorem trt_enc_det {N : ℕ} (hN : 1 ≤ N) (β : ℝ) (hβ : BetaRange β) (T l : ℝ) (hT : 0 < T) (hl : 0 < l)
    (Z : ℝ → Config N) (Cs Cl : ℝ)
    (hS : ∀ r : ℝ, coreRadius β N ≤ r → r ≤ 2 * (N : ℝ) ^ (-(1 / 2 : ℝ)) →
      ∑ j ∈ Finset.range (nSteps l T), (trjPairCount Z (startOf l j) (endOf l T j) r : ℝ) ≤ Cs * (N : ℝ) ^ 2 * r ^ 2)
    (hL : ∀ r : ℝ, (N : ℝ) ^ (-(1 / 2 : ℝ)) ≤ r → r ≤ 2 → (trjPairCount Z 0 T r : ℝ) ≤ Cl * (N : ℝ) ^ 2 * r ^ 2) :
    ∀ r : ℝ, 0 ≤ r → (trjPairCount Z 0 T r : ℝ) ≤
      max Cs (max Cl 1) * (N : ℝ) ^ 2 * (max r (coreRadius β N)) ^ 2 := by
  intro r hr
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hNpos : (0 : ℝ) < N := by linarith
  have hsqrt0 : (0 : ℝ) ≤ (N : ℝ) ^ (-(1 / 2 : ℝ)) := by positivity
  have hεle : coreRadius β N ≤ 2 * (N : ℝ) ^ (-(1 / 2 : ℝ)) := by
    have h1 : coreRadius β N ≤ (N : ℝ) ^ (-(1 / 2 : ℝ)) := by
      unfold coreRadius
      exact Real.rpow_le_rpow_of_exponent_le hNr (by linarith [hβ.1])
    linarith
  have hK1 : Cs ≤ max Cs (max Cl 1) := le_max_left _ _
  have hK2 : Cl ≤ max Cs (max Cl 1) := (le_max_left Cl 1).trans (le_max_right Cs _)
  have hK3 : (1 : ℝ) ≤ max Cs (max Cl 1) := (le_max_right Cl 1).trans (le_max_right Cs _)
  have hN2 : (0 : ℝ) ≤ (N : ℝ) ^ 2 := by positivity
  have hcard : (trjPairCount Z 0 T r : ℝ) ≤ (N : ℝ) ^ 2 := by
    have h : trjPairCount Z 0 T r ≤ N * N := by
      unfold trjPairCount
      exact (Finset.card_le_univ _).trans (by simp)
    have h' : (trjPairCount Z 0 T r : ℝ) ≤ (N : ℝ) * N := by exact_mod_cast h
    nlinarith
  by_cases h1 : r < coreRadius β N
  · -- small radii: monotone up to `ε`, then the small-scale bound at `ε`
    have hmono : (trjPairCount Z 0 T r : ℝ) ≤ trjPairCount Z 0 T (coreRadius β N) := by
      exact_mod_cast trjPairCount_mono Z 0 T h1.le
    have hcov := trt_cover Z T l (coreRadius β N) hT hl
    have hS' := hS (coreRadius β N) le_rfl hεle
    rw [max_eq_right h1.le]
    have hsq := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hK1 hN2) (sq_nonneg (coreRadius β N))
    linarith
  by_cases h2 : r ≤ 2 * (N : ℝ) ^ (-(1 / 2 : ℝ))
  · -- the small-scale range `ε ≤ r ≤ 2 N^{-1/2}`
    rw [max_eq_left (not_lt.1 h1)]
    have hcov := trt_cover Z T l r hT hl
    have hS' := hS r (not_lt.1 h1) h2
    have hsq := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hK1 hN2) (sq_nonneg r)
    linarith
  by_cases h3 : r ≤ 2
  · -- the large-scale range `N^{-1/2} ≤ r ≤ 2`
    rw [max_eq_left (not_lt.1 h1)]
    have hLr := hL r (by linarith [not_le.1 h2]) h3
    have hsq := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hK2 hN2) (sq_nonneg r)
    linarith
  · -- `r > 2`: all pairs, at most `N²`
    have hM1 : (1 : ℝ) ≤ max r (coreRadius β N) := by
      have := le_max_left r (coreRadius β N)
      linarith [not_le.1 h3]
    have hM2 : (1 : ℝ) ≤ (max r (coreRadius β N)) ^ 2 := one_le_pow₀ hM1
    have e1 : (N : ℝ) ^ 2 * 1 ≤ (N : ℝ) ^ 2 * (max r (coreRadius β N)) ^ 2 := mul_le_mul_of_nonneg_left hM2 hN2
    have e2 : (N : ℝ) ^ 2 * (max r (coreRadius β N)) ^ 2 ≤
        max Cs (max Cl 1) * ((N : ℝ) ^ 2 * (max r (coreRadius β N)) ^ 2) :=
      le_mul_of_one_le_left (mul_nonneg hN2 (sq_nonneg _)) hK3
    have e3 : max Cs (max Cl 1) * (N : ℝ) ^ 2 * (max r (coreRadius β N)) ^ 2 =
        max Cs (max Cl 1) * ((N : ℝ) ^ 2 * (max r (coreRadius β N)) ^ 2) := by ring
    linarith

end ChaosF.Proofs
