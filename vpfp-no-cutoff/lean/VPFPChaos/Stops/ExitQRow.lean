module

public import VPFPChaos.Stops.StarIntegral
public import VPFPChaos.Stops.Mesh
public import VPFPChaos.Stops.Potential

/-! # Row, exclusion and tuple estimates for `exit_Q`

This file contains the deterministic part of the estimate `exit_Q` (blueprint `Stops.lean`, the
statement of `exit_Q`; the proof idea is `STOPS.md` section X2):

* scale facts for `Q_r = (r ∨ D_N)^{-2}` with `D_N = N^{-3/8}`;
* the row split of `Q_i` on a matched configuration (`exitQ_row_lower`);
* the excluded mass of a list of earlier choices (`exitQ_exclusion`) and the greedy count
  (`exitQ_greedy`, from `ordered_sum_lower`);
* the pointwise Markov bound `exitQ_pointwise` by the star function `starH`;
* the integral of `starH^{256/255}` against `freeW` (`starH_integral`, from `freeW_star_integral`).

The probabilistic part (`E`, the dual bound and the mesh) is in `Stops/ExitQ.lean`.
-/

@[expose] public section

open VPFPChaos VPFPChaos.Hierarchy VPFPChaos.Dynkin CoulombCutoff MeasureTheory Set Filter Topology
open scoped NNReal ENNReal
open Classical

namespace VPFPChaos.Stops

variable {I : Interaction}

/-- `l = ⌈L⌉`, the number of ordered neighbours. -/
noncomputable def lCeil (N : ℕ) : ℕ := ⌈Lg N⌉₊

/-- `φ_Q r = 1_{r ≤ 1} r^{-512/255}` (`512/255 = 2 p'`). -/
noncomputable def phiQ (r : ℝ) : ℝ≥0∞ := if r ≤ 1 then ENNReal.ofReal (r ^ (-(512 / 255 : ℝ))) else 0

/-- The kept row weight `qrow i j = N⁻¹ Qf(r_ij) 1_{R < r_ij ≤ 1}`. It vanishes for `j = i` and for
the partner of `i`, since those have `r ≤ R`. -/
noncomputable def qrow (G : Geometry) (N : ℕ) (z : Config N) (i j : Fin N) : ℝ :=
  if Rr N < rd G (z i).1 (z j).1 ∧ rd G (z i).1 (z j).1 ≤ 1 then
    (N : ℝ)⁻¹ * Qf N (rd G (z i).1 (z j).1) else 0

/-- The exclusion list `E(pre)`: the labels within `R` of an earlier choice. -/
noncomputable def nearSet (G : Geometry) (N : ℕ) (z : Config N) (pre : List (Fin N)) : Finset (Fin N) :=
  Finset.univ.filter fun j => ∃ a ∈ pre, rd G (z a).1 (z j).1 ≤ Rr N

/-- Matching: no label has two distinct other neighbours within `R` (the fourth clause of `Good`). -/
def Matched (G : Geometry) (N : ℕ) (z : Config N) : Prop :=
  ∀ i j j', j ≠ i → j' ≠ i → j ≠ j' → ¬ (rd G (z i).1 (z j).1 ≤ Rr N ∧ rd G (z i).1 (z j').1 ≤ Rr N)

/-- `R`-separated configurations of `k` points. -/
def sepSet (G : Geometry) (N k : ℕ) : Set (Fin k → Phase) :=
  {w | ∀ a b, a ≠ b → Rr N < rd G (w a).1 (w b).1}

/-- The star function: `i` is the origin `w 0`, the neighbours are `w 1, …, w l`. -/
noncomputable def starH (G : Geometry) (N l : ℕ) : (Fin (l + 1) → Phase) → ℝ≥0∞ :=
  (sepSet G N (l + 1)).indicator fun w =>
    ∏ s : Fin l, (if rd G (w 0).1 (w s.succ).1 ≤ 1 then
      ENNReal.ofReal (Qf N (rd G (w 0).1 (w s.succ).1)) else 0)

/-! ## 1. Scale facts -/

/-- `D_N^{-2} = N^{3/4}`. -/
theorem Dd_rpow_neg_two (N : ℕ) [NeZero N] : Dd N ^ (-(2 : ℝ)) = (N : ℝ) ^ (3 / 4 : ℝ) := by
  unfold Dd
  rw [← Real.rpow_mul (Nat.cast_nonneg N)]
  norm_num

/-- `N⁻¹ · N^{3/4} = N^{-1/4}`. -/
theorem inv_mul_rpow_three_quarter (N : ℕ) [NeZero N] :
    (N : ℝ)⁻¹ * (N : ℝ) ^ (3 / 4 : ℝ) = (N : ℝ) ^ (-(1 / 4 : ℝ)) := by
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  rw [← Real.rpow_neg_one, ← Real.rpow_add hN]
  norm_num

/-- `N⁻¹ Qf(r) ≤ N^{-1/4}`, since `Qf(r) ≤ D_N^{-2} = N^{3/4}`. -/
theorem exitQ_Qf_div_le (N : ℕ) [NeZero N] (r : ℝ) :
    (N : ℝ)⁻¹ * Qf N r ≤ (N : ℝ) ^ (-(1 / 4 : ℝ)) := by
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have hD : 0 < Dd N := Dd_pos N
  have hQ : Qf N r ≤ Dd N ^ (-(2 : ℝ)) := by
    unfold Qf
    exact Real.rpow_le_rpow_of_nonpos hD (le_max_right _ _) (by norm_num)
  calc (N : ℝ)⁻¹ * Qf N r ≤ (N : ℝ)⁻¹ * Dd N ^ (-(2 : ℝ)) :=
        mul_le_mul_of_nonneg_left hQ (inv_nonneg.2 hN.le)
    _ = (N : ℝ) ^ (-(1 / 4 : ℝ)) := by rw [Dd_rpow_neg_two N, inv_mul_rpow_three_quarter N]

/-- `Qf(r) ≤ r^{-2}` for `r > 0`. -/
theorem exitQ_Qf_le_rpow (N : ℕ) [NeZero N] {r : ℝ} (hr : 0 < r) : Qf N r ≤ r ^ (-(2 : ℝ)) := by
  unfold Qf
  exact Real.rpow_le_rpow_of_nonpos hr (le_max_left _ _) (by norm_num)

/-- `Qf(r) ≤ 1` for `r > 1`. -/
theorem exitQ_Qf_le_one (N : ℕ) [NeZero N] {r : ℝ} (hr : 1 < r) : Qf N r ≤ 1 :=
  (exitQ_Qf_le_rpow N (by linarith)).trans (Real.rpow_le_one_of_one_le_of_nonpos hr.le (by norm_num))

/-- Thresholds in `N`: `2 N^{-1/4} ≤ 1` and `2 l N^{-1/4} ≤ 1` for `l = ⌈L⌉`. -/
theorem exitQ_small_N : ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N → 2 ≤ N ∧ 2 * (N : ℝ) ^ (-(1 / 4 : ℝ)) ≤ 1 ∧
    2 * (lCeil N : ℝ) * (N : ℝ) ^ (-(1 / 4 : ℝ)) ≤ 1 := by
  refine ⟨18 ^ 8, fun N hN => ?_⟩
  have hN2 : 2 ≤ N := by
    have : 2 ≤ 18 ^ 8 := by norm_num
    omega
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  set s : ℝ := (N : ℝ) ^ (1 / 8 : ℝ) with hs
  have hs18 : (18 : ℝ) ≤ s := by
    have h1 : ((18 : ℕ) : ℝ) ^ 8 ≤ (N : ℝ) := by exact_mod_cast hN
    have h2 := Real.rpow_le_rpow (by positivity) h1 (by norm_num : (0 : ℝ) ≤ 1 / 8)
    have h3 : (((18 : ℕ) : ℝ) ^ 8) ^ (1 / 8 : ℝ) = 18 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      norm_num
    rw [h3] at h2
    exact h2
  have hs1 : 1 ≤ s := by linarith
  have hpow : (N : ℝ) ^ (-(1 / 4 : ℝ)) = (s ^ 2)⁻¹ := by
    rw [hs, ← Real.rpow_natCast, ← Real.rpow_mul hN0.le, ← Real.rpow_neg hN0.le]
    norm_num
  have hL : Lg N ≤ 8 * s := by
    have := Real.log_le_rpow_div hN0.le (by norm_num : (0 : ℝ) < 1 / 8)
    rw [← hs] at this
    unfold Lg
    linarith
  have hl : (lCeil N : ℝ) ≤ 8 * s + 1 := by
    have := Nat.ceil_lt_add_one (show 0 ≤ Lg N from Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega)))
    unfold lCeil
    linarith
  have hsinv : s⁻¹ ≤ 18⁻¹ := inv_anti₀ (by norm_num) hs18
  have hsq : s ^ 2 = s * s := by ring
  have hsqpos : 0 < s ^ 2 := by positivity
  refine ⟨hN2, ?_, ?_⟩
  · rw [hpow]
    have : (s ^ 2)⁻¹ ≤ s⁻¹ := by
      rw [hsq, mul_inv]
      have h0 : 0 < s⁻¹ := by positivity
      have h1 : s⁻¹ * s⁻¹ ≤ s⁻¹ * 1 := mul_le_mul_of_nonneg_left (hsinv.trans (by norm_num)) h0.le
      linarith
    have h18 : s⁻¹ ≤ 1 / 18 := by linarith [hsinv]
    nlinarith
  · rw [hpow]
    have hb : 2 * (lCeil N : ℝ) * (s ^ 2)⁻¹ ≤ 2 * (8 * s + 1) * (s ^ 2)⁻¹ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hl (by norm_num)) (inv_nonneg.2 hsqpos.le)
    have hc : 2 * (8 * s + 1) * (s ^ 2)⁻¹ ≤ 1 := by
      have hinv : (s ^ 2)⁻¹ = s⁻¹ * s⁻¹ := by rw [hsq, mul_inv]
      rw [hinv]
      have hs0 : 0 < s⁻¹ := by positivity
      have hss : s * s⁻¹ = 1 := mul_inv_cancel₀ (by linarith)
      have h18 : s⁻¹ ≤ 1 / 18 := by linarith [hsinv]
      nlinarith
    linarith

/-- `L ≤ ⌈L⌉ < L + 1`. -/
theorem lCeil_bounds (N : ℕ) (hN : 2 ≤ N) : Lg N ≤ (lCeil N : ℝ) ∧ (lCeil N : ℝ) < Lg N + 1 := by
  have hL0 : 0 ≤ Lg N := Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega))
  exact ⟨Nat.le_ceil _, Nat.ceil_lt_add_one hL0⟩

/-! ## 2. One configuration -/

/-- Under matching each ball `{j | r_aj ≤ R}` has at most two elements (`a` and its partner). -/
theorem exitQ_near_card (G : Geometry) (N : ℕ) (z : Config N) (hm : Matched G N z) (a : Fin N) :
    (Finset.univ.filter fun j => rd G (z a).1 (z j).1 ≤ Rr N).card ≤ 2 := by
  set S := Finset.univ.filter fun j => rd G (z a).1 (z j).1 ≤ Rr N with hS
  have haS : a ∈ S := by
    rw [hS, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [rd_self]
    unfold Rr
    exact Real.rpow_nonneg (Nat.cast_nonneg N) _
  have h1 : (S.erase a).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro j hj j' hj'
    have hja : j ≠ a := Finset.ne_of_mem_erase hj
    have hj'a : j' ≠ a := Finset.ne_of_mem_erase hj'
    have hjS : j ∈ S := Finset.mem_of_mem_erase hj
    have hj'S : j' ∈ S := Finset.mem_of_mem_erase hj'
    by_contra hne
    rw [hS, Finset.mem_filter] at hjS hj'S
    exact hm a j j' hja hj'a hne ⟨hjS.2, hj'S.2⟩
  have := Finset.card_erase_add_one haS
  omega

theorem qrow_nonneg (G : Geometry) (N : ℕ) (z : Config N) (i j : Fin N) : 0 ≤ qrow G N z i j := by
  unfold qrow
  split_ifs
  · exact mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) (Hierarchy.Qf_nonneg N _)
  · exact le_rfl

theorem qrow_le (G : Geometry) (N : ℕ) [NeZero N] (z : Config N) (i j : Fin N) :
    qrow G N z i j ≤ (N : ℝ) ^ (-(1 / 4 : ℝ)) := by
  unfold qrow
  split_ifs
  · exact exitQ_Qf_div_le N _
  · exact Real.rpow_nonneg (Nat.cast_nonneg N) _

/-- **Row lower bound.** Under matching, `Q_i ≤ 1 + 2N^{-1/4} + ∑_j qrow i j`. -/
theorem exitQ_row_lower (G : Geometry) (N : ℕ) [NeZero N] (z : Config N) (hm : Matched G N z) (i : Fin N) :
    Qi G N z i ≤ 1 + 2 * (N : ℝ) ^ (-(1 / 4 : ℝ)) + ∑ j, qrow G N z i j := by
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have hc1 : (0 : ℝ) ≤ (N : ℝ) ^ (-(1 / 4 : ℝ)) := Real.rpow_nonneg (Nat.cast_nonneg N) _
  have hpt : ∀ j : Fin N, (N : ℝ)⁻¹ * Qf N (rd G (z i).1 (z j).1) ≤
      qrow G N z i j + (if rd G (z i).1 (z j).1 ≤ Rr N then (N : ℝ) ^ (-(1 / 4 : ℝ)) else 0) +
        (if 1 < rd G (z i).1 (z j).1 then (N : ℝ)⁻¹ else 0) := by
    intro j
    have hq0 := qrow_nonneg G N z i j
    unfold qrow
    rcases le_or_gt (rd G (z i).1 (z j).1) (Rr N) with h1 | h1
    · rw [if_neg (fun h => not_lt.2 h1 h.1)]
      rw [if_pos h1]
      have := exitQ_Qf_div_le N (rd G (z i).1 (z j).1)
      have hinv0 : 0 ≤ (N : ℝ)⁻¹ := inv_nonneg.2 hN.le
      split_ifs <;> linarith
    · by_cases h2 : rd G (z i).1 (z j).1 ≤ 1
      · rw [if_pos ⟨h1, h2⟩, if_neg (not_le.2 h1)]
        split_ifs <;> linarith
      · have h1' : 1 < rd G (z i).1 (z j).1 := not_le.1 h2
        rw [if_neg (fun h => h2 h.2), if_neg (not_le.2 h1), if_pos h1']
        have := exitQ_Qf_le_one N (r := rd G (z i).1 (z j).1) h1'
        have hinv : (N : ℝ)⁻¹ * Qf N (rd G (z i).1 (z j).1) ≤ (N : ℝ)⁻¹ * 1 :=
          mul_le_mul_of_nonneg_left this (inv_nonneg.2 hN.le)
        linarith
  have hs1 : ∑ j : Fin N, (if rd G (z i).1 (z j).1 ≤ Rr N then (N : ℝ) ^ (-(1 / 4 : ℝ)) else 0) ≤
      2 * (N : ℝ) ^ (-(1 / 4 : ℝ)) := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hcard : ((Finset.univ.filter fun j : Fin N => rd G (z i).1 (z j).1 ≤ Rr N).card : ℝ) ≤ 2 := by
      exact_mod_cast exitQ_near_card G N z hm i
    nlinarith
  have hs2 : ∑ j : Fin N, (if 1 < rd G (z i).1 (z j).1 then (N : ℝ)⁻¹ else 0) ≤ 1 := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hcard : ((Finset.univ.filter fun j : Fin N => 1 < rd G (z i).1 (z j).1).card : ℝ) ≤ N := by
      exact_mod_cast (Finset.card_filter_le _ _).trans (by simp)
    have hNinv : (N : ℝ) * (N : ℝ)⁻¹ = 1 := mul_inv_cancel₀ hN.ne'
    nlinarith [inv_nonneg.2 hN.le]
  unfold Qi
  rw [Finset.mul_sum]
  calc ∑ j, (N : ℝ)⁻¹ * Qf N (rd G (z i).1 (z j).1)
      ≤ ∑ j, (qrow G N z i j + (if rd G (z i).1 (z j).1 ≤ Rr N then (N : ℝ) ^ (-(1 / 4 : ℝ)) else 0) +
        (if 1 < rd G (z i).1 (z j).1 then (N : ℝ)⁻¹ else 0)) := Finset.sum_le_sum fun j _ => hpt j
    _ = ∑ j, qrow G N z i j + ∑ j : Fin N, (if rd G (z i).1 (z j).1 ≤ Rr N then (N : ℝ) ^ (-(1 / 4 : ℝ)) else 0) +
        ∑ j : Fin N, (if 1 < rd G (z i).1 (z j).1 then (N : ℝ)⁻¹ else 0) := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    _ ≤ 1 + 2 * (N : ℝ) ^ (-(1 / 4 : ℝ)) + ∑ j, qrow G N z i j := by linarith

/-- **Excluded mass.** `∑_{j ∈ nearSet pre} qrow i j ≤ 2 |pre| N^{-1/4}`. -/
theorem exitQ_exclusion (G : Geometry) (N : ℕ) [NeZero N] (z : Config N) (hm : Matched G N z) (i : Fin N)
    (pre : List (Fin N)) :
    ∑ j ∈ nearSet G N z pre, qrow G N z i j ≤ 2 * (pre.length : ℝ) * (N : ℝ) ^ (-(1 / 4 : ℝ)) := by
  set B : Finset (Fin N) := pre.toFinset.biUnion
    (fun a => Finset.univ.filter fun j => rd G (z a).1 (z j).1 ≤ Rr N) with hB
  have hsub : nearSet G N z pre ⊆ B := by
    intro j hj
    simp only [nearSet, Finset.mem_filter, Finset.mem_univ, true_and] at hj
    obtain ⟨a, ha, hd⟩ := hj
    rw [hB, Finset.mem_biUnion]
    exact ⟨a, List.mem_toFinset.2 ha, by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hd⟩
  have hcardB : B.card ≤ 2 * pre.length := by
    calc B.card ≤ ∑ a ∈ pre.toFinset, (Finset.univ.filter fun j => rd G (z a).1 (z j).1 ≤ Rr N).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _a ∈ pre.toFinset, 2 := Finset.sum_le_sum fun a _ => exitQ_near_card G N z hm a
      _ = 2 * pre.toFinset.card := by rw [Finset.sum_const, smul_eq_mul]; ring
      _ ≤ 2 * pre.length := by
        have := List.toFinset_card_le pre
        omega
  calc ∑ j ∈ nearSet G N z pre, qrow G N z i j ≤ ∑ j ∈ B, qrow G N z i j :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun j _ _ => qrow_nonneg G N z i j)
    _ ≤ B.card • (N : ℝ) ^ (-(1 / 4 : ℝ)) :=
        Finset.sum_le_card_nsmul _ _ _ (fun j _ => qrow_le G N z i j)
    _ = (B.card : ℝ) * (N : ℝ) ^ (-(1 / 4 : ℝ)) := by rw [nsmul_eq_mul]
    _ ≤ (2 * (pre.length : ℝ)) * (N : ℝ) ^ (-(1 / 4 : ℝ)) := by
        apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (Nat.cast_nonneg N) _)
        exact_mod_cast hcardB
    _ = 2 * (pre.length : ℝ) * (N : ℝ) ^ (-(1 / 4 : ℝ)) := rfl

/-- **Greedy ordered choices** (`ordered_sum_lower` with `E := nearSet`, `η = 2 l N^{-1/4}`). -/
theorem exitQ_greedy (G : Geometry) (N : ℕ) [NeZero N] (z : Config N) (hm : Matched G N z) (i : Fin N)
    (A : ℝ) (hA : 32 ≤ A) (hQ : A / 4 ≤ Qi G N z i) (l : ℕ) (hN14 : 2 * (N : ℝ) ^ (-(1 / 4 : ℝ)) ≤ 1)
    (hη : 2 * (l : ℝ) * (N : ℝ) ^ (-(1 / 4 : ℝ)) ≤ 1) :
    (A / 8) ^ l ≤ ∑ tup : Fin l → Fin N,
      (if ∀ s : Fin l, tup s ∉ nearSet G N z ((List.ofFn tup).take s) then ∏ s, qrow G N z i (tup s) else 0) := by
  have hrow := exitQ_row_lower G N z hm i
  have hc0 : (0 : ℝ) ≤ (N : ℝ) ^ (-(1 / 4 : ℝ)) := Real.rpow_nonneg (Nat.cast_nonneg N) _
  have hsum : A / 4 - 1 - 2 * (N : ℝ) ^ (-(1 / 4 : ℝ)) ≤ ∑ j, qrow G N z i j := by linarith
  have hη' : 2 * (l : ℝ) * (N : ℝ) ^ (-(1 / 4 : ℝ)) ≤ ∑ j, qrow G N z i j := by
    linarith
  have hE : ∀ pre : List (Fin N), pre.length < l →
      ∑ j ∈ nearSet G N z pre, qrow G N z i j ≤ 2 * (l : ℝ) * (N : ℝ) ^ (-(1 / 4 : ℝ)) := by
    intro pre hpre
    have hlen : (pre.length : ℝ) ≤ (l : ℝ) := by exact_mod_cast hpre.le
    have := exitQ_exclusion G N z hm i pre
    nlinarith
  have hgreedy := ordered_sum_lower (fun j => qrow G N z i j) (fun j => qrow_nonneg G N z i j) l
    (nearSet G N z) (2 * (l : ℝ) * (N : ℝ) ^ (-(1 / 4 : ℝ))) hη' hE
  have hA8 : A / 8 ≤ ∑ j, qrow G N z i j - 2 * (l : ℝ) * (N : ℝ) ^ (-(1 / 4 : ℝ)) := by
    linarith
  have hpow : (A / 8) ^ l ≤ (∑ j, qrow G N z i j - 2 * (l : ℝ) * (N : ℝ) ^ (-(1 / 4 : ℝ))) ^ l :=
    pow_le_pow_left₀ (by linarith) hA8 l
  exact hpow.trans hgreedy

/-- A valid tuple with all weights nonzero is `R`-separated together with `i`. -/
theorem exitQ_sep_of_valid (G : Geometry) (N : ℕ) [NeZero N] (z : Config N) (i : Fin N) (l : ℕ)
    (tup : Fin l → Fin N)
    (hv : ∀ s : Fin l, tup s ∉ nearSet G N z ((List.ofFn tup).take s))
    (hq : ∀ s, qrow G N z i (tup s) ≠ 0) :
    (fun a : Fin (l + 1) => z ((Fin.cons i tup : Fin (l + 1) → Fin N) a)) ∈ sepSet G N (l + 1) := by
  have hiS : ∀ s, Rr N < rd G (z i).1 (z (tup s)).1 := by
    intro s
    have h := hq s
    unfold qrow at h
    split_ifs at h with hc
    · exact hc.1
    · exact absurd rfl h
  have hSS : ∀ s s' : Fin l, s < s' → Rr N < rd G (z (tup s)).1 (z (tup s')).1 := by
    intro s s' hss
    have hmem : tup s ∈ (List.ofFn tup).take s' := by
      have hlt : s.val < s'.val := hss
      rw [List.mem_iff_getElem]
      refine ⟨s.val, ?_, ?_⟩
      · simp only [List.length_take, List.length_ofFn]
        omega
      · simp [List.getElem_take, List.getElem_ofFn]
    have hnot := hv s'
    by_contra hle
    push_neg at hle
    apply hnot
    simp only [nearSet, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨tup s, hmem, hle⟩
  intro a b hab
  induction a using Fin.cases with
  | zero =>
    induction b using Fin.cases with
    | zero => exact absurd rfl hab
    | succ s' =>
      simp only [Fin.cons_zero, Fin.cons_succ]
      exact hiS s'
  | succ s =>
    induction b using Fin.cases with
    | zero =>
      simp only [Fin.cons_zero, Fin.cons_succ]
      rw [rd_comm]
      exact hiS s
    | succ s' =>
      simp only [Fin.cons_succ]
      rcases lt_trichotomy s s' with h | h | h
      · exact hSS s s' h
      · subst h
        exact absurd rfl hab
      · rw [rd_comm]
        exact hSS s' s h

/-- One tuple term: `N^{-l} ∏ ... ≥ ∏ qrow`, with the star function of the relabelled configuration. -/
theorem exitQ_tuple_term (G : Geometry) (N : ℕ) [NeZero N] (z : Config N) (i : Fin N) (l : ℕ)
    (tup : Fin l → Fin N)
    (hv : ∀ s : Fin l, tup s ∉ nearSet G N z ((List.ofFn tup).take s)) :
    ENNReal.ofReal (∏ s, qrow G N z i (tup s)) ≤
      ENNReal.ofReal (((N : ℝ)⁻¹) ^ l) * starH G N l (fun a => z ((Fin.cons i tup : Fin (l + 1) → Fin N) a)) := by
  by_cases hq : ∀ s, qrow G N z i (tup s) ≠ 0
  · have hsep := exitQ_sep_of_valid G N z i l tup hv hq
    have hqs : ∀ s, qrow G N z i (tup s) = (N : ℝ)⁻¹ * Qf N (rd G (z i).1 (z (tup s)).1) := by
      intro s
      have h := hq s
      unfold qrow at h ⊢
      split_ifs at h ⊢ with hc
      · rfl
      · exact absurd rfl h
    have hle1 : ∀ s, rd G (z i).1 (z (tup s)).1 ≤ 1 := by
      intro s
      have h := hq s
      unfold qrow at h
      split_ifs at h with hc
      · exact hc.2
      · exact absurd rfl h
    have hstar : starH G N l (fun a => z ((Fin.cons i tup : Fin (l + 1) → Fin N) a)) =
        ∏ s : Fin l, ENNReal.ofReal (Qf N (rd G (z i).1 (z (tup s)).1)) := by
      unfold starH
      rw [Set.indicator_of_mem hsep]
      refine Finset.prod_congr rfl fun s _ => ?_
      simp only [Fin.cons_zero, Fin.cons_succ]
      rw [if_pos (hle1 s)]
    rw [hstar, Finset.prod_congr rfl (fun s _ => hqs s), Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin,
      ENNReal.ofReal_mul (pow_nonneg (inv_nonneg.2 (Nat.cast_nonneg N)) l),
      ENNReal.ofReal_prod_of_nonneg (fun s _ => Hierarchy.Qf_nonneg N _)]
  · push_neg at hq
    obtain ⟨s, hs⟩ := hq
    have h0 : ∏ s, qrow G N z i (tup s) = 0 := Finset.prod_eq_zero (Finset.mem_univ s) hs
    rw [h0, ENNReal.ofReal_zero]
    exact zero_le

/-- **Pointwise Markov bound.** On a matched configuration with `Q_i ≥ A/4`,
`1 ≤ ((A/8)^l)⁻¹ N^{-l} ∑_{tup} starH(z ∘ cons i tup)`. -/
theorem exitQ_pointwise (G : Geometry) (N : ℕ) [NeZero N] (z : Config N) (hm : Matched G N z) (i : Fin N)
    (A : ℝ) (hA : 32 ≤ A) (hQ : A / 4 ≤ Qi G N z i) (l : ℕ) (hN14 : 2 * (N : ℝ) ^ (-(1 / 4 : ℝ)) ≤ 1)
    (hη : 2 * (l : ℝ) * (N : ℝ) ^ (-(1 / 4 : ℝ)) ≤ 1) :
    (1 : ℝ≥0∞) ≤ ENNReal.ofReal (((A / 8) ^ l)⁻¹ * ((N : ℝ)⁻¹) ^ l) *
      ∑ tup : Fin l → Fin N, starH G N l (fun a => z ((Fin.cons i tup : Fin (l + 1) → Fin N) a)) := by
  have hg := exitQ_greedy G N z hm i A hA hQ l hN14 hη
  have hA0 : 0 < A / 8 := by linarith
  have hpos : 0 < (A / 8) ^ l := pow_pos hA0 l
  have hterm : ∀ tup : Fin l → Fin N,
      (if ∀ s : Fin l, tup s ∉ nearSet G N z ((List.ofFn tup).take s) then ∏ s, qrow G N z i (tup s) else 0) ≥ 0 := by
    intro tup
    split_ifs
    · exact Finset.prod_nonneg fun s _ => qrow_nonneg G N z i (tup s)
    · exact le_rfl
  have h1 : ENNReal.ofReal ((A / 8) ^ l) ≤
      ENNReal.ofReal (((N : ℝ)⁻¹) ^ l) * ∑ tup : Fin l → Fin N,
        starH G N l (fun a => z ((Fin.cons i tup : Fin (l + 1) → Fin N) a)) := by
    calc ENNReal.ofReal ((A / 8) ^ l)
        ≤ ENNReal.ofReal (∑ tup : Fin l → Fin N,
            (if ∀ s : Fin l, tup s ∉ nearSet G N z ((List.ofFn tup).take s) then ∏ s, qrow G N z i (tup s) else 0)) :=
          ENNReal.ofReal_le_ofReal hg
      _ = ∑ tup : Fin l → Fin N, ENNReal.ofReal
            (if ∀ s : Fin l, tup s ∉ nearSet G N z ((List.ofFn tup).take s) then ∏ s, qrow G N z i (tup s) else 0) :=
          ENNReal.ofReal_sum_of_nonneg fun tup _ => hterm tup
      _ ≤ ∑ tup : Fin l → Fin N, ENNReal.ofReal (((N : ℝ)⁻¹) ^ l) *
            starH G N l (fun a => z ((Fin.cons i tup : Fin (l + 1) → Fin N) a)) := by
          refine Finset.sum_le_sum fun tup _ => ?_
          split_ifs with hv
          · exact exitQ_tuple_term G N z i l tup hv
          · rw [ENNReal.ofReal_zero]
            exact zero_le
      _ = ENNReal.ofReal (((N : ℝ)⁻¹) ^ l) * ∑ tup : Fin l → Fin N,
            starH G N l (fun a => z ((Fin.cons i tup : Fin (l + 1) → Fin N) a)) := by
          rw [Finset.mul_sum]
  have hone : (1 : ℝ≥0∞) = ENNReal.ofReal ((A / 8) ^ l)⁻¹ * ENNReal.ofReal ((A / 8) ^ l) := by
    rw [← ENNReal.ofReal_mul (inv_nonneg.2 hpos.le), inv_mul_cancel₀ hpos.ne', ENNReal.ofReal_one]
  calc (1 : ℝ≥0∞) = ENNReal.ofReal ((A / 8) ^ l)⁻¹ * ENNReal.ofReal ((A / 8) ^ l) := hone
    _ ≤ ENNReal.ofReal ((A / 8) ^ l)⁻¹ * (ENNReal.ofReal (((N : ℝ)⁻¹) ^ l) *
          ∑ tup : Fin l → Fin N, starH G N l (fun a => z ((Fin.cons i tup : Fin (l + 1) → Fin N) a))) :=
          mul_le_mul_of_nonneg_left h1 (zero_le (α := ℝ≥0∞))
    _ = ENNReal.ofReal (((A / 8) ^ l)⁻¹ * ((N : ℝ)⁻¹) ^ l) *
          ∑ tup : Fin l → Fin N, starH G N l (fun a => z ((Fin.cons i tup : Fin (l + 1) → Fin N) a)) := by
          rw [ENNReal.ofReal_mul (inv_nonneg.2 hpos.le), mul_assoc]

/-! ## 4. The star function -/

/-- `starH` is measurable. -/
theorem measurable_starH (G : Geometry) (N l : ℕ) : Measurable (starH G N l) := by
  have hsep : MeasurableSet (sepSet G N (l + 1)) := by
    have : sepSet G N (l + 1) = ⋂ a : Fin (l + 1), ⋂ b : Fin (l + 1),
        {w : Fin (l + 1) → Phase | a ≠ b → Rr N < rd G (w a).1 (w b).1} := by
      ext w
      simp [sepSet]
    rw [this]
    refine MeasurableSet.iInter fun a => MeasurableSet.iInter fun b => ?_
    by_cases hab : a = b
    · simp [hab]
    · simp only [hab, ne_eq, not_false_eq_true, true_implies]
      exact measurableSet_lt measurable_const (measurable_rdW G a b)
  have hfac : ∀ s : Fin l, Measurable (fun w : Fin (l + 1) → Phase =>
      if rd G (w 0).1 (w s.succ).1 ≤ 1 then ENNReal.ofReal (Qf N (rd G (w 0).1 (w s.succ).1)) else 0) := by
    intro s
    have hr : Measurable (fun w : Fin (l + 1) → Phase => rd G (w 0).1 (w s.succ).1) :=
      measurable_rdW G 0 s.succ
    have hq : Measurable (fun w : Fin (l + 1) → Phase => ENNReal.ofReal (Qf N (rd G (w 0).1 (w s.succ).1))) :=
      ENNReal.measurable_ofReal.comp (Stops.measurable_Qf N |>.comp hr)
    exact Measurable.ite (measurableSet_le hr measurable_const) hq measurable_const
  unfold starH
  exact Measurable.indicator (Finset.measurable_prod _ fun s _ => hfac s) hsep

/-- `starH` is translation invariant. -/
theorem starH_translate (G : Geometry) (N l : ℕ) (a : Pos) (w : Fin (l + 1) → Phase) :
    starH G N l (translate a w) = starH G N l w := by
  have hmem : translate a w ∈ sepSet G N (l + 1) ↔ w ∈ sepSet G N (l + 1) := by
    simp only [sepSet, Set.mem_setOf_eq, translate, rd_add_common]
  unfold starH
  simp only [Set.indicator_apply, hmem, translate, rd_add_common]

/-- A non-injective label map gives `0`. -/
theorem starH_comp_noninj (G : Geometry) (N l : ℕ) [NeZero N] (ι : Fin (l + 1) → Fin N)
    (hι : ¬ Function.Injective ι) (z : Config N) :
    starH G N l (fun a => z (ι a)) = 0 := by
  have hnot : (fun a => z (ι a)) ∉ sepSet G N (l + 1) := by
    intro hmem
    simp only [Function.Injective, not_forall] at hι
    obtain ⟨a, b, hab, hne⟩ := hι
    have h := hmem a b hne
    simp only [hab, rd_self] at h
    have hpos := Rr_pos_aux N
    linarith
  unfold starH
  exact Set.indicator_of_notMem hnot _

/-- Pointwise comparison with the radial weights on the separated set. -/
theorem starH_rpow_le (G : Geometry) (N l : ℕ) [NeZero N] (w : Fin (l + 1) → Phase) :
    starH G N l w ^ (256 / 255 : ℝ) ≤ ∏ s : Fin l, phiQ (rd G (w 0).1 (w s.succ).1) := by
  have hp : (0 : ℝ) ≤ 256 / 255 := by norm_num
  unfold starH
  by_cases hw : w ∈ sepSet G N (l + 1)
  · rw [Set.indicator_of_mem hw, ← ENNReal.prod_rpow_of_nonneg hp]
    apply Finset.prod_le_prod
    intro s _
    have hr : Rr N < rd G (w 0).1 (w s.succ).1 := hw 0 s.succ (Fin.succ_ne_zero s).symm
    have hrpos : 0 < rd G (w 0).1 (w s.succ).1 := (Rr_pos_aux N).trans hr
    unfold phiQ
    by_cases h1 : rd G (w 0).1 (w s.succ).1 ≤ 1
    · rw [if_pos h1, if_pos h1, ENNReal.ofReal_rpow_of_nonneg (Hierarchy.Qf_nonneg N _) hp]
      apply ENNReal.ofReal_le_ofReal
      calc Qf N (rd G (w 0).1 (w s.succ).1) ^ (256 / 255 : ℝ)
          ≤ ((rd G (w 0).1 (w s.succ).1) ^ (-(2 : ℝ))) ^ (256 / 255 : ℝ) :=
            Real.rpow_le_rpow (Hierarchy.Qf_nonneg N _) (exitQ_Qf_le_rpow N hrpos) hp
        _ = (rd G (w 0).1 (w s.succ).1) ^ (-(512 / 255 : ℝ)) := by
            rw [← Real.rpow_mul hrpos.le]
            norm_num
    · rw [if_neg h1, if_neg h1, ENNReal.zero_rpow_of_pos (by norm_num)]
  · rw [Set.indicator_of_notMem hw, ENNReal.zero_rpow_of_pos (by norm_num)]
    exact zero_le

/-- `phiQ` is measurable. -/
theorem measurable_phiQ : Measurable phiQ := by
  unfold phiQ
  exact Measurable.ite (measurableSet_le measurable_id measurable_const)
    (ENNReal.measurable_ofReal.comp (measurable_id.pow_const _)) measurable_const

/-- `∫ φ_Q(‖z‖) < ∞` (the radial power with exponent `512/255 < 3`). -/
theorem phiQ_lintegral_lt_top : ∫⁻ z : Pos, phiQ ‖z‖ < ⊤ :=
  radPow_lintegral_lt_top (p := 512 / 255) (by norm_num)

theorem latticeC_lt_top : latticeC < ⊤ :=
  ENNReal.mul_lt_top ENNReal.ofReal_lt_top lattice_exp_tsum_lt_top

/-- The constant `K` of point 4. -/
noncomputable def starK (l0 : ℝ) : ℝ≥0∞ := (∫⁻ x : Pos, omegaWt x) * ∫⁻ u : Pos, qv l0 u

/-- The constant `a` of point 4. -/
noncomputable def starA (l0 : ℝ) : ℝ≥0∞ := (latticeC * ∫⁻ z : Pos, phiQ ‖z‖) * ∫⁻ u : Pos, qv l0 u

theorem starK_lt_top {l0 : ℝ} (hl0 : 0 < l0) : starK l0 < ⊤ :=
  ENNReal.mul_lt_top omegaWt_lintegral_lt_top (qv_lintegral_lt_top hl0)

theorem starA_lt_top {l0 : ℝ} (hl0 : 0 < l0) : starA l0 < ⊤ :=
  ENNReal.mul_lt_top (ENNReal.mul_lt_top latticeC_lt_top phiQ_lintegral_lt_top) (qv_lintegral_lt_top hl0)

/-- `∫ starH^{256/255} freeW ≤ K a^l`, from `starH_rpow_le` and `freeW_star_integral`. -/
theorem starH_integral (G : Geometry) (N l : ℕ) [NeZero N] {l0 : ℝ} (hl0 : 0 < l0) :
    ∫⁻ w : Fin (l + 1) → Phase, starH G N l w ^ (256 / 255 : ℝ) * ENNReal.ofReal (freeW G l0 (Nat.succ_pos l) w) ≤
      starK l0 * starA l0 ^ l := by
  have h1 := freeW_star_integral G l0 hl0 l (φ := phiQ) measurable_phiQ
  unfold starK starA
  calc ∫⁻ w : Fin (l + 1) → Phase, starH G N l w ^ (256 / 255 : ℝ) * ENNReal.ofReal (freeW G l0 (Nat.succ_pos l) w)
      ≤ ∫⁻ w : Fin (l + 1) → Phase,
          (∏ s : Fin l, phiQ (rd G (w 0).1 (w s.succ).1)) * ENNReal.ofReal (freeW G l0 (Nat.succ_pos l) w) :=
        lintegral_mono fun w => by
          gcongr
          exact starH_rpow_le G N l w
    _ ≤ _ := h1

end VPFPChaos.Stops

end
