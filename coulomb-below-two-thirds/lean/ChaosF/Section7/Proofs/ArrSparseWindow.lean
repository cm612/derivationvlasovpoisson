module

public import ChaosF.Section7.Proofs.ArrTubeRequest
public import ChaosF.Section3.Proofs.SparsePolyAux

/-! # A time-window cover for one bounded-speed trajectory -/

@[expose] public section

namespace ChaosF.Proofs

open Set Finset S6 S7

theorem arr_sparse_window {N : ℕ} (hn : 2 ≤ N) (F : Pred) (w : Phase)
    (hlen : F.θ - F.α ≤ scTau N) (hw : ‖w.2‖ ≤ logScale N ^ 2) :
    ∃ G : Finset arr_Window, (G.card : ℝ) ≤ 4 * logScale N ^ 2 ∧
      (∀ W ∈ G, W.Valid F N ∧ W.w = w) ∧
      ∀ t ∈ Icc F.α F.θ, ∃ W ∈ G, t ∈ Icc W.l W.r := by
  classical
  by_cases hab : F.α ≤ F.θ
  swap
  · exact ⟨∅, by simp; positivity, by simp, fun t ht => (hab (ht.1.trans ht.2)).elim⟩
  have hn₀ : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hτ : 0 < scTau N := Real.rpow_pos_of_pos hn₀ _
  let U := 1 + ‖w.2‖
  have hU : 0 < U := by unfold U; positivity
  let δ := scTau N / U
  have hδ : 0 < δ := div_pos hτ hU
  have hδU : δ * U = scTau N := div_mul_cancel₀ _ hU.ne'
  let n := ⌊(F.θ - F.α) / δ⌋₊
  let a (j : ℕ) := F.α + (j : ℝ) * δ
  let W (j : ℕ) : arr_Window := ⟨w, a j, min F.θ (a (j+1))⟩
  let G := (range (n + 1)).image W
  have hnc : (n : ℝ) ≤ (F.θ - F.α) / δ :=
    Nat.floor_le (div_nonneg (sub_nonneg.mpr hab) hδ.le)
  refine ⟨G, ?_, ?_, ?_⟩
  · have hcard : G.card ≤ n + 1 := card_image_le.trans_eq (card_range _)
    have hcard' : (G.card : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast hcard
    have hnU : (n : ℝ) ≤ U := hnc.trans ((div_le_iff₀ hδ).mpr (by rw [mul_comm, hδU]; exact hlen))
    have hL := one_le_pow₀ (st_logScale_one hn) (n := 2)
    unfold U at hnU
    linarith
  · intro V hV
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hV
    have hjn : j ≤ n := Nat.le_of_lt_succ (mem_range.mp hj)
    have hjθ : a j ≤ F.θ := by
      have hj' : (j : ℝ) ≤ (F.θ - F.α) / δ := (Nat.cast_le.mpr hjn).trans hnc
      have h := (le_div_iff₀ hδ).mp hj'
      unfold a
      linarith
    have hsucc : a j ≤ a (j+1) := by unfold a; push_cast; linarith
    refine ⟨⟨le_add_of_nonneg_right (by positivity), le_min hjθ hsucc, min_le_left _ _, ?_⟩, rfl⟩
    change (min F.θ (a (j+1)) - a j) * U ≤ scTau N
    rw [← hδU]
    apply mul_le_mul_of_nonneg_right _ hU.le
    have hj := min_le_right F.θ (a (j+1))
    unfold a at hj ⊢
    push_cast at hj ⊢
    linarith
  · intro t ht
    let j := ⌊(t - F.α) / δ⌋₊
    have hjn : j ≤ n := Nat.floor_mono (div_le_div_of_nonneg_right (by linarith [ht.2]) hδ.le)
    have hlo : (j : ℝ) ≤ (t - F.α) / δ := Nat.floor_le (div_nonneg (sub_nonneg.mpr ht.1) hδ.le)
    have hhi : (t - F.α) / δ < (j : ℝ) + 1 := Nat.lt_floor_add_one _
    refine ⟨W j, mem_image.mpr ⟨j, mem_range.mpr (Nat.lt_succ_of_le hjn), rfl⟩, ?_, ?_⟩
    · change a j ≤ t
      have hh := (le_div_iff₀ hδ).mp hlo
      unfold a
      linarith
    · change t ≤ min F.θ (a (j+1))
      refine le_min ht.2 ?_
      have hh := (div_lt_iff₀ hδ).mp hhi
      unfold a
      push_cast
      linarith

end ChaosF.Proofs
