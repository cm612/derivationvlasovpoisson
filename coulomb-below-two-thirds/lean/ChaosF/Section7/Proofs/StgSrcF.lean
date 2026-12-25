module

public import ChaosF.Section7.Proofs.StgClauses
public import ChaosF.Section7.Proofs.TasmBase

/-! # Source clause, part F: the count of fine pairs visiting a tube (prefix `sts_`)

`sts_tube_count` (U4): from the weighted tube clause `stg_tubes_weighted`, applied to `3L²` windows of length
`τ/(1+L²)` covering `[α,θ]`, the pairs `(i,j) ∈ S×S` which are fine at `z` and whose label `i` visits the tube of `w`
within radius `Y` have at most `Λ₁ (6L²) (1 + N²τ²Y²z²)` members.
-/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF ChaosF.S6 ChaosF.S7
open Set MeasureTheory Classical Finset

/-- A minimum shifted by `h ≥ 0` grows by at most `h`. -/
theorem sts_min_add_le (a b h : ℝ) (hh : 0 ≤ h) : min (a + h) b ≤ min a b + h := by
  rcases le_total a b with hab | hab
  · rw [min_eq_left hab]; exact min_le_left _ _
  · rw [min_eq_right hab]; exact (min_le_right _ _).trans (by linarith)

/-- **U4, the tube count** (`sts_tube_count`). -/
theorem sts_tube_count (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf κ Λ₁ : ℝ) (F : Pred) (N : ℕ) (L : Restart N) (back : Bool)
    (Z : Config N) (S : Finset (Fin N)) (hΛ : 0 ≤ Λ₁)
    (hT : stg_tubes_weighted F L back Z (ypos F L back Z) κ Λ₁ S)
    (h3 : 3 ≤ N) (hS : F.Setup (L.I.from' back) P Bs T pad Cf cf N) (hαθ : F.α ≤ F.θ)
    (hτpad : scTau N ≤ pad / 2) (hC4 : Cf * scTau N ≤ 1 / 4)
    (hSpd : ∀ i ∈ S, ‖(Z i).2‖ ≤ logScale N ^ 2) (z : ℝ) (hz0 : 0 < z)
    (hz : z ∈ Icc (F.E.ε N) (scRho N)) (w : Phase) (hw : ‖w.2‖ ≤ logScale N ^ 2)
    (Y : ℝ) (hY1 : scRf N ≤ Y) (hY2 : Y ≤ scTau N) :
    ((S ×ˢ S).filter fun p => p.1 ≠ p.2 ∧ Fine F L back Z (ypos F L back Z) κ z (Icc L.I.b L.T') p.1 p.2 ∧
        ∃ t ∈ Icc F.α F.θ, ‖(F.path (L.I.from' back) Z p.1 t).1 - (F.E.φ t (L.I.from' back) w).1‖ ≤ Y).card ≤
      Λ₁ * (6 * logScale N ^ 2) * (1 + N ^ 2 * scTau N ^ 2 * Y ^ 2 * z ^ 2) := by
  obtain ⟨hL1, -, -⟩ := tasm_logScale N h3
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hL2 : 1 ≤ logScale N ^ 2 := one_le_pow₀ hL1
  have hτ : 0 < scTau N := Real.rpow_pos_of_pos hN0 _
  have hwin : Icc F.α F.θ ⊆ Icc F.α (F.α + scTau N) := fun _ ht => ⟨ht.1, by linarith [ht.2, hS.ok.length]⟩
  have hsp : ∀ i ∈ S, ∀ t ∈ Icc F.α (F.α + scTau N), ‖(F.E.φ t (L.I.from' back) (Z i)).2‖ ≤ logScale N ^ 2 + 1 / 4 := by
    intro i hi t ht
    have := tasm_speed (L.I.from' back) P Bs T pad Cf cf hS (Z i) t ht hτpad
    linarith [hSpd i hi]
  have hwsp : ∀ t ∈ Icc F.α (F.α + scTau N), ‖(F.E.φ t (L.I.from' back) w).2‖ ≤ logScale N ^ 2 + 1 / 4 := by
    intro t ht
    have := tasm_speed (L.I.from' back) P Bs T pad Cf cf hS w t ht hτpad
    linarith
  -- the windows
  set h : ℝ := scTau N / (1 + logScale N ^ 2) with hh
  have hh0 : 0 < h := div_pos hτ (by positivity)
  have hτh : h * (1 + logScale N ^ 2) = scTau N := by
    rw [hh]; field_simp
  set K : ℕ := ⌊1 + logScale N ^ 2⌋₊ + 1 with hK
  have hKle : (K : ℝ) ≤ 3 * logScale N ^ 2 := by
    have h1 : (⌊1 + logScale N ^ 2⌋₊ : ℝ) ≤ 1 + logScale N ^ 2 := Nat.floor_le (by positivity)
    rw [hK]; push_cast; linarith
  let t1 : ℕ → ℝ := fun k => min (F.α + k * h) F.θ
  let t2 : ℕ → ℝ := fun k => min (F.α + k * h + h) F.θ
  have hwd : ∀ k : ℕ, F.α ≤ t1 k ∧ t1 k ≤ t2 k ∧ t2 k ≤ F.θ ∧ (t2 k - t1 k) * (1 + ‖w.2‖) ≤ scTau N := by
    intro k
    have hk0 : (0 : ℝ) ≤ k * h := by positivity
    have e1 : t2 k ≤ t1 k + h := sts_min_add_le _ _ _ hh0.le
    have e2 : t1 k ≤ t2 k := min_le_min (by linarith) le_rfl
    have e3 : 0 ≤ t2 k - t1 k := by linarith
    refine ⟨le_min (by linarith) hαθ, e2, min_le_right _ _, ?_⟩
    have hm : (t2 k - t1 k) * (1 + ‖w.2‖) ≤ h * (1 + logScale N ^ 2) :=
      mul_le_mul (by linarith) (by linarith) (by positivity) hh0.le
    linarith
  -- coverage of `[α, θ]`
  have hcover : ∀ t ∈ Icc F.α F.θ, ∃ k ∈ Finset.range K, t ∈ Icc (t1 k) (t2 k) := by
    intro t ht
    have htτ : t - F.α ≤ scTau N := by
      have := hwin ht
      linarith [this.2]
    have hxτ : (t - F.α) / h ≤ 1 + logScale N ^ 2 := by
      rw [div_le_iff₀ hh0]
      nlinarith
    have hx0 : 0 ≤ (t - F.α) / h := div_nonneg (by linarith [ht.1]) hh0.le
    have hkK : ⌊(t - F.α) / h⌋₊ < K := by
      rw [hK]
      have := Nat.floor_mono hxτ
      omega
    refine ⟨⌊(t - F.α) / h⌋₊, Finset.mem_range.2 hkK, ?_⟩
    have hf1 := Nat.floor_le hx0
    have hf2 := Nat.lt_floor_add_one ((t - F.α) / h)
    have hk1 : (⌊(t - F.α) / h⌋₊ : ℝ) * h ≤ t - F.α := by
      have := mul_le_mul_of_nonneg_right hf1 hh0.le
      rwa [div_mul_cancel₀ _ hh0.ne'] at this
    have hk2 : t - F.α < ((⌊(t - F.α) / h⌋₊ : ℝ) + 1) * h := by
      have := mul_lt_mul_of_pos_right hf2 hh0
      rwa [div_mul_cancel₀ _ hh0.ne'] at this
    constructor
    · exact (min_le_left _ _).trans (by linarith)
    · exact le_min (by linarith) ht.2
  -- the bound of one window
  have hwb : ∀ k : ℕ, ∑ i ∈ S.filter (Hits F L back Z w Y (4 * logScale N ^ 2) (t1 k) (t2 k)),
      ∑ j ∈ S.erase i, Ww F L back Z (ypos F L back Z) κ z (Icc L.I.b L.T') i j ≤
      Λ₁ * (charge N / z ^ 2 + N * scTau N ^ 2 * Y ^ 2) := by
    intro k
    have hY' : Y / scTau N ≤ 4 * logScale N ^ 2 := by
      rw [div_le_iff₀ hτ]; nlinarith
    have hb := hT z hz w Y (4 * logScale N ^ 2) (t1 k) (t2 k) (hwd k).1 (hwd k).2.1 (hwd k).2.2.1
      (hwd k).2.2.2 hY1 hY'
    rw [if_pos hY2] at hb
    have hq : 0 ≤ charge N := by
      have : charge N = (N : ℝ)⁻¹ := rfl
      rw [this]; positivity
    have hmin : min 1 ((4 * logScale N ^ 2) ^ 4) ≤ 1 := min_le_left _ _
    have hmin0 : 0 ≤ min 1 ((4 * logScale N ^ 2) ^ 4) := le_min zero_le_one (by positivity)
    have hX : N * scTau N ^ 2 * Y ^ 2 * min 1 ((4 * logScale N ^ 2) ^ 4) ≤ N * scTau N ^ 2 * Y ^ 2 := by
      have : (0 : ℝ) ≤ N * scTau N ^ 2 * Y ^ 2 := by positivity
      nlinarith
    calc _ ≤ Λ₁ * (charge N / z ^ 2 + N * scTau N ^ 2 * Y ^ 2 * min 1 ((4 * logScale N ^ 2) ^ 4)) := hb
      _ ≤ Λ₁ * (charge N / z ^ 2 + N * scTau N ^ 2 * Y ^ 2) :=
          mul_le_mul_of_nonneg_left (by linarith) hΛ
  -- the pairs of window `k`, and their union over the windows
  have hsub : ((S ×ˢ S).filter fun p => p.1 ≠ p.2 ∧ Fine F L back Z (ypos F L back Z) κ z (Icc L.I.b L.T') p.1 p.2 ∧
      ∃ t ∈ Icc F.α F.θ, ‖(F.path (L.I.from' back) Z p.1 t).1 - (F.E.φ t (L.I.from' back) w).1‖ ≤ Y)
      ⊆ (Finset.range K).biUnion fun k => ((S.filter (Hits F L back Z w Y (4 * logScale N ^ 2) (t1 k) (t2 k))) ×ˢ S).filter
          fun p => p.1 ≠ p.2 ∧ Fine F L back Z (ypos F L back Z) κ z (Icc L.I.b L.T') p.1 p.2 := by
    intro p hp
    rw [mem_filter, mem_product] at hp
    obtain ⟨⟨h1S, h2S⟩, hne, hF, t, ht, hvis⟩ := hp
    obtain ⟨k, hk, htk⟩ := hcover t ht
    rw [Finset.mem_biUnion]
    refine ⟨k, hk, ?_⟩
    rw [mem_filter, mem_product]
    refine ⟨⟨?_, h2S⟩, hne, hF⟩
    refine mem_filter.2 ⟨h1S, ?_⟩
    unfold Hits
    refine ⟨t, htk, hvis, ?_⟩
    have hts : t ∈ Icc F.α (F.α + scTau N) := hwin ht
    show ‖(F.E.φ t (L.I.from' back) (Z p.1)).2 - (F.E.φ t (L.I.from' back) w).2‖ ≤ 4 * logScale N ^ 2
    have a1 := hsp p.1 h1S t hts
    have a2 := hwsp t hts
    exact (norm_sub_le _ _).trans (by linarith)
  have hcardP := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  -- the weighted sum over one window dominates the count of its pairs
  have hq : 0 ≤ charge N := by
    have : charge N = (N : ℝ)⁻¹ := rfl
    rw [this]; positivity
  have hc0 : 0 < charge N / z ^ 2 := div_pos (by
    have : charge N = (N : ℝ)⁻¹ := rfl
    rw [this]; positivity) (by positivity)
  have hself : ∀ i, Ww F L back Z (ypos F L back Z) κ z (Icc L.I.b L.T') i i = 0 := by
    intro i; unfold Ww; rw [if_neg (fun h => h.1 rfl)]
  have hWW : ∀ i j, 0 ≤ Ww F L back Z (ypos F L back Z) κ z (Icc L.I.b L.T') i j := by
    intro i j; unfold Ww; split_ifs
    · exact div_nonneg hq (sq_nonneg _)
    · exact le_rfl
  have hlb : ∀ k : ℕ, ((((S.filter (Hits F L back Z w Y (4 * logScale N ^ 2) (t1 k) (t2 k))) ×ˢ S).filter
      fun p => p.1 ≠ p.2 ∧ Fine F L back Z (ypos F L back Z) κ z (Icc L.I.b L.T') p.1 p.2).card : ℝ) *
        (charge N / z ^ 2) ≤ ∑ i ∈ S.filter (Hits F L back Z w Y (4 * logScale N ^ 2) (t1 k) (t2 k)),
          ∑ j ∈ S.erase i, Ww F L back Z (ypos F L back Z) κ z (Icc L.I.b L.T') i j := by
    intro k
    set A := S.filter (Hits F L back Z w Y (4 * logScale N ^ 2) (t1 k) (t2 k)) with hA
    set Pk := (A ×ˢ S).filter fun p => p.1 ≠ p.2 ∧ Fine F L back Z (ypos F L back Z) κ z (Icc L.I.b L.T') p.1 p.2 with hPk
    have hAS : A ⊆ S := filter_subset _ _
    have hWc : ∀ p ∈ Pk, Ww F L back Z (ypos F L back Z) κ z (Icc L.I.b L.T') p.1 p.2 = charge N / z ^ 2 := by
      intro p hp
      rw [hPk, mem_filter] at hp
      unfold Ww
      rw [if_pos hp.2.2]
    have h1 : ∑ p ∈ Pk, Ww F L back Z (ypos F L back Z) κ z (Icc L.I.b L.T') p.1 p.2 =
        (Pk.card : ℝ) * (charge N / z ^ 2) := by
      rw [sum_congr rfl hWc, sum_const, nsmul_eq_mul]
    have h2 : ∑ p ∈ Pk, Ww F L back Z (ypos F L back Z) κ z (Icc L.I.b L.T') p.1 p.2 ≤
        ∑ p ∈ A ×ˢ S, Ww F L back Z (ypos F L back Z) κ z (Icc L.I.b L.T') p.1 p.2 :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun p _ _ => hWW _ _)
    rw [sum_product] at h2
    have h3 : ∑ i ∈ A, ∑ j ∈ S, Ww F L back Z (ypos F L back Z) κ z (Icc L.I.b L.T') i j =
        ∑ i ∈ A, ∑ j ∈ S.erase i, Ww F L back Z (ypos F L back Z) κ z (Icc L.I.b L.T') i j := by
      refine sum_congr rfl fun i hi => ?_
      rw [← add_sum_erase S _ (hAS hi), hself, zero_add]
    rw [← h1]
    exact h2.trans h3.le
  -- the window bounds, summed over the windows
  have hmain := mul_le_mul_of_nonneg_right (Nat.cast_le.2 hcardP) hc0.le
  rw [Nat.cast_sum, sum_mul] at hmain
  have hB := sum_le_sum fun k (_ : k ∈ Finset.range K) => (hlb k).trans (hwb k)
  rw [sum_const, card_range, nsmul_eq_mul] at hB
  have hmain' := hmain.trans hB
  -- the algebra of the constants
  have hN : (N : ℝ) ≠ 0 := hN0.ne'
  have hzne : z ≠ 0 := hz0.ne'
  have hid : charge N / z ^ 2 * (1 + N ^ 2 * scTau N ^ 2 * Y ^ 2 * z ^ 2) =
      charge N / z ^ 2 + N * scTau N ^ 2 * Y ^ 2 := by
    have : charge N = (N : ℝ)⁻¹ := rfl
    rw [this]; field_simp
  have hX0 : 0 ≤ 1 + N ^ 2 * scTau N ^ 2 * Y ^ 2 * z ^ 2 := by positivity
  have hfin : ((S ×ˢ S).filter fun p => p.1 ≠ p.2 ∧ Fine F L back Z (ypos F L back Z) κ z (Icc L.I.b L.T') p.1 p.2 ∧
      ∃ t ∈ Icc F.α F.θ, ‖(F.path (L.I.from' back) Z p.1 t).1 - (F.E.φ t (L.I.from' back) w).1‖ ≤ Y).card ≤
      K * (Λ₁ * (1 + N ^ 2 * scTau N ^ 2 * Y ^ 2 * z ^ 2)) := by
    refine le_of_mul_le_mul_right ?_ hc0
    calc _ ≤ K * (Λ₁ * (charge N / z ^ 2 + N * scTau N ^ 2 * Y ^ 2)) := hmain'
      _ = K * (Λ₁ * (1 + N ^ 2 * scTau N ^ 2 * Y ^ 2 * z ^ 2)) * (charge N / z ^ 2) := by
          rw [← hid]; ring
  have hK6 : (K : ℝ) ≤ 6 * logScale N ^ 2 := by nlinarith
  have hΛX : 0 ≤ Λ₁ * (1 + N ^ 2 * scTau N ^ 2 * Y ^ 2 * z ^ 2) := mul_nonneg hΛ hX0
  calc _ ≤ K * (Λ₁ * (1 + N ^ 2 * scTau N ^ 2 * Y ^ 2 * z ^ 2)) := hfin
    _ ≤ (6 * logScale N ^ 2) * (Λ₁ * (1 + N ^ 2 * scTau N ^ 2 * Y ^ 2 * z ^ 2)) :=
        mul_le_mul_of_nonneg_right hK6 hΛX
    _ = Λ₁ * (6 * logScale N ^ 2) * (1 + N ^ 2 * scTau N ^ 2 * Y ^ 2 * z ^ 2) := by ring

end ChaosF.Proofs
