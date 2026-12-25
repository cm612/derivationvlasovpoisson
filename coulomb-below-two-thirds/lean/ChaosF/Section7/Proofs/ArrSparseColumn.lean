module

public import ChaosF.Section7.Proofs.ArrTubeCover
public import ChaosF.Section7.Proofs.ArrSparseWindow

/-! # Cardinality of a column at sparse tube scales -/

@[expose] public section

namespace ChaosF.Proofs

open Set Finset S6 S7 Classical

private lemma arr_sparse_column_scale {N : ℕ} (hn : 2 ≤ N) {z y u : ℝ}
    (hz₀ : 0 ≤ z) (hz : z ≤ scRho N) (hy : y ≤ scTau N)
    (hsp : N * scTau N * y^2 * min 1 (u^4) ≤ powScale 20000 N) :
    (N : ℝ)^2 * scTau N * z^2 * arr_tube_vol N y u ≤ 1 := by
  have hn₁ : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hn₀ : (0 : ℝ) < N := zero_lt_one.trans_le hn₁
  have hτ : 0 ≤ scTau N := Real.rpow_nonneg hn₀.le _
  have hpow : 0 ≤ powScale 20000 N := Real.rpow_nonneg hn₀.le _
  have hρ : (N : ℝ) * scTau N * (scRho N)^2 * powScale 20000 N ≤ 1 := by
    unfold scTau scRho powScale
    nth_rewrite 1 [← Real.rpow_one (N : ℝ)]
    rw [← Real.rpow_mul_natCast hn₀.le, ← Real.rpow_add hn₀, ← Real.rpow_add hn₀, ← Real.rpow_add hn₀]
    exact Real.rpow_le_one_of_one_le_of_nonpos hn₁ (by norm_num [eta])
  calc
    _ = ((N : ℝ) * scTau N * z^2) * (N * scTau N * y^2 * min 1 (u^4)) := by
      rw [arr_tube_vol, if_pos hy]
      ring
    _ ≤ ((N : ℝ) * scTau N * z^2) * powScale 20000 N :=
      mul_le_mul_of_nonneg_left hsp (by positivity)
    _ ≤ _ := (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hz₀ hz 2)
      (mul_nonneg hn₀.le hτ)) hpow).trans hρ

theorem arr_sparse_column {N : ℕ} (hn : 2 ≤ N) (F : Pred) (L : Restart N) (b : Bool)
    (Z : Config N) (S : Finset (Fin N)) (κ A z y u : ℝ)
    (hlen : F.θ - F.α ≤ scTau N) (hA : 0 ≤ A) (hz : z ∈ Icc (F.E.ε N) (scRho N))
    (hy : y ≤ scTau N) (hsp : N * scTau N * y^2 * min 1 (u^4) ≤ powScale 20000 N)
    (hc : ∀ W : arr_Window, W.Valid F N →
      ((((S.filter (Hits F L b Z W.w y u W.l W.r)) ×ˢ S).filter fun e =>
        Fine F L b Z (ypos F L b Z) κ z (Icc L.I.b L.T') e.1 e.2).card : ℝ) ≤
        A * (1 + (N : ℝ)^2 * scTau N * z^2 * arr_tube_vol N y u))
    (k : Fin N) (hk : ‖(Z k).2‖ ≤ logScale N^2) :
    ((Finset.univ.filter fun e : Fin N × Fin N => e.1 ∈ S ∧ e.2 ∈ S ∧
      Fine F L b Z (ypos F L b Z) κ z (Icc L.I.b L.T') e.1 e.2 ∧
      ∃ t ∈ Icc F.α F.θ, ‖(F.rel (L.I.from' b) Z e.1 k t).1‖ ≤ y ∧
        ‖(F.rel (L.I.from' b) Z e.1 k t).2‖ ≤ u).card : ℝ) ≤ 8 * logScale N^2 * A := by
  classical
  obtain ⟨G, hGc, hGm, hGcov⟩ := arr_sparse_window hn F (Z k) hlen hk
  let P (W : arr_Window) := ((S.filter (Hits F L b Z W.w y u W.l W.r)) ×ˢ S).filter
    (fun e => Fine F L b Z (ypos F L b Z) κ z (Icc L.I.b L.T') e.1 e.2)
  let B := Finset.univ.filter fun e : Fin N × Fin N => e.1 ∈ S ∧ e.2 ∈ S ∧
    Fine F L b Z (ypos F L b Z) κ z (Icc L.I.b L.T') e.1 e.2 ∧
    ∃ t ∈ Icc F.α F.θ, ‖(F.rel (L.I.from' b) Z e.1 k t).1‖ ≤ y ∧
      ‖(F.rel (L.I.from' b) Z e.1 k t).2‖ ≤ u
  have hB : B ⊆ G.biUnion P := by
    intro e he
    obtain ⟨_, hi, hj, hf, t, ht, hp, hvel⟩ := mem_filter.mp he
    obtain ⟨W, hW, htW⟩ := hGcov t ht
    have heq := (hGm W hW).2
    have hhit : Hits F L b Z W.w y u W.l W.r e.1 := by
      rw [heq]
      exact ⟨t, htW, by simpa only [Pred.rel, Pred.path, Prod.fst_sub] using hp,
        by simpa only [Pred.rel, Pred.path, Prod.snd_sub] using hvel⟩
    exact mem_biUnion.mpr ⟨W, hW, mem_filter.mpr ⟨mem_product.mpr ⟨mem_filter.mpr ⟨hi, hhit⟩, hj⟩, hf⟩⟩
  have hvol := arr_sparse_column_scale hn
    ((Real.rpow_nonneg (Nat.cast_nonneg _) _ : 0 ≤ F.E.ε N).trans hz.1) hz.2 hy hsp
  have hP (W : arr_Window) (hW : W ∈ G) : ((P W).card : ℝ) ≤ 2*A := by
    refine (hc W (hGm W hW).1).trans ?_
    simpa only [show (1 : ℝ) + 1 = 2 by norm_num, mul_comm A 2] using
      mul_le_mul_of_nonneg_left (add_le_add_right hvol 1) hA
  change (B.card : ℝ) ≤ _
  calc
    _ ≤ ∑ W ∈ G, ((P W).card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hB).trans card_biUnion_le
    _ ≤ ∑ _W ∈ G, (2*A) := sum_le_sum hP
    _ = (G.card : ℝ) * (2*A) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ (4 * logScale N^2) * (2*A) := mul_le_mul_of_nonneg_right hGc (by positivity)
    _ = _ := by ring

end ChaosF.Proofs
