module

public import ChaosF.Section4.Proofs.PrcCellB

/-! # Part F, Section 4: removal of the bad triples by the dyadic cells (`S:prices`)

Proof of `prc_cell_triples_bad`: the cell of a triple is the pair of cells of `(i,j)` and `(i,k)`; a cell
containing a bad triple is covered by one set `O` of `PrcTripleAt`. -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory Set Classical
open ChaosF
open Finset

variable {N : ℕ} {E : Env} {I : Step N} {back : Bool} {Z : Config N} {C : ℝ} {m : ℕ}

lemma prc_cell_one_bound {h R U r₀ u₀ : ℝ} (hh : 0 ≤ h) (hR0 : 0 ≤ R) (hRle : R ≤ 2 * r₀)
    (hU0 : 0 ≤ U) (hUle : U ≤ 2 * u₀) : h * R ^ 2 * U ^ 4 ≤ 64 * (h * r₀ ^ 2 * u₀ ^ 4) := by
  have h1 : R ^ 2 ≤ (2 * r₀) ^ 2 := by gcongr
  have h2 : U ^ 4 ≤ (2 * u₀) ^ 4 := by gcongr
  have h5 : R ^ 2 * U ^ 4 ≤ (2 * r₀) ^ 2 * (2 * u₀) ^ 4 :=
    mul_le_mul h1 h2 (by positivity) (by positivity)
  have h6 : h * R ^ 2 * U ^ 4 = h * (R ^ 2 * U ^ 4) := by ring
  have h7 : 64 * (h * r₀ ^ 2 * u₀ ^ 4) = h * ((2 * r₀) ^ 2 * (2 * u₀) ^ 4) := by ring
  rw [h6, h7]
  exact mul_le_mul_of_nonneg_left h5 hh

theorem prc_cell_triples_bad_proof (hs : PrcCellScales E I) (hC : 0 ≤ C) (hcov : PrcTripleAt E I back Z C m)
    (d : ℝ) (hd : d ≤ I.h) (bad : ℝ → ℝ → ℝ → ℝ → Prop) (X : ℝ)
    (hbad : ∀ r u r' u', PrcAdm E I I.h r u → PrcAdm E I d r' u' → bad r u r' u' →
      (N : ℝ) ^ 3 * ((I.h * r ^ 2 * u ^ 4) * (I.h * r' ^ 2 * u' ^ 4)) ≤ X) :
    ∃ D : Finset (Fin N),
      (D.card : ℝ) ≤ 256 * logScale N ^ 4 * (C * logScale N ^ m * (4096 * |X| + likelihoodScale N)) ∧
      ∀ i j k : Fin N, i ∉ D → j ∉ D → k ∉ D → i ≠ j → i ≠ k → j ≠ k →
        ‖(Z i).2‖ ≤ logScale N ^ 2 → ‖(Z j).2‖ ≤ logScale N ^ 2 → ‖(Z k).2‖ ≤ logScale N ^ 2 →
        I.pr E back (Z i) (Z j) ≤ I.h → I.pr E back (Z i) (Z k) ≤ d →
        ¬ bad (I.pr E back (Z i) (Z j)) (I.pu E back (Z i) (Z j)) (I.pr E back (Z i) (Z k)) (I.pu E back (Z i) (Z k)) := by
  classical
  have hN := hs.two_le
  have hL := prc_logScale_ge_one hN
  have hh := hs.h_pos
  have hLpos : 0 ≤ logScale N ^ m := pow_nonneg (by linarith) _
  have hp0 : 0 ≤ likelihoodScale N := by unfold likelihoodScale; positivity
  have hεpos : 0 < E.ε N := lt_of_lt_of_le (inv_pos.2 (by
      have : (2 : ℝ) ≤ N := by exact_mod_cast hN
      linarith)) hs.eps_lower
  let G : Fin N × Fin N × Fin N → Prop := fun t =>
    t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2 ∧ ‖(Z t.1).2‖ ≤ logScale N ^ 2 ∧
      ‖(Z t.2.1).2‖ ≤ logScale N ^ 2 ∧ ‖(Z t.2.2).2‖ ≤ logScale N ^ 2 ∧
      I.pr E back (Z t.1) (Z t.2.1) ≤ I.h ∧ I.pr E back (Z t.1) (Z t.2.2) ≤ d
  let Bd : Fin N × Fin N × Fin N → Prop := fun t =>
    G t ∧ bad (I.pr E back (Z t.1) (Z t.2.1)) (I.pu E back (Z t.1) (Z t.2.1))
      (I.pr E back (Z t.1) (Z t.2.2)) (I.pu E back (Z t.1) (Z t.2.2))
  let cell : Fin N × Fin N × Fin N → (ℕ × ℕ) × (ℕ × ℕ) := fun t =>
    ((prcIdx (E.ε N) (I.pr E back (Z t.1) (Z t.2.1)), prcIdx (E.ε N / I.h) (I.pu E back (Z t.1) (Z t.2.1))),
     (prcIdx (E.ε N) (I.pr E back (Z t.1) (Z t.2.2)), prcIdx (E.ε N / I.h) (I.pu E back (Z t.1) (Z t.2.2))))
  let Meets : Fin N × Fin N × Fin N → Finset (Fin N) → Prop := fun t O => t.1 ∈ O ∨ t.2.1 ∈ O ∨ t.2.2 ∈ O
  let B : ℝ := C * logScale N ^ m * (4096 * |X| + likelihoodScale N)
  have hB : 0 ≤ B := mul_nonneg (mul_nonneg hC hLpos) (add_nonneg (by positivity) hp0)
  have hmono : ∀ (t : Fin N × Fin N × Fin N) (O D : Finset (Fin N)), O ⊆ D → Meets t O → Meets t D := by
    intro t O D hOD hm
    rcases hm with h | h | h
    · exact Or.inl (hOD h)
    · exact Or.inr (Or.inl (hOD h))
    · exact Or.inr (Or.inr (hOD h))
  have hcell : ∀ t, Bd t → cell t ∈ (range (prcGrid N) ×ˢ range (prcGrid N)) ×ˢ
      (range (prcGrid N) ×ˢ range (prcGrid N)) := by
    intro t ht
    obtain ⟨⟨_, _, _, hz1, hz2, hz3, hpr1, hpr2⟩, _⟩ := ht
    obtain ⟨f1, f2, f3⟩ := prc_cell_pair_facts hs _ _ hz1 hz2 hpr1
    obtain ⟨g1, g2, g3⟩ := prc_cell_pair_facts hs _ _ hz1 hz3 (hpr2.trans hd)
    obtain ⟨k1, k2⟩ := prc_cell_idx hs f1 hpr1 f2 f3
    obtain ⟨k3, k4⟩ := prc_cell_idx hs g1 (hpr2.trans hd) g2 g3
    simp only [cell, Finset.mem_product, Finset.mem_range]
    exact ⟨⟨k1, k2⟩, ⟨k3, k4⟩⟩
  have hO : ∀ t, Bd t → ∃ O : Finset (Fin N), (O.card : ℝ) ≤ B ∧
      ∀ t', cell t' = cell t → G t' → Meets t' O := by
    intro t ht
    obtain ⟨⟨hij, hik, hjk, hz1, hz2, hz3, hpr1, hpr2⟩, hbt⟩ := ht
    obtain ⟨f1, f2, f3⟩ := prc_cell_pair_facts hs _ _ hz1 hz2 hpr1
    obtain ⟨g1, g2, g3⟩ := prc_cell_pair_facts hs _ _ hz1 hz3 (hpr2.trans hd)
    have hadm1 : PrcAdm E I I.h (I.pr E back (Z t.1) (Z t.2.1)) (I.pu E back (Z t.1) (Z t.2.1)) :=
      ⟨f1, hpr1, f2, f3⟩
    have hadm2 : PrcAdm E I d (I.pr E back (Z t.1) (Z t.2.2)) (I.pu E back (Z t.1) (Z t.2.2)) :=
      ⟨g1, hpr2, g2, g3⟩
    have hX := hbad _ _ _ _ hadm1 hadm2 hbt
    obtain ⟨U, hU⟩ : ∃ U : ℝ, U = min (2 * I.pu E back (Z t.1) (Z t.2.1)) (2 * logScale N ^ 2) := ⟨_, rfl⟩
    obtain ⟨R, hR⟩ : ∃ R : ℝ, R = min (2 * I.pr E back (Z t.1) (Z t.2.1)) (I.h * U) := ⟨_, rfl⟩
    obtain ⟨U', hU'⟩ : ∃ U : ℝ, U = min (2 * I.pu E back (Z t.1) (Z t.2.2)) (2 * logScale N ^ 2) := ⟨_, rfl⟩
    obtain ⟨R', hR'⟩ : ∃ R : ℝ, R = min (2 * I.pr E back (Z t.1) (Z t.2.2)) (I.h * U') := ⟨_, rfl⟩
    obtain ⟨hR1, hR2, hR3, hU3⟩ := prc_cell_RU hs f1 hpr1 f2 hU hR
    obtain ⟨hR1', hR2', hR3', hU3'⟩ := prc_cell_RU hs g1 (hpr2.trans hd) g2 hU' hR'
    obtain ⟨O, hOc, hOcov⟩ := hcov R U R' U' hR1 hR2 hR3 hU3 hR1' hR2' hR3' hU3'
    have hpr0 : 0 ≤ I.pr E back (Z t.1) (Z t.2.1) := le_trans hεpos.le f1
    have hpu0 : 0 ≤ I.pu E back (Z t.1) (Z t.2.1) := le_trans (div_nonneg hpr0 hh.le) f2
    have hpr0' : 0 ≤ I.pr E back (Z t.1) (Z t.2.2) := le_trans hεpos.le g1
    have hpu0' : 0 ≤ I.pu E back (Z t.1) (Z t.2.2) := le_trans (div_nonneg hpr0' hh.le) g2
    have hR0 : 0 ≤ R := by linarith
    have hR0' : 0 ≤ R' := by linarith
    have hU0 : 0 ≤ U := by rw [hU]; exact le_min (by linarith) (by positivity)
    have hU0' : 0 ≤ U' := by rw [hU']; exact le_min (by linarith) (by positivity)
    have hone := prc_cell_one_bound hh.le hR0 (by rw [hR]; exact min_le_left _ _) hU0
      (by rw [hU]; exact min_le_left _ _)
    have hone' := prc_cell_one_bound hh.le hR0' (by rw [hR']; exact min_le_left _ _) hU0'
      (by rw [hU']; exact min_le_left _ _)
    have hprod : (I.h * R ^ 2 * U ^ 4) * (I.h * R' ^ 2 * U' ^ 4) ≤
        4096 * ((I.h * I.pr E back (Z t.1) (Z t.2.1) ^ 2 * I.pu E back (Z t.1) (Z t.2.1) ^ 4) *
          (I.h * I.pr E back (Z t.1) (Z t.2.2) ^ 2 * I.pu E back (Z t.1) (Z t.2.2) ^ 4)) := by
      have h1 := mul_le_mul hone hone' (mul_nonneg (mul_nonneg hh.le (sq_nonneg R')) (by positivity))
        (mul_nonneg (by positivity) (by positivity))
      calc (I.h * R ^ 2 * U ^ 4) * (I.h * R' ^ 2 * U' ^ 4)
          ≤ (64 * (I.h * I.pr E back (Z t.1) (Z t.2.1) ^ 2 * I.pu E back (Z t.1) (Z t.2.1) ^ 4)) *
            (64 * (I.h * I.pr E back (Z t.1) (Z t.2.2) ^ 2 * I.pu E back (Z t.1) (Z t.2.2) ^ 4)) := h1
        _ = 4096 * ((I.h * I.pr E back (Z t.1) (Z t.2.1) ^ 2 * I.pu E back (Z t.1) (Z t.2.1) ^ 4) *
          (I.h * I.pr E back (Z t.1) (Z t.2.2) ^ 2 * I.pu E back (Z t.1) (Z t.2.2) ^ 4)) := by ring
    have hN3 : (0 : ℝ) ≤ (N : ℝ) ^ 3 := by positivity
    have hXX : (N : ℝ) ^ 3 * ((I.h * R ^ 2 * U ^ 4) * (I.h * R' ^ 2 * U' ^ 4)) ≤ 4096 * |X| := by
      calc (N : ℝ) ^ 3 * ((I.h * R ^ 2 * U ^ 4) * (I.h * R' ^ 2 * U' ^ 4))
          ≤ (N : ℝ) ^ 3 * (4096 * ((I.h * I.pr E back (Z t.1) (Z t.2.1) ^ 2 * I.pu E back (Z t.1) (Z t.2.1) ^ 4) *
          (I.h * I.pr E back (Z t.1) (Z t.2.2) ^ 2 * I.pu E back (Z t.1) (Z t.2.2) ^ 4))) :=
            mul_le_mul_of_nonneg_left hprod hN3
        _ = 4096 * ((N : ℝ) ^ 3 * ((I.h * I.pr E back (Z t.1) (Z t.2.1) ^ 2 * I.pu E back (Z t.1) (Z t.2.1) ^ 4) *
          (I.h * I.pr E back (Z t.1) (Z t.2.2) ^ 2 * I.pu E back (Z t.1) (Z t.2.2) ^ 4))) := by ring
        _ ≤ 4096 * X := mul_le_mul_of_nonneg_left hX (by norm_num)
        _ ≤ 4096 * |X| := mul_le_mul_of_nonneg_left (le_abs_self X) (by norm_num)
    refine ⟨O, ?_, ?_⟩
    · have hC' : 0 ≤ C * logScale N ^ m := mul_nonneg hC hLpos
      calc (O.card : ℝ) ≤ C * logScale N ^ m * ((N : ℝ) ^ 3 * ((I.h * R ^ 2 * U ^ 4) * (I.h * R' ^ 2 * U' ^ 4))
            + likelihoodScale N) := hOc
        _ ≤ C * logScale N ^ m * (4096 * |X| + likelihoodScale N) := by
          apply mul_le_mul_of_nonneg_left _ hC'
          linarith
    · intro t' hceq hG'
      obtain ⟨hij', hik', hjk', hz1', hz2', hz3', hpr1', hpr2'⟩ := hG'
      simp only [cell, Prod.mk.injEq] at hceq
      obtain ⟨⟨e1, e2⟩, e3, e4⟩ := hceq
      obtain ⟨g1', g2', g3'⟩ := prc_cell_pair_facts hs _ _ hz1' hz2' hpr1'
      obtain ⟨g1'', g2'', g3''⟩ := prc_cell_pair_facts hs _ _ hz1' hz3' (hpr2'.trans hd)
      have hεu : 0 < E.ε N / I.h := div_pos hεpos hh
      have hεh1' : E.ε N / I.h ≤ I.pr E back (Z t'.1) (Z t'.2.1) / I.h := by gcongr
      have hεh1 : E.ε N / I.h ≤ I.pr E back (Z t.1) (Z t.2.1) / I.h := by gcongr
      have hεh2' : E.ε N / I.h ≤ I.pr E back (Z t'.1) (Z t'.2.2) / I.h := by gcongr
      have hεh2 : E.ε N / I.h ≤ I.pr E back (Z t.1) (Z t.2.2) / I.h := by gcongr
      have hb1 := prc_cell_bounds hεpos g1' f1 e1
      have hb2 := prc_cell_bounds hεu (le_trans hεh1' g2') (le_trans hεh1 f2) e2
      have hb3 := prc_cell_bounds hεpos g1'' g1 e3
      have hb4 := prc_cell_bounds hεu (le_trans hεh2' g2'') (le_trans hεh2 g2) e4
      have hpu1U : I.pu E back (Z t'.1) (Z t'.2.1) ≤ U := by
        rw [hU]; exact le_min hb2.1 g3'
      have hpr1R : I.pr E back (Z t'.1) (Z t'.2.1) ≤ R := by
        rw [hR]
        apply le_min hb1.1
        exact le_trans (prc_cell_pr_le_pu I E back (Z t'.1) (Z t'.2.1) hh)
          (mul_le_mul_of_nonneg_left hpu1U hh.le)
      have hpu2U : I.pu E back (Z t'.1) (Z t'.2.2) ≤ U' := by
        rw [hU']; exact le_min hb4.1 g3''
      have hpr2R : I.pr E back (Z t'.1) (Z t'.2.2) ≤ R' := by
        rw [hR']
        apply le_min hb3.1
        exact le_trans (prc_cell_pr_le_pu I E back (Z t'.1) (Z t'.2.2) hh)
          (mul_le_mul_of_nonneg_left hpu2U hh.le)
      show t'.1 ∈ O ∨ t'.2.1 ∈ O ∨ t'.2.2 ∈ O
      exact hOcov t'.1 t'.2.1 t'.2.2 hij' hik' hjk' hz1' hz2' hz3' hpr1R hpu1U hpr2R hpu2U
  obtain ⟨D, hD, hcov'⟩ := prc_cell_removal Bd G cell Meets
    ((range (prcGrid N) ×ˢ range (prcGrid N)) ×ˢ (range (prcGrid N) ×ˢ range (prcGrid N))) B hB
    hmono hcell hO
  refine ⟨D, ?_, ?_⟩
  · rw [Finset.card_product, Finset.card_product, Finset.card_range] at hD
    have hn4 := prc_grid_le hL
    have hn0 : (0 : ℝ) ≤ prcGrid N := Nat.cast_nonneg _
    have hnn : (((prcGrid N * prcGrid N) * (prcGrid N * prcGrid N) : ℕ) : ℝ) ≤ 256 * logScale N ^ 4 := by
      push_cast
      have h2 : (prcGrid N : ℝ) * prcGrid N ≤ (4 * logScale N) * (4 * logScale N) :=
        mul_le_mul hn4 hn4 hn0 (by linarith)
      have h3 : ((prcGrid N : ℝ) * prcGrid N) * ((prcGrid N : ℝ) * prcGrid N) ≤
          ((4 * logScale N) * (4 * logScale N)) * ((4 * logScale N) * (4 * logScale N)) :=
        mul_le_mul h2 h2 (by positivity) (by nlinarith)
      nlinarith
    calc (D.card : ℝ) ≤ (((prcGrid N * prcGrid N) * (prcGrid N * prcGrid N) : ℕ) : ℝ) * B := hD
      _ ≤ 256 * logScale N ^ 4 * B := mul_le_mul_of_nonneg_right hnn hB
      _ = 256 * logScale N ^ 4 * (C * logScale N ^ m * (4096 * |X| + likelihoodScale N)) := rfl
  · intro i j k hi hj hk hij hik hjk hz1 hz2 hz3 hpr1 hpr2 hbadt
    have hG : G (i, j, k) := ⟨hij, hik, hjk, hz1, hz2, hz3, hpr1, hpr2⟩
    have hm := hcov' (i, j, k) hG ⟨hG, hbadt⟩
    rcases hm with h | h | h
    · exact hi h
    · exact hj h
    · exact hk h

end ChaosF.Proofs
