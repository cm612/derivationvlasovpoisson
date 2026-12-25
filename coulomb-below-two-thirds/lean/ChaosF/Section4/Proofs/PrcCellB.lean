module

public import ChaosF.Section4.Proofs.PrcCellA

/-! # Part F, Section 4: removal of the bad pairs by the dyadic cells (`S:prices`)

Proof of `prc_cell_pairs_bad`: a cell which contains a bad pair is covered by one set `O` of
`PrcPairAt` at the admissible values `(R,U)` built from the representative of the cell. -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory Set Classical
open ChaosF
open Finset

variable {N : ℕ} {E : Env} {I : Step N} {back : Bool} {Z : Config N} {C : ℝ} {m : ℕ}

/-- The facts of a slow pair with `pr ≤ h`: `ε ≤ pr`, `pr/h ≤ pu`, `pu ≤ 2L²`. -/
lemma prc_cell_pair_facts (hs : PrcCellScales E I) (z z' : Phase)
    (hz : ‖z.2‖ ≤ logScale N ^ 2) (hz' : ‖z'.2‖ ≤ logScale N ^ 2) (hpr : I.pr E back z z' ≤ I.h) :
    E.ε N ≤ I.pr E back z z' ∧ I.pr E back z z' / I.h ≤ I.pu E back z z' ∧
      I.pu E back z z' ≤ 2 * logScale N ^ 2 := by
  refine ⟨prc_cell_pr_ge_eps I E back z z' hs.order, ?_,
    prc_cell_pu_le E I back z z' (prc_logScale_ge_one hs.two_le) hs.h_pos hpr hz hz'⟩
  unfold Step.pu
  exact le_max_right _ _

/-- The scale bound of a cell: `N²hR²U⁴ ≤ 64 N²hr₀²u₀⁴` for `R ≤ 2r₀`, `U ≤ 2u₀`. -/
lemma prc_cell_scale_bound {h R U r₀ u₀ : ℝ} (hh : 0 ≤ h) (hR0 : 0 ≤ R) (hRle : R ≤ 2 * r₀)
    (hU0 : 0 ≤ U) (hUle : U ≤ 2 * u₀) (hr₀ : 0 ≤ r₀) (hu₀ : 0 ≤ u₀) (N : ℕ) :
    (N : ℝ) ^ 2 * (h * R ^ 2 * U ^ 4) ≤ 64 * ((N : ℝ) ^ 2 * (h * r₀ ^ 2 * u₀ ^ 4)) := by
  have h1 : R ^ 2 ≤ (2 * r₀) ^ 2 := by gcongr
  have h2 : U ^ 4 ≤ (2 * u₀) ^ 4 := by gcongr
  have h3 : (N : ℝ) ^ 2 * (h * R ^ 2 * U ^ 4) ≤ (N : ℝ) ^ 2 * (h * (2 * r₀) ^ 2 * (2 * u₀) ^ 4) := by
    have h4 : h * R ^ 2 * U ^ 4 ≤ h * (2 * r₀) ^ 2 * (2 * u₀) ^ 4 := by
      have h5 : R ^ 2 * U ^ 4 ≤ (2 * r₀) ^ 2 * (2 * u₀) ^ 4 :=
        mul_le_mul h1 h2 (by positivity) (by positivity)
      have h6 : h * R ^ 2 * U ^ 4 = h * (R ^ 2 * U ^ 4) := by ring
      have h7 : h * (2 * r₀) ^ 2 * (2 * u₀) ^ 4 = h * ((2 * r₀) ^ 2 * (2 * u₀) ^ 4) := by ring
      rw [h6, h7]
      exact mul_le_mul_of_nonneg_left h5 hh
    exact mul_le_mul_of_nonneg_left h4 (by positivity)
  have h8 : (N : ℝ) ^ 2 * (h * (2 * r₀) ^ 2 * (2 * u₀) ^ 4) = 64 * ((N : ℝ) ^ 2 * (h * r₀ ^ 2 * u₀ ^ 4)) := by
    ring
  linarith

theorem prc_cell_pairs_bad_proof (hs : PrcCellScales E I) (hC : 0 ≤ C) (hcov : PrcPairAt E I back Z C m)
    (bad : ℝ → ℝ → Prop) (X : ℝ)
    (hbad : ∀ r u, PrcAdm E I I.h r u → bad r u → (N : ℝ) ^ 2 * (I.h * r ^ 2 * u ^ 4) ≤ X) :
    ∃ D : Finset (Fin N),
      (D.card : ℝ) ≤ 16 * logScale N ^ 2 * (C * logScale N ^ m * (64 * |X| + likelihoodScale N)) ∧
      ∀ i j : Fin N, i ∉ D → j ∉ D → i ≠ j → ‖(Z i).2‖ ≤ logScale N ^ 2 → ‖(Z j).2‖ ≤ logScale N ^ 2 →
        I.pr E back (Z i) (Z j) ≤ I.h → ¬ bad (I.pr E back (Z i) (Z j)) (I.pu E back (Z i) (Z j)) := by
  classical
  have hN := hs.two_le
  have hL := prc_logScale_ge_one hN
  have hh := hs.h_pos
  have hLpos : 0 ≤ logScale N ^ m := pow_nonneg (by linarith) _
  have hp0 : 0 ≤ likelihoodScale N := by unfold likelihoodScale; positivity
  let G : Fin N × Fin N → Prop := fun t => t.1 ≠ t.2 ∧ ‖(Z t.1).2‖ ≤ logScale N ^ 2 ∧
    ‖(Z t.2).2‖ ≤ logScale N ^ 2 ∧ I.pr E back (Z t.1) (Z t.2) ≤ I.h
  let Bd : Fin N × Fin N → Prop := fun t =>
    G t ∧ bad (I.pr E back (Z t.1) (Z t.2)) (I.pu E back (Z t.1) (Z t.2))
  let cell : Fin N × Fin N → ℕ × ℕ := fun t =>
    (prcIdx (E.ε N) (I.pr E back (Z t.1) (Z t.2)), prcIdx (E.ε N / I.h) (I.pu E back (Z t.1) (Z t.2)))
  let Meets : Fin N × Fin N → Finset (Fin N) → Prop := fun t O => t.1 ∈ O ∨ t.2 ∈ O
  let B : ℝ := C * logScale N ^ m * (64 * |X| + likelihoodScale N)
  have hB : 0 ≤ B := mul_nonneg (mul_nonneg hC hLpos) (add_nonneg (by positivity) hp0)
  have hmono : ∀ (t : Fin N × Fin N) (O D : Finset (Fin N)), O ⊆ D → Meets t O → Meets t D := by
    intro t O D hOD hm
    rcases hm with h | h
    · exact Or.inl (hOD h)
    · exact Or.inr (hOD h)
  have hcell : ∀ t, Bd t → cell t ∈ range (prcGrid N) ×ˢ range (prcGrid N) := by
    intro t ht
    obtain ⟨⟨hne, hz1, hz2, hpr⟩, _⟩ := ht
    obtain ⟨f1, f2, f3⟩ := prc_cell_pair_facts hs _ _ hz1 hz2 hpr
    obtain ⟨g1, g2⟩ := prc_cell_idx hs f1 hpr f2 f3
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
    exact ⟨g1, g2⟩
  have hO : ∀ t, Bd t → ∃ O : Finset (Fin N), (O.card : ℝ) ≤ B ∧
      ∀ t', cell t' = cell t → G t' → Meets t' O := by
    intro t ht
    obtain ⟨⟨hne, hz1, hz2, hpr⟩, hbt⟩ := ht
    obtain ⟨f1, f2, f3⟩ := prc_cell_pair_facts hs _ _ hz1 hz2 hpr
    have hadm : PrcAdm E I I.h (I.pr E back (Z t.1) (Z t.2)) (I.pu E back (Z t.1) (Z t.2)) :=
      ⟨f1, hpr, f2, f3⟩
    have hX := hbad _ _ hadm hbt
    obtain ⟨U, hU⟩ : ∃ U : ℝ, U = min (2 * I.pu E back (Z t.1) (Z t.2)) (2 * logScale N ^ 2) := ⟨_, rfl⟩
    obtain ⟨R, hR⟩ : ∃ R : ℝ, R = min (2 * I.pr E back (Z t.1) (Z t.2)) (I.h * U) := ⟨_, rfl⟩
    obtain ⟨hR1, hR2, hR3, hU3⟩ := prc_cell_RU hs f1 hpr f2 hU hR
    obtain ⟨O, hOc, hOcov⟩ := hcov R U hR1 hR2 hR3 hU3
    have hεpos : 0 < E.ε N := lt_of_lt_of_le (inv_pos.2 (by
      have : (2 : ℝ) ≤ N := by exact_mod_cast hN
      linarith)) hs.eps_lower
    have hR0 : 0 ≤ R := by linarith
    have hpr0 : 0 ≤ I.pr E back (Z t.1) (Z t.2) := le_trans hεpos.le f1
    have hpu0 : 0 ≤ I.pu E back (Z t.1) (Z t.2) := le_trans (div_nonneg hpr0 hh.le) f2
    have hU0 : 0 ≤ U := by rw [hU]; exact le_min (by linarith) (by positivity)
    have hscale := prc_cell_scale_bound hh.le hR0 (by rw [hR]; exact min_le_left _ _) hU0
      (by rw [hU]; exact min_le_left _ _) hpr0 hpu0 N
    have hXX : (N : ℝ) ^ 2 * (I.h * R ^ 2 * U ^ 4) ≤ 64 * |X| := by
      have := le_abs_self X
      linarith
    refine ⟨O, ?_, ?_⟩
    · calc (O.card : ℝ) ≤ C * logScale N ^ m * ((N : ℝ) ^ 2 * (I.h * R ^ 2 * U ^ 4) + likelihoodScale N) := hOc
        _ ≤ C * logScale N ^ m * (64 * |X| + likelihoodScale N) := by
          apply mul_le_mul_of_nonneg_left _ (mul_nonneg hC (pow_nonneg (by linarith) _))
          linarith
    · intro t' hceq hG'
      obtain ⟨hne', hz1', hz2', hpr'⟩ := hG'
      simp only [cell, Prod.mk.injEq] at hceq
      obtain ⟨g1, g2, g3⟩ := prc_cell_pair_facts hs _ _ hz1' hz2' hpr'
      have hb1 := prc_cell_bounds hεpos g1 f1 hceq.1
      have hεu : 0 < E.ε N / I.h := div_pos hεpos hh
      have hεh' : E.ε N / I.h ≤ I.pr E back (Z t'.1) (Z t'.2) / I.h := by gcongr
      have hεh : E.ε N / I.h ≤ I.pr E back (Z t.1) (Z t.2) / I.h := by gcongr
      have hb2 := prc_cell_bounds hεu (le_trans hεh' g2) (le_trans hεh f2) hceq.2
      have hpu'U : I.pu E back (Z t'.1) (Z t'.2) ≤ U := by
        rw [hU]; exact le_min hb2.1 g3
      have hpr'R : I.pr E back (Z t'.1) (Z t'.2) ≤ R := by
        rw [hR]
        apply le_min hb1.1
        exact le_trans (prc_cell_pr_le_pu I E back (Z t'.1) (Z t'.2) hh)
          (mul_le_mul_of_nonneg_left hpu'U hh.le)
      show t'.1 ∈ O ∨ t'.2 ∈ O
      exact hOcov t'.1 t'.2 hne' hz1' hz2' hpr'R hpu'U
  obtain ⟨D, hD, hcov'⟩ := prc_cell_removal Bd G cell Meets (range (prcGrid N) ×ˢ range (prcGrid N)) B hB
    hmono hcell hO
  refine ⟨D, ?_, ?_⟩
  · rw [prc_grid_card] at hD
    have hn4 := prc_grid_le hL
    have hn0 : (0 : ℝ) ≤ prcGrid N := Nat.cast_nonneg _
    have hnn : ((prcGrid N * prcGrid N : ℕ) : ℝ) ≤ 16 * logScale N ^ 2 := by
      push_cast
      nlinarith
    calc (D.card : ℝ) ≤ ((prcGrid N * prcGrid N : ℕ) : ℝ) * B := hD
      _ ≤ 16 * logScale N ^ 2 * B := mul_le_mul_of_nonneg_right hnn hB
      _ = 16 * logScale N ^ 2 * (C * logScale N ^ m * (64 * |X| + likelihoodScale N)) := rfl
  · intro i j hi hj hne hz1 hz2 hpr hbadij
    have hG : G (i, j) := ⟨hne, hz1, hz2, hpr⟩
    have hm := hcov' (i, j) hG ⟨hG, hbadij⟩
    rcases hm with h | h
    · exact hi h
    · exact hj h

end ChaosF.Proofs
