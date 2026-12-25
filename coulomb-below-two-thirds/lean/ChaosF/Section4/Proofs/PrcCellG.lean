module

public import ChaosF.Section4.Proofs.PrcCellF

/-! # Part F, Section 4: the sum of the triple prices, assembly (`S:prices`)

Proof of the triple sum of `prc_cell_sum_triples`: the triples are fibred over the cells of pairs
`(i,j)`, `(i,k)` (at most `(16L²)²` cells), and each fibre is bounded by `prc_cell_triple_cell_bound`. -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory Set Classical
open ChaosF
open Finset

variable {N : ℕ} {E : Env} {I : Step N} {back : Bool} {Z : Config N} {C : ℝ} {m : ℕ}

theorem prc_cell_sum_triples_proof (hs : PrcCellScales E I) (hC : 0 ≤ C) (hcov : PrcTripleAt E I back Z C m)
    (hdp : dPlus I.h N ≤ I.h) (d : ℝ) (hd : d ≤ dPlus I.h N) (S : Finset (Fin N)) (Λ B : ℝ) (hΛ : 0 ≤ Λ) (hB : 0 ≤ B)
    (hsp : ∀ i ∈ S, ‖(Z i).2‖ ≤ logScale N ^ 2)
    (hdeg : ∀ i ∈ S, (((S.erase i).filter fun j => I.near E back (Z i) (Z j)).card : ℝ) ≤ Λ)
    (hX : ∀ r u r' u', PrcAdm E I I.h r u → PrcAdm E I d r' u' →
      I.h * (charge N / (r * u)) * (charge N / (r' * u')) / r *
        ((N : ℝ) ^ 3 * ((I.h * r ^ 2 * u ^ 4) * (I.h * r' ^ 2 * u' ^ 4))) ≤ B)
    (hp : ∀ i ∈ S, ∀ j ∈ S, ∀ k ∈ S, i ≠ j → i ≠ k → j ≠ k → I.near E back (Z i) (Z j) →
      I.pr E back (Z i) (Z k) ≤ d →
      I.h * I.pb E back (Z i) (Z j) * I.pb E back (Z i) (Z k) / I.pr E back (Z i) (Z j) * likelihoodScale N ≤ B) :
    ∑ i ∈ S, ∑ j ∈ (S.erase i).filter (fun j => I.near E back (Z i) (Z j)),
        ∑ k ∈ ((S.erase i).erase j).filter (fun k => I.pr E back (Z i) (Z k) ≤ d),
          I.h * I.pb E back (Z i) (Z j) * I.pb E back (Z i) (Z k) / I.pr E back (Z i) (Z j)
      ≤ 10 ^ 9 * C * Λ ^ 2 * logScale N ^ (m + 4) * B := by
  classical
  have hN := hs.two_le
  have hL := prc_logScale_ge_one hN
  have hLpos : 0 ≤ logScale N ^ m := pow_nonneg (by linarith) _
  have hCL : 0 ≤ C * logScale N ^ m := mul_nonneg hC hLpos
  have hK : 0 ≤ 393312 * Λ ^ 2 * (C * logScale N ^ m * B) :=
    mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg Λ)) (mul_nonneg hCL hB)
  have hdI : d ≤ I.h := hd.trans hdp
  have hsum : ∑ i ∈ S, ∑ j ∈ (S.erase i).filter (fun j => I.near E back (Z i) (Z j)),
      ∑ k ∈ ((S.erase i).erase j).filter (fun k => I.pr E back (Z i) (Z k) ≤ d),
        I.h * I.pb E back (Z i) (Z j) * I.pb E back (Z i) (Z k) / I.pr E back (Z i) (Z j) =
      ∑ y ∈ prcTripT E I back Z S d, I.h * I.pb E back (Z y.1.1) (Z y.1.2) * I.pb E back (Z y.1.1) (Z y.2) /
        I.pr E back (Z y.1.1) (Z y.1.2) := by
    unfold prcTripT prcPairT
    rw [Finset.sum_sigma', Finset.sum_sigma']
  have hmaps : ∀ y ∈ prcTripT E I back Z S d, prcTripCell E I back Z y ∈
      (range (prcGrid N) ×ˢ range (prcGrid N)) ×ˢ (range (prcGrid N) ×ˢ range (prcGrid N)) := by
    intro y hy
    obtain ⟨i1, j1, _, nr1, k1, _, _, pr1⟩ := prc_triple_mem S d y hy
    have hpr1h : I.pr E back (Z y.1.1) (Z y.1.2) ≤ I.h := nr1.trans hdp
    have hpr2h : I.pr E back (Z y.1.1) (Z y.2) ≤ I.h := pr1.trans hdI
    obtain ⟨f1, f2, f3⟩ := prc_cell_pair_facts hs (Z y.1.1) (Z y.1.2) (hsp _ i1) (hsp _ j1) hpr1h
    obtain ⟨g1, g2, g3⟩ := prc_cell_pair_facts hs (Z y.1.1) (Z y.2) (hsp _ i1) (hsp _ k1) hpr2h
    obtain ⟨h1, h2⟩ := prc_cell_idx hs f1 hpr1h f2 f3
    obtain ⟨h3, h4⟩ := prc_cell_idx hs g1 hpr2h g2 g3
    simp only [prcTripCell, prcPairCell, Finset.mem_product, Finset.mem_range]
    exact ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
  rw [hsum, ← Finset.sum_fiberwise_of_maps_to hmaps]
  calc ∑ c ∈ (range (prcGrid N) ×ˢ range (prcGrid N)) ×ˢ (range (prcGrid N) ×ˢ range (prcGrid N)),
        ∑ y ∈ (prcTripT E I back Z S d).filter (fun y => prcTripCell E I back Z y = c),
          I.h * I.pb E back (Z y.1.1) (Z y.1.2) * I.pb E back (Z y.1.1) (Z y.2) / I.pr E back (Z y.1.1) (Z y.1.2)
      ≤ ∑ _c ∈ (range (prcGrid N) ×ˢ range (prcGrid N)) ×ˢ (range (prcGrid N) ×ˢ range (prcGrid N)),
          393312 * Λ ^ 2 * (C * logScale N ^ m * B) :=
        Finset.sum_le_sum fun c _ => prc_cell_triple_cell_bound hs hC hcov d hdI hd hdp S Λ B hΛ hB hsp hdeg
          hX hp c
    _ = ((prcGrid N * prcGrid N * (prcGrid N * prcGrid N) : ℕ) : ℝ) * (393312 * Λ ^ 2 * (C * logScale N ^ m * B)) := by
        rw [Finset.sum_const, nsmul_eq_mul, Finset.card_product, Finset.card_product, Finset.card_range]
    _ ≤ 256 * logScale N ^ 4 * (393312 * Λ ^ 2 * (C * logScale N ^ m * B)) := by
        apply mul_le_mul_of_nonneg_right _ hK
        have hn4 := prc_grid_le hL
        have hn0 : (0 : ℝ) ≤ prcGrid N := Nat.cast_nonneg _
        have h2 : (prcGrid N : ℝ) * prcGrid N ≤ (4 * logScale N) * (4 * logScale N) :=
          mul_le_mul hn4 hn4 hn0 (by linarith)
        have h3 : ((prcGrid N : ℝ) * prcGrid N) * ((prcGrid N : ℝ) * prcGrid N) ≤
            ((4 * logScale N) * (4 * logScale N)) * ((4 * logScale N) * (4 * logScale N)) :=
          mul_le_mul h2 h2 (by positivity) (by nlinarith)
        push_cast
        nlinarith
    _ = 100687872 * C * Λ ^ 2 * logScale N ^ (m + 4) * B := by
        rw [pow_add]; ring
    _ ≤ 10 ^ 9 * C * Λ ^ 2 * logScale N ^ (m + 4) * B := by
        have hP : 0 ≤ C * Λ ^ 2 * logScale N ^ (m + 4) * B := by
          have : 0 ≤ logScale N ^ (m + 4) := pow_nonneg (by linarith) _
          exact mul_nonneg (mul_nonneg (mul_nonneg hC (sq_nonneg Λ)) this) hB
        nlinarith

end ChaosF.Proofs
