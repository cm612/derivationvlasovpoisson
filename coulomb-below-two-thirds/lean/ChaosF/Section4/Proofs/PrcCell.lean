module

public import ChaosF.Section4.Proofs.PrcCovers
public import ChaosF.Section4.Proofs.PrcNum
public import ChaosF.Section4.Proofs.PrcInnerA
public import ChaosF.Section4.Proofs.PrcInnerB
public import ChaosF.Section4.Proofs.PrcCellG

/-! # Part F, Section 4: the dyadic cells of the prices (`S:prices`), common to all steps

A pair of labels has the cell `(prcIdx ε r, prcIdx (ε/h) u)`; two pairs of the same cell have `r`, `u` equal up to a
factor `2`.  For a cell which is realised by a pair `(r₀,u₀)` the covering property is used at
`U = min (2u₀) (2L²)`, `R = min (2r₀) (h U)`, so that no corner of the cell is needed.  There are at most `16 L²` cells
of pairs and `256 L⁴` cells of triples. -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory Set Classical
open ChaosF

variable {N : ℕ} {E : Env} {I : Step N} {back : Bool} {Z : Config N} {C : ℝ} {m : ℕ}

/-- **Removal of the bad pairs.** -/
theorem prc_cell_pairs_bad (hs : PrcCellScales E I) (hC : 0 ≤ C) (hcov : PrcPairAt E I back Z C m)
    (bad : ℝ → ℝ → Prop) (X : ℝ)
    (hbad : ∀ r u, PrcAdm E I I.h r u → bad r u → (N : ℝ) ^ 2 * (I.h * r ^ 2 * u ^ 4) ≤ X) :
    ∃ D : Finset (Fin N),
      (D.card : ℝ) ≤ 16 * logScale N ^ 2 * (C * logScale N ^ m * (64 * |X| + likelihoodScale N)) ∧
      ∀ i j : Fin N, i ∉ D → j ∉ D → i ≠ j → ‖(Z i).2‖ ≤ logScale N ^ 2 → ‖(Z j).2‖ ≤ logScale N ^ 2 →
        I.pr E back (Z i) (Z j) ≤ I.h → ¬ bad (I.pr E back (Z i) (Z j)) (I.pu E back (Z i) (Z j)) := by
  exact prc_cell_pairs_bad_proof hs hC hcov bad X hbad

/-- **Removal of the bad triples.** -/
theorem prc_cell_triples_bad (hs : PrcCellScales E I) (hC : 0 ≤ C) (hcov : PrcTripleAt E I back Z C m)
    (d : ℝ) (hd : d ≤ I.h) (bad : ℝ → ℝ → ℝ → ℝ → Prop) (X : ℝ)
    (hbad : ∀ r u r' u', PrcAdm E I I.h r u → PrcAdm E I d r' u' → bad r u r' u' →
      (N : ℝ) ^ 3 * ((I.h * r ^ 2 * u ^ 4) * (I.h * r' ^ 2 * u' ^ 4)) ≤ X) :
    ∃ D : Finset (Fin N),
      (D.card : ℝ) ≤ 256 * logScale N ^ 4 * (C * logScale N ^ m * (4096 * |X| + likelihoodScale N)) ∧
      ∀ i j k : Fin N, i ∉ D → j ∉ D → k ∉ D → i ≠ j → i ≠ k → j ≠ k →
        ‖(Z i).2‖ ≤ logScale N ^ 2 → ‖(Z j).2‖ ≤ logScale N ^ 2 → ‖(Z k).2‖ ≤ logScale N ^ 2 →
        I.pr E back (Z i) (Z j) ≤ I.h → I.pr E back (Z i) (Z k) ≤ d →
        ¬ bad (I.pr E back (Z i) (Z j)) (I.pu E back (Z i) (Z j)) (I.pr E back (Z i) (Z k)) (I.pu E back (Z i) (Z k)) := by
  exact prc_cell_triples_bad_proof hs hC hcov d hd bad X hbad

/-- **Sum of the pair prices.** -/
theorem prc_cell_sum_pairs (hs : PrcCellScales E I) (hC : 0 ≤ C) (hcov : PrcPairAt E I back Z C m)
    (hdp : dPlus I.h N ≤ I.h) (S : Finset (Fin N)) (Λ B : ℝ) (hΛ : 0 ≤ Λ) (hB : 0 ≤ B)
    (hsp : ∀ i ∈ S, ‖(Z i).2‖ ≤ logScale N ^ 2)
    (hdeg : ∀ i ∈ S, (((S.erase i).filter fun j => I.near E back (Z i) (Z j)).card : ℝ) ≤ Λ)
    (hX : ∀ r u, PrcAdm E I I.h r u → (charge N / (r * u)) ^ 2 / u * ((N : ℝ) ^ 2 * (I.h * r ^ 2 * u ^ 4)) ≤ B)
    (hp : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → I.near E back (Z i) (Z j) →
      I.pb E back (Z i) (Z j) ^ 2 / I.pu E back (Z i) (Z j) * likelihoodScale N ≤ B) :
    ∑ i ∈ S, ∑ j ∈ (S.erase i).filter (fun j => I.near E back (Z i) (Z j)),
        I.pb E back (Z i) (Z j) ^ 2 / I.pu E back (Z i) (Z j)
      ≤ 10 ^ 6 * C * Λ * logScale N ^ (m + 2) * B := by
  exact prc_cell_sum_pairs_proof hs hC hcov hdp S Λ B hΛ hB hsp hdeg hX hp

/-- **Sum of the triple prices**, over the third labels at distance `≤ d ≤ d₊`. -/
theorem prc_cell_sum_triples (hs : PrcCellScales E I) (hC : 0 ≤ C) (hcov : PrcTripleAt E I back Z C m)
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
  exact prc_cell_sum_triples_proof hs hC hcov hdp d hd S Λ B hΛ hB hsp hdeg hX hp

end ChaosF.Proofs
