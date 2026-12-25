module

public import ChaosF.Section4.Proofs.PrcCellC

/-! # Part F, Section 4: the pair sum by dyadic cells (`S:prices`)

The pairs `(i,j)` of a list `S` with `near i j`, indexed as sigma pairs; the cell of a pair is the cell
of `(pr, pu)`.  In one cell the price `pb²/pu` varies by a factor `≤ 32`, and the pairs of the cell
meet one covering set `O` whose size is controlled by the bad-pair price `B`. -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory Set Classical
open ChaosF
open Finset

/-- The relation `pr` is symmetric (copied from `PrcInner`). -/
lemma prc_cell_pr_symm {N : ℕ} (I : Step N) (E : Env) (back : Bool) (z z' : Phase) :
    I.pr E back z z' = I.pr E back z' z := by
  have hfun : (fun u => max (E.ε N) ‖(I.path E back u z).1 - (I.path E back u z').1‖) =
      (fun u => max (E.ε N) ‖(I.path E back u z').1 - (I.path E back u z).1‖) := by
    funext u
    rw [norm_sub_rev]
  unfold Step.pr
  rw [hfun]

lemma prc_cell_near_symm {N : ℕ} (I : Step N) (E : Env) (back : Bool) (z z' : Phase)
    (h : I.near E back z z') : I.near E back z' z := by
  unfold Step.near at *
  rw [prc_cell_pr_symm] at h
  exact h

/-- The cell `(pr,pu)`-factor of a pair in one cell: `r₀ ≤ 2r`, `u₀ ≤ 2u` give `(q/(ru))²/u ≤ 32 (q/(r₀u₀))²/u₀`. -/
lemma prc_cell_w2 {q r u r₀ u₀ : ℝ} (hr : 0 < r) (hu : 0 < u) (hr₀ : 0 < r₀) (hu₀ : 0 < u₀)
    (h1 : r₀ ≤ 2 * r) (h2 : u₀ ≤ 2 * u) : (q / (r * u)) ^ 2 / u ≤ 32 * ((q / (r₀ * u₀)) ^ 2 / u₀) := by
  have e1 : (q / (r * u)) ^ 2 / u = q ^ 2 / (r ^ 2 * u ^ 3) := by
    field_simp <;> ring
  have e2 : (q / (r₀ * u₀)) ^ 2 / u₀ = q ^ 2 / (r₀ ^ 2 * u₀ ^ 3) := by
    field_simp <;> ring
  rw [e1, e2]
  have hpos1 : 0 < r₀ ^ 2 * u₀ ^ 3 := by positivity
  have hpos2 : 0 < r ^ 2 * u ^ 3 := by positivity
  have hle : r₀ ^ 2 * u₀ ^ 3 ≤ 32 * (r ^ 2 * u ^ 3) := by
    have a1 : r₀ ^ 2 ≤ (2 * r) ^ 2 := by gcongr
    have a2 : u₀ ^ 3 ≤ (2 * u) ^ 3 := by gcongr
    calc r₀ ^ 2 * u₀ ^ 3 ≤ (2 * r) ^ 2 * (2 * u) ^ 3 := mul_le_mul a1 a2 (by positivity) (by positivity)
      _ = 32 * (r ^ 2 * u ^ 3) := by ring
  rw [← mul_div_assoc, div_le_div_iff₀ hpos2 hpos1]
  nlinarith [mul_le_mul_of_nonneg_left hle (sq_nonneg q)]

/-- Pairs `(x,y)` of `S` with `R x y` and `x` or `y` in `O`: at most `2Λ|O|`. -/
theorem prc_pair_meet_count {N : ℕ} (S : Finset (Fin N)) (R : Fin N → Fin N → Prop) [DecidableRel R]
    (Λ : ℝ) (hΛ : 0 ≤ Λ) (hsymm : ∀ x y, R x y → R y x)
    (hdeg : ∀ x ∈ S, ((S.filter fun y => R x y).card : ℝ) ≤ Λ) (O : Finset (Fin N)) :
    (((S ×ˢ S).filter fun p => R p.1 p.2 ∧ (p.1 ∈ O ∨ p.2 ∈ O)).card : ℝ) ≤ 2 * Λ * (O.card : ℝ) := by
  have hsub : (S ×ˢ S).filter (fun p => R p.1 p.2 ∧ (p.1 ∈ O ∨ p.2 ∈ O)) ⊆
      (O.filter fun x => x ∈ S).biUnion (fun x =>
        (S.filter fun y => R x y).image (fun y => (x, y)) ∪ (S.filter fun y => R y x).image (fun y => (y, x))) := by
    intro p hp
    rw [Finset.mem_filter, Finset.mem_product] at hp
    obtain ⟨⟨hp1, hp2⟩, hR, hO⟩ := hp
    rw [Finset.mem_biUnion]
    rcases hO with h | h
    · refine ⟨p.1, Finset.mem_filter.2 ⟨h, hp1⟩, ?_⟩
      rw [Finset.mem_union]
      left
      rw [Finset.mem_image]
      exact ⟨p.2, Finset.mem_filter.2 ⟨hp2, hR⟩, rfl⟩
    · refine ⟨p.2, Finset.mem_filter.2 ⟨h, hp2⟩, ?_⟩
      rw [Finset.mem_union]
      right
      rw [Finset.mem_image]
      exact ⟨p.1, Finset.mem_filter.2 ⟨hp1, hR⟩, rfl⟩
  have hcardx : ∀ x ∈ O.filter (fun x => x ∈ S),
      ((((S.filter fun y => R x y).image (fun y => (x, y)) ∪
        (S.filter fun y => R y x).image (fun y => (y, x)))).card : ℝ) ≤ 2 * Λ := by
    intro x hx
    have hxS : x ∈ S := (Finset.mem_filter.1 hx).2
    have h1 : ((S.filter fun y => R x y).image (fun y => (x, y))).card ≤ (S.filter fun y => R x y).card :=
      card_image_le
    have h2 : S.filter (fun y => R y x) = S.filter (fun y => R x y) :=
      Finset.filter_congr (fun y _ => ⟨fun h => hsymm _ _ h, fun h => hsymm _ _ h⟩)
    have h3 : ((S.filter fun y => R y x).image (fun y => (y, x))).card ≤ (S.filter fun y => R x y).card := by
      rw [← h2]
      exact card_image_le
    have h4 := Finset.card_union_le ((S.filter fun y => R x y).image (fun y => (x, y)))
      ((S.filter fun y => R y x).image (fun y => (y, x)))
    have h5 := hdeg x hxS
    have h6 : ((((S.filter fun y => R x y).image (fun y => (x, y)) ∪
        (S.filter fun y => R y x).image (fun y => (y, x)))).card : ℝ) ≤
        ((S.filter fun y => R x y).card : ℝ) + ((S.filter fun y => R x y).card : ℝ) := by
      exact_mod_cast h4.trans (add_le_add h1 h3)
    linarith
  calc (((S ×ˢ S).filter fun p => R p.1 p.2 ∧ (p.1 ∈ O ∨ p.2 ∈ O)).card : ℝ)
      ≤ (((O.filter fun x => x ∈ S).biUnion (fun x =>
        (S.filter fun y => R x y).image (fun y => (x, y)) ∪
          (S.filter fun y => R y x).image (fun y => (y, x)))).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub
    _ ≤ ∑ x ∈ O.filter (fun x => x ∈ S), ((((S.filter fun y => R x y).image (fun y => (x, y)) ∪
        (S.filter fun y => R y x).image (fun y => (y, x)))).card : ℝ) := by
        exact_mod_cast card_biUnion_le
    _ ≤ ∑ _x ∈ O.filter (fun x => x ∈ S), 2 * Λ := Finset.sum_le_sum hcardx
    _ = 2 * Λ * ((O.filter fun x => x ∈ S).card : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ 2 * Λ * (O.card : ℝ) := by
        apply mul_le_mul_of_nonneg_left _ (by linarith)
        exact_mod_cast Finset.card_filter_le O _

/-- The pairs of `S` at distance `≤ dPlus`, as sigma pairs `(i,j)`. -/
noncomputable def prcPairT {N : ℕ} (E : Env) (I : Step N) (back : Bool) (Z : Config N) (S : Finset (Fin N)) :
    Finset (Σ _ : Fin N, Fin N) :=
  S.sigma fun i => (S.erase i).filter fun j => I.near E back (Z i) (Z j)

/-- The cell of a pair. -/
noncomputable def prcPairCell {N : ℕ} (E : Env) (I : Step N) (back : Bool) (Z : Config N)
    (x : Σ _ : Fin N, Fin N) : ℕ × ℕ :=
  (prcIdx (E.ε N) (I.pr E back (Z x.1) (Z x.2)), prcIdx (E.ε N / I.h) (I.pu E back (Z x.1) (Z x.2)))

lemma prc_cell_mem {N : ℕ} (E : Env) (I : Step N) (back : Bool) (Z : Config N) (S : Finset (Fin N))
    (x : Σ _ : Fin N, Fin N) (hx : x ∈ prcPairT E I back Z S) :
    x.1 ∈ S ∧ x.2 ∈ S ∧ x.1 ≠ x.2 ∧ I.near E back (Z x.1) (Z x.2) := by
  simp only [prcPairT, Finset.mem_sigma, Finset.mem_filter, Finset.mem_erase] at hx
  exact ⟨hx.1, hx.2.1.2, Ne.symm hx.2.1.1, hx.2.2⟩

end ChaosF.Proofs
