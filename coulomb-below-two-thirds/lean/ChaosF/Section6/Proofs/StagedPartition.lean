module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

@[expose] public section

namespace ChaosF.S6

open scoped BigOperators

variable {ι : Type*} [DecidableEq ι]

/-- Off-diagonal weight carried by ordered pairs of the same class. -/
noncomputable def stagedPrice {κ : Type*} [DecidableEq κ]
    (w : ι → ι → ℝ) (S : Finset ι) (c : ι → κ) : ℝ :=
  ∑ i ∈ S, ∑ j ∈ S, if i ≠ j ∧ c i = c j then w i j else 0

/-- The contribution of an inserted vertex is a sum of its two incident prices. -/
theorem stagedPrice_insert {κ : Type*} [DecidableEq κ]
    (w : ι → ι → ℝ) {S : Finset ι} {i : ι} (hi : i ∉ S) (c : ι → κ) :
    stagedPrice w (insert i S) c =
      stagedPrice w S c + ∑ j ∈ S, if c j = c i then w j i + w i j else 0 := by
  classical
  simp only [stagedPrice, Finset.sum_insert hi, ne_eq, not_true_eq_false, false_and,
    ite_false, zero_add, Finset.sum_add_distrib]
  have h₁ : (∑ j ∈ S, if ¬ i = j ∧ c i = c j then w i j else 0) =
      ∑ j ∈ S, if c j = c i then w i j else 0 := by
    apply Finset.sum_congr rfl
    intro j hj
    have hs : i ≠ j := fun eq => hi (eq ▸ hj)
    simp [hs, eq_comm]
  have h₂ : (∑ j ∈ S, if ¬ j = i ∧ c j = c i then w j i else 0) =
      ∑ j ∈ S, if c j = c i then w j i else 0 := by
    apply Finset.sum_congr rfl
    intro j hj
    have hs : j ≠ i := fun eq => hi (eq ▸ hj)
    simp [hs]
  rw [h₁, h₂]
  have hh : (∑ j ∈ S, if c j = c i then w j i + w i j else 0) =
      ∑ j ∈ S, ((if c j = c i then w j i else 0) + (if c j = c i then w i j else 0)) := by
    apply Finset.sum_congr rfl
    intro j _
    split <;> simp_all
  rw [hh, Finset.sum_add_distrib]
  ring

theorem stagedPrice_congr {κ : Type*} [DecidableEq κ]
    (w : ι → ι → ℝ) (S : Finset ι) {c d : ι → κ} (h : ∀ i ∈ S, c i = d i) :
    stagedPrice w S c = stagedPrice w S d := by
  unfold stagedPrice
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  rw [h i hi, h j hj]

/-- Greedy bisection: place a new label on the side with smaller incident price. -/
theorem stagedPrice_bisect (w : ι → ι → ℝ) (S : Finset ι) :
    ∃ c : ι → Bool, 2 * stagedPrice w S c ≤ stagedPrice w S (fun _ => false) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨fun _ => false, by simp [stagedPrice]⟩
  | @insert i S hi ih =>
    obtain ⟨c, hc⟩ := ih
    let cost (b : Bool) : ℝ := ∑ j ∈ S, if c j = b then w j i + w i j else 0
    let b : Bool := if cost false ≤ cost true then false else true
    let d := Function.update c i b
    refine ⟨d, ?_⟩
    rw [stagedPrice_insert w hi, stagedPrice_insert w hi]
    have hd : ∀ j ∈ S, d j = c j := by
      intro j hj
      have hn : j ≠ i := fun eq => hi (eq ▸ hj)
      exact Function.update_of_ne hn b c
    rw [stagedPrice_congr w S hd]
    have hnew : (∑ j ∈ S, if d j = d i then w j i + w i j else 0) = cost b := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [hd j hj, show d i = b from Function.update_self i b c]
    rw [hnew]
    have hcost : cost false + cost true = ∑ j ∈ S, (w j i + w i j) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      cases h : c j <;> simp
    have hb : 2 * cost b ≤ cost false + cost true := by
      dsimp [b]
      split <;> linarith
    simp only [ite_true]
    linarith

/-- Refine a class by appending one bit. The weighted bisection applies to the
cost which is zero outside each existing class. -/
theorem stagedPrice_refine (w : ι → ι → ℝ) (S : Finset ι) (c : ι → ℕ) :
    ∃ d : ι → ℕ,
      (∀ i, d i / 2 = c i) ∧ 2 * stagedPrice w S d ≤ stagedPrice w S c := by
  classical
  let w' : ι → ι → ℝ := fun i j => if c i = c j then w i j else 0
  obtain ⟨e, he⟩ := stagedPrice_bisect w' S
  let bit (i : ι) : ℕ := if e i then 1 else 0
  have hbit (i : ι) : bit i < 2 := by dsimp [bit]; split <;> decide
  let d (i : ι) : ℕ := 2 * c i + bit i
  have hdiv (i : ι) : d i / 2 = c i := by dsimp [d]; have := hbit i; omega
  refine ⟨d, hdiv, ?_⟩
  have heq (i j : ι) : d i = d j ↔ c i = c j ∧ e i = e j := by
    constructor
    · intro hd
      have hc : c i = c j := by rw [← hdiv i, ← hdiv j, hd]
      refine ⟨hc, ?_⟩
      have hb : bit i = bit j := by dsimp [d] at hd; omega
      cases h₁ : e i <;> cases h₂ : e j <;> simp_all [bit]
    · rintro ⟨hc, hh⟩
      simp [d, bit, hc, hh]
  have hleft : stagedPrice w' S e = stagedPrice w S d := by
    unfold stagedPrice
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    by_cases hij : i = j <;> by_cases hc : c i = c j <;> by_cases h : e i = e j <;>
      simp [hij, hc, h, heq, w']
  have hright : stagedPrice w' S (fun _ => false) = stagedPrice w S c := by
    unfold stagedPrice
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    by_cases hij : i = j <;> by_cases hc : c i = c j <;> simp [hij, hc, w']
  rwa [hleft, hright] at he

/-- Coherent binary levels; the same-class price decays geometrically. -/
theorem stagedPrice_levels (w : ι → ι → ℝ) (S : Finset ι) :
    ∃ c : ℕ → ι → ℕ, (∀ i, c 0 i = 0) ∧
      (∀ k i, c (k + 1) i / 2 = c k i) ∧ (∀ k i, c k i < 2 ^ k) ∧
      ∀ k, (2 : ℝ) ^ k * stagedPrice w S (c k) ≤ stagedPrice w S (fun _ => (0 : ℕ)) := by
  classical
  choose d hd hprice using stagedPrice_refine w S
  let c : ℕ → ι → ℕ := Nat.rec (fun _ => 0) fun _ prev => d prev
  refine ⟨c, fun _ => rfl, fun k => hd (c k), ?_, ?_⟩
  · intro k
    induction k with
    | zero => intro i; change 0 < 2 ^ 0; decide
    | succ k ih =>
      intro i
      rw [pow_succ]
      have h := hd (c k) i
      have hb := ih i
      change d (c k) i < 2 ^ k * 2
      omega
  · intro k
    induction k with
    | zero => simp [c]
    | succ k ih =>
      calc
        (2 : ℝ) ^ (k + 1) * stagedPrice w S (c (k + 1)) =
            2 ^ k * (2 * stagedPrice w S (d (c k))) := by
              change (2 : ℝ) ^ (k + 1) * stagedPrice w S (d (c k)) = _
              rw [pow_succ, mul_assoc]
        _ ≤ 2 ^ k * stagedPrice w S (c k) :=
          mul_le_mul_of_nonneg_left (hprice (c k)) (by positivity)
        _ ≤ _ := ih

end ChaosF.S6
