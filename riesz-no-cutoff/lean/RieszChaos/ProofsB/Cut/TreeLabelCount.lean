module

public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic

@[expose] public section

namespace RieszChaos.ProofsB

open Finset

/-- Equality pattern of a fixed list of sampled labels. -/
def cut_tree_equality_pattern {ι : Type*} {N : ℕ} (f : ι → Fin N) : ι → ι → Bool :=
  fun i j => decide (f i = f j)

/-- In a fixed equality pattern, each distinct mark is assigned only once.
This gives the exact number of powers of N for the forest count. -/
theorem cut_tree_label_count {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ} (g : ι → Fin N) :
    ((univ : Finset (ι → Fin N)).filter (fun f => cut_tree_equality_pattern f = cut_tree_equality_pattern g)).card ≤
      N ^ (Finset.univ.image g).card := by
  classical
  let R := Finset.univ.image g
  have hR (r : R) : ∃ i, g i = r.val := by
    obtain ⟨i,_,hi⟩ := Finset.mem_image.mp r.property
    exact ⟨i,hi⟩
  let rep : R → ι := fun r => Classical.choose (hR r)
  have hrep (r : R) : g (rep r) = r.val := Classical.choose_spec (hR r)
  let F := (univ : Finset (ι → Fin N)).filter (fun f => cut_tree_equality_pattern f = cut_tree_equality_pattern g)
  let A := ↥F
  let code : A → R → Fin N := fun f r => f.val (rep r)
  have hcode : Function.Injective code := by
    intro f f' h
    apply Subtype.ext
    funext i
    let r : R := ⟨g i, Finset.mem_image_of_mem g (Finset.mem_univ i)⟩
    have hi : g i = g (rep r) := (hrep r).symm
    have hsame (a : A) : a.val i = a.val (rep r) := by
      have ha := (Finset.mem_filter.mp a.property).2
      have he := congrFun (congrFun ha i) (rep r)
      simpa [cut_tree_equality_pattern, hi] using he
    rw [hsame f, hsame f']
    exact congrFun h r
  have H := Fintype.card_le_of_injective code hcode
  rw [Fintype.card_fun, Fintype.card_fin] at H
  simpa only [A, F, R, Fintype.card_coe] using H

/-- The number of equality patterns in a fixed number of slots costs a
constant, while the budget per pattern keeps its exact label count. -/
theorem cut_tree_sum_by_patterns {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ} (hN : 0 < N)
    (f : (ι → Fin N) → ℝ) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ z : ι → Fin N, (N : ℝ) ^ (univ.image z).card * f z ≤ B) :
    (∑ z, f z) ≤ (Fintype.card (ι → ι → Bool) : ℝ) * B := by
  classical
  let P := cut_tree_equality_pattern (ι := ι) (N := N)
  have hfiber (p : ι → ι → Bool) : (∑ z ∈ univ.filter (fun z => P z = p), f z) ≤ B := by
    by_cases he : (univ.filter (fun z => P z = p)).Nonempty
    · obtain ⟨z,hz⟩ := he
      have hz' : P z = p := (Finset.mem_filter.mp hz).2
      let r := (univ.image z).card
      have hr : 0 < (N : ℝ)^r := pow_pos (Nat.cast_pos.mpr hN) _
      have hcard : ((univ.filter (fun w => P w = p)).card : ℝ) ≤ (N : ℝ)^r := by
        have H := cut_tree_label_count z
        exact_mod_cast (by simpa [P,hz'] using H : (univ.filter (fun w => P w = p)).card ≤ N^r)
      have hterm (w : ι → Fin N) (hw : w ∈ univ.filter (fun w => P w = p)) : f w ≤ B / (N : ℝ)^r := by
        have hw' := (Finset.mem_filter.mp hw).2
        have hcard' : (univ.image w).card = r := by
          have hEq : ∀ i j, w i = w j ↔ z i = z j := by
            intro i j
            have H := congrFun (congrFun (hw'.trans hz'.symm) i) j
            simpa [P,cut_tree_equality_pattern] using H
          have hle (a b : ι → Fin N) (h : ∀ i j, a i = a j ↔ b i = b j) :
              (univ.image a).card ≤ (univ.image b).card := by
            let R₀ := univ.image a
            let R₁ := univ.image b
            have hR (x : R₀) : ∃ i, a i = x.val := by
              obtain ⟨i, _, hi⟩ := mem_image.mp x.property
              exact ⟨i, hi⟩
            let rep : R₀ → ι := fun x => Classical.choose (hR x)
            let F : R₀ → R₁ := fun x => ⟨b (rep x), mem_image_of_mem b (mem_univ _)⟩
            have hF : Function.Injective F := by
              intro x y he
              apply Subtype.ext
              have h' : a (rep x) = a (rep y) := (h _ _).2 (congrArg Subtype.val he)
              exact (Classical.choose_spec (hR x)).symm.trans (h'.trans (Classical.choose_spec (hR y)))
            simpa only [Fintype.card_coe,R₀,R₁] using Fintype.card_le_of_injective F hF
          exact le_antisymm (hle w z hEq) (hle z w fun i j => (hEq i j).symm)
        apply (le_div_iff₀ hr).2
        simpa [mul_comm,hcard'] using h w
      calc
        _ ≤ ∑ _z ∈ univ.filter (fun z => P z = p), B / (N : ℝ)^r := sum_le_sum hterm
        _ = ((univ.filter (fun z => P z = p)).card : ℝ) * (B / (N : ℝ)^r) := by simp
        _ ≤ (N : ℝ)^r * (B / (N : ℝ)^r) := mul_le_mul_of_nonneg_right hcard (div_nonneg hB hr.le)
        _ = _ := by rw [← mul_div_assoc, mul_div_cancel_left₀ _ hr.ne']
    · simpa [Finset.not_nonempty_iff_eq_empty.mp he] using hB
  rw [← Finset.sum_fiberwise_of_maps_to (t := (univ : Finset (ι → ι → Bool))) (g := P)
    (fun _ _ => mem_univ _)]
  exact (sum_le_sum fun p _ => hfiber p).trans_eq (by simp)

end RieszChaos.ProofsB
