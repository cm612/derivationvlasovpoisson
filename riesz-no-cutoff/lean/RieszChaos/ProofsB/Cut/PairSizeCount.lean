module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Tactic

@[expose] public section

namespace RieszChaos.ProofsB

open Finset
open scoped BigOperators

/-- Two pairs are disjoint when their four cross equalities all fail. -/
def cut_pair_disjoint {ι : Type*} (a b : ι × ι) : Prop :=
  a.1 ≠ b.1 ∧ a.1 ≠ b.2 ∧ a.2 ≠ b.1 ∧ a.2 ≠ b.2

/-- The cross-equality test is disjointness of the two label sets. -/
theorem cut_pair_disjoint_iff {ι : Type*} [DecidableEq ι] (a b : ι × ι) :
    cut_pair_disjoint a b ↔ Disjoint ({a.1,a.2} : Finset ι) {b.1,b.2} := by
  simp [cut_pair_disjoint, Finset.disjoint_insert_right,
    and_assoc, and_left_comm, ne_comm]

private theorem cut_pair_one_equality {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p : (ι × ι) × (ι × ι) → Prop} [DecidablePred p]
    (f : (ι × ι) × (ι × ι) → ι × ι × ι)
    (hf : Set.InjOn f {q | p q}) :
    (univ.filter p).card ≤ (Fintype.card ι)^3 := by
  have h := card_le_card_of_injOn (s := univ.filter p) (t := univ) f
    (fun _ _ => mem_univ _) (by simpa using hf)
  simpa [Fintype.card_prod, pow_succ, mul_assoc] using h

/-- Repeated pairs contribute at most (n^2) terms, distinct intersecting
pairs at most (4n^3), and independent pairs at most (n^4).
The estimate is for a signed sum. -/
theorem cut_pair_partition_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (F : (ι × ι) × (ι × ι) → ℝ) {A B D : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hD : 0 ≤ D)
    (hrep : ∀ a, F (a,a) ≤ A)
    (htree : ∀ a b, a ≠ b → ¬cut_pair_disjoint a b → F (a,b) ≤ B)
    (hdis : ∀ a b, cut_pair_disjoint a b → F (a,b) ≤ D) :
    ∑ q, F q ≤ (Fintype.card ι : ℝ)^2 * A +
      4 * (Fintype.card ι : ℝ)^3 * B + (Fintype.card ι : ℝ)^4 * D := by
  classical
  let Q := (ι × ι) × (ι × ι)
  let P₀ : Q → Prop := fun q => q.1 = q.2
  let P₁ : Q → Prop := fun q => q.1.1 = q.2.1
  let P₂ : Q → Prop := fun q => q.1.1 = q.2.2
  let P₃ : Q → Prop := fun q => q.1.2 = q.2.1
  let P₄ : Q → Prop := fun q => q.1.2 = q.2.2
  let n := Fintype.card ι
  have hc₀ : (univ.filter P₀).card ≤ n^2 := by
    have h := card_le_card_of_injOn (s := univ.filter P₀) (t := (univ : Finset (ι × ι))) Prod.fst
      (fun _ _ => mem_univ _) (by
        rintro ⟨a,b⟩ ha ⟨c,d⟩ hb hac
        have h₁ : a = b := by simpa [P₀] using ha
        have h₂ : c = d := by simpa [P₀] using hb
        exact Prod.ext hac (h₁.symm.trans (hac.trans h₂)))
    simpa [n, pow_two, Fintype.card_prod] using h
  have hc₁ := cut_pair_one_equality (p := P₁) (fun q => (q.1.1,q.1.2,q.2.2)) (by
    rintro ⟨⟨a,b⟩,⟨c,d⟩⟩ h ⟨⟨a',b'⟩,⟨c',d'⟩⟩ h' he
    simp only [Set.mem_ofPred_eq, P₁] at h h'
    simp_all)
  have hc₂ := cut_pair_one_equality (p := P₂) (fun q => (q.1.1,q.1.2,q.2.1)) (by
    rintro ⟨⟨a,b⟩,⟨c,d⟩⟩ h ⟨⟨a',b'⟩,⟨c',d'⟩⟩ h' he
    simp only [Set.mem_ofPred_eq, P₂] at h h'
    simp_all)
  have hc₃ := cut_pair_one_equality (p := P₃) (fun q => (q.1.1,q.1.2,q.2.2)) (by
    rintro ⟨⟨a,b⟩,⟨c,d⟩⟩ h ⟨⟨a',b'⟩,⟨c',d'⟩⟩ h' he
    simp only [Set.mem_ofPred_eq, P₃] at h h'
    simp_all)
  have hc₄ := cut_pair_one_equality (p := P₄) (fun q => (q.1.1,q.1.2,q.2.1)) (by
    rintro ⟨⟨a,b⟩,⟨c,d⟩⟩ h ⟨⟨a',b'⟩,⟨c',d'⟩⟩ h' he
    simp only [Set.mem_ofPred_eq, P₄] at h h'
    simp_all)
  let I (P : Q → Prop) [DecidablePred P] (c : ℝ) (q : Q) : ℝ := if P q then c else 0
  have hI (P : Q → Prop) [DecidablePred P] (c : ℝ) (hc : 0 ≤ c) (q : Q) : 0 ≤ I P c q := by
    simp [I, apply_ite, hc]
  have hsum (P : Q → Prop) [DecidablePred P] (c : ℝ) (hc : 0 ≤ c) {m : ℕ}
      (hm : (univ.filter P).card ≤ m) : ∑ q, I P c q ≤ (m : ℝ) * c := by
    rw [show (∑ q, I P c q) = ∑ _q ∈ univ.filter P, c from by simp only [I, sum_filter]]
    simpa using mul_le_mul_of_nonneg_right (show ((univ.filter P).card : ℝ) ≤ m by exact_mod_cast hm) hc
  have hpoint (q : Q) : F q ≤
      I P₀ A q + I P₁ B q + I P₂ B q + I P₃ B q + I P₄ B q + D := by
    have h₀ := hI P₀ A hA q
    have h₁ := hI P₁ B hB q
    have h₂ := hI P₂ B hB q
    have h₃ := hI P₃ B hB q
    have h₄ := hI P₄ B hB q
    by_cases h : P₀ q
    · have he : q = (q.1,q.1) := Prod.ext rfl (show q.2 = q.1 from h.symm)
      have hh : F q ≤ A := he ▸ hrep q.1
      have hI₀ : I P₀ A q = A := ite_eq_left h
      linarith
    · have hne : q.1 ≠ q.2 := h
      by_cases hd : cut_pair_disjoint q.1 q.2
      · linarith [hdis q.1 q.2 hd]
      · have hh := htree q.1 q.2 hne hd
        have he : P₁ q ∨ P₂ q ∨ P₃ q ∨ P₄ q := by
          by_contra hn
          push Not at hn
          exact hd hn
        rcases he with h' | h' | h' | h'
        · have heq : I P₁ B q = B := ite_eq_left h'
          linarith
        · have heq : I P₂ B q = B := ite_eq_left h'
          linarith
        · have heq : I P₃ B q = B := ite_eq_left h'
          linarith
        · have heq : I P₄ B q = B := ite_eq_left h'
          linarith
  calc
    _ ≤ ∑ q, (I P₀ A q + I P₁ B q + I P₂ B q + I P₃ B q + I P₄ B q + D) :=
      sum_le_sum fun q _ => hpoint q
    _ ≤ _ := by
      simp only [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, Q, Fintype.card_prod]
      have H₀ := hsum P₀ A hA hc₀
      have H₁ := hsum P₁ B hB hc₁
      have H₂ := hsum P₂ B hB hc₂
      have H₃ := hsum P₃ B hB hc₃
      have H₄ := hsum P₄ B hB hc₄
      simp only [n, Nat.cast_pow] at H₀ H₁ H₂ H₃ H₄
      push_cast
      calc
        _ ≤ (Fintype.card ι : ℝ)^2 * A +
            (Fintype.card ι : ℝ)^3 * B + (Fintype.card ι : ℝ)^3 * B +
            (Fintype.card ι : ℝ)^3 * B + (Fintype.card ι : ℝ)^3 * B +
            ((Fintype.card ι : ℝ) * Fintype.card ι *
              ((Fintype.card ι : ℝ) * Fintype.card ι)) * D :=
          add_le_add_left
            (add_le_add (add_le_add (add_le_add (add_le_add H₀ H₁) H₂) H₃) H₄) _
        _ = _ := by ring

end RieszChaos.ProofsB
