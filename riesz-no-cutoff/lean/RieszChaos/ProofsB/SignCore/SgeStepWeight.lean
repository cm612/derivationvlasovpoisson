module

public import RieszChaos.ProofsB.SignCore.SgwDefs
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

/-! # Products and neighbour sums for one path update -/
@[expose] public section

open Finset

namespace RieszChaos.ProofsB

/-- The finite range of G2–G4 needed for an update. The multiplication
constant also covers the empty product. -/
structure SgeStepWeights {V : Type*} [Fintype V] [DecidableEq V]
    (ω : Sym2 V → ℝ) (M : ℕ) (C D : ℝ) : Prop where
  edge : ∀ e, 0 ≤ ω e
  wnonneg : ∀ m A, 0 ≤ sgwAn ω m A
  one_le : 1 ≤ C
  mono : ∀ {m n A B}, m ≤ n → n ≤ M → A ⊆ B → sgwAn ω m B ≤ sgwAn ω n A
  mul : ∀ {m n A B}, m + n ≤ M → (A ∩ B).Nonempty →
    sgwAn ω m A * sgwAn ω n B ≤ C * sgwAn ω (m+n) (A ∪ B)
  step : ∀ {m}, m + 1 ≤ M → ∀ p A,
    ∑ q ∈ univ.erase p, ω s(p,q) * sgwAn ω m (insert q A) ≤
      D * sgwAn ω (m+1) (insert p A)

/-- All factors on one side of a derivative split meet at that side's root. -/
theorem sge_root_prod {V I : Type*} [Fintype V] [DecidableEq V]
    {ω : Sym2 V → ℝ} {M m : ℕ} {C D : ℝ} (h : SgeStepWeights ω M C D)
    (p : V) (A : I → Finset V) {s : Finset I} (hs : s.card * m ≤ M) :
    ∏ i ∈ s, sgwAn ω m (insert p (A i)) ≤
      C ^ s.card * sgwAn ω (s.card * m) (insert p (s.biUnion A)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp [sgwAn]
  | @insert i s hi ih =>
      rw [Finset.card_insert_of_notMem hi, Nat.add_mul, one_mul] at hs ⊢
      have hsm : s.card * m ≤ M := (Nat.le_add_right _ _).trans hs
      rw [Finset.prod_insert hi, Finset.biUnion_insert, pow_succ]
      have hm := h.mul (m := s.card * m) (n := m)
        (A := insert p (s.biUnion A)) (B := insert p (A i)) hs ⟨p, by simp⟩
      have he : insert p (s.biUnion A) ∪ insert p (A i) = insert p (A i ∪ s.biUnion A) := by
        ext v
        simp only [Finset.mem_union, Finset.mem_insert]
        tauto
      rw [he] at hm
      calc
        _ ≤ sgwAn ω m (insert p (A i)) *
              (C ^ s.card * sgwAn ω (s.card * m) (insert p (s.biUnion A))) :=
          mul_le_mul_of_nonneg_left (ih hsm) (h.wnonneg _ _)
        _ = C ^ s.card *
              (sgwAn ω (s.card * m) (insert p (s.biUnion A)) * sgwAn ω m (insert p (A i))) := by ring
        _ ≤ C ^ s.card * (C * sgwAn ω (s.card * m + m) (insert p (A i ∪ s.biUnion A))) :=
          mul_le_mul_of_nonneg_left hm (pow_nonneg (zero_le_one.trans h.one_le) _)
        _ = _ := by ring

/-- A single split into derivative inputs at the root and at its
neighbour. Sum the neighbour first, then attach the root factors. -/
theorem sge_split_sum {V I : Type*} [Fintype V] [DecidableEq V] [DecidableEq I]
    {ω : Sym2 V → ℝ} {M m n : ℕ} {C D : ℝ} (h : SgeStepWeights ω M C D)
    (hD : 0 ≤ D) (hM : n * m + (n * m + 1) ≤ M)
    (p : V) (A : I → Finset V) (u v : Finset I) (hu : u.card ≤ n) (hv : v.card ≤ n) :
    (∑ q ∈ univ.erase p, ω s(p,q) * ((∏ i ∈ u, sgwAn ω m (insert p (A i))) *
        (∏ i ∈ v, sgwAn ω m (insert q (A i))))) ≤
      (C ^ u.card * C ^ v.card * D * C) *
        sgwAn ω (n * m + (n * m + 1)) (insert p ((u.biUnion A) ∪ (v.biUnion A))) := by
  let b := n*m
  have hb : b ≤ M := (Nat.le_add_right _ _).trans hM
  have hbp : b+1 ≤ M := (Nat.le_add_left _ _).trans hM
  have hp s (hs : s.card ≤ n) (q : V) :
      (∏ i ∈ s, sgwAn ω m (insert q (A i))) ≤ C ^ s.card * sgwAn ω b (insert q (s.biUnion A)) := by
    have hs' : s.card * m ≤ b := Nat.mul_le_mul_right m hs
    exact (sge_root_prod h q A (hs'.trans hb)).trans
      (mul_le_mul_of_nonneg_left (h.mono hs' hb Subset.rfl) (pow_nonneg (zero_le_one.trans h.one_le) _))
  have hC0 : 0 ≤ C := zero_le_one.trans h.one_le
  have hf0 : 0 ≤ C ^ u.card * C ^ v.card := mul_nonneg (pow_nonneg hC0 _) (pow_nonneg hC0 _)
  have hmul := h.mul (m := b) (n := b+1) (A := insert p (u.biUnion A))
    (B := insert p (v.biUnion A)) hM ⟨p, by simp⟩
  have he : insert p (u.biUnion A) ∪ insert p (v.biUnion A) =
      insert p (u.biUnion A ∪ v.biUnion A) := by
    ext x
    simp only [mem_insert, mem_union]
    tauto
  rw [he] at hmul
  calc
    _ ≤ ∑ q ∈ univ.erase p, (C ^ u.card * C ^ v.card *
        sgwAn ω b (insert p (u.biUnion A))) * (ω s(p,q) * sgwAn ω b (insert q (v.biUnion A))) := by
      refine Finset.sum_le_sum fun q _ => ?_
      have hp' := hp u hu p
      have hq' := hp v hv q
      have hv0 : 0 ≤ ∏ i ∈ v, sgwAn ω m (insert q (A i)) :=
        Finset.prod_nonneg (fun i _ => h.wnonneg _ _)
      have hu0 : 0 ≤ C ^ u.card * sgwAn ω b (insert p (u.biUnion A)) :=
        mul_nonneg (pow_nonneg hC0 _) (h.wnonneg _ _)
      exact (mul_le_mul_of_nonneg_left (mul_le_mul hp' hq' hv0 hu0) (h.edge _)).trans_eq (by ring)
    _ ≤ (C ^ u.card * C ^ v.card * sgwAn ω b (insert p (u.biUnion A))) *
        (D * sgwAn ω (b+1) (insert p (v.biUnion A))) := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (h.step hbp p (v.biUnion A))
        (mul_nonneg hf0 (h.wnonneg _ _))
    _ = (C ^ u.card * C ^ v.card * D) *
        (sgwAn ω b (insert p (u.biUnion A)) * sgwAn ω (b+1) (insert p (v.biUnion A))) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left hmul (mul_nonneg hf0 hD)).trans_eq (by ring)

/-- Sum all derivative assignments to root or neighbour. The number of
assignments is controlled by the derivative order, independently of V. -/
theorem sge_product_sum {V I : Type*} [Fintype V] [DecidableEq V]
    {ω : Sym2 V → ℝ} {M m n : ℕ} {C D : ℝ} (h : SgeStepWeights ω M C D)
    (hD : 0 ≤ D) (hM : n * m + (n * m + 1) ≤ M)
    (p : V) (A : I → Finset V) (s : Finset I) (hs : s.card ≤ n) :
    (∑ q ∈ univ.erase p, ω s(p,q) * ∏ i ∈ s,
      (sgwAn ω m (insert p (A i)) + sgwAn ω m (insert q (A i)))) ≤
      ((2*C) ^ n * D * C) * sgwAn ω (n * m + (n * m + 1)) (insert p (s.biUnion A)) := by
  classical
  let F := fun q (u : Finset I) => ω s(p,q) * ((∏ i ∈ u, sgwAn ω m (insert p (A i))) *
    (∏ i ∈ s \ u, sgwAn ω m (insert q (A i))))
  have hsplit :
      (∑ q ∈ univ.erase p, ω s(p,q) * ∏ i ∈ s,
        (sgwAn ω m (insert p (A i)) + sgwAn ω m (insert q (A i)))) =
        ∑ u ∈ s.powerset, ∑ q ∈ univ.erase p, F q u := by
    simp only [Finset.prod_add, Finset.mul_sum, F]
    rw [Finset.sum_comm]
  rw [hsplit]
  have hC := zero_le_one.trans h.one_le
  have hpart (u : Finset I) (hu : u ∈ s.powerset) :
      (∑ q ∈ univ.erase p, F q u) ≤
        C ^ s.card * D * C * sgwAn ω (n*m + (n*m+1)) (insert p (s.biUnion A)) := by
    have hus := Finset.mem_powerset.mp hu
    have hcard : u.card + (s \ u).card = s.card := by
      rw [add_comm]
      exact Finset.card_sdiff_add_card_eq_card hus
    have he : u.biUnion A ∪ (s \ u).biUnion A = s.biUnion A := by
      rw [← Finset.union_biUnion, Finset.union_sdiff_of_subset hus]
    unfold F
    rw [← he, ← hcard, pow_add]
    exact sge_split_sum h hD hM p A u (s \ u)
      ((Finset.card_le_card hus).trans hs) ((Finset.card_le_card Finset.sdiff_subset).trans hs)
  refine (Finset.sum_le_sum hpart).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_powerset, Nat.cast_pow, Nat.cast_ofNat]
  have hW := h.wnonneg (n * m + (n * m + 1)) (insert p (s.biUnion A))
  calc
    _ = (2*C) ^ s.card * D * C *
      sgwAn ω (n*m + (n*m+1)) (insert p (s.biUnion A)) := by rw [mul_pow]; ring
    _ ≤ _ := by
      have hb : 1 ≤ 2*C := by nlinarith [h.one_le]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hb hs) hD) hC) hW

#print axioms sge_root_prod
#print axioms sge_split_sum
#print axioms sge_product_sum

end RieszChaos.ProofsB
