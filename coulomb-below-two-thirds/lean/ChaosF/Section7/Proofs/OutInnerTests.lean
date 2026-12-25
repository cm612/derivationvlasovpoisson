module

public import ChaosF.Section4.Proofs.InlB
public import ChaosF.Section4.Proofs.PointwisePairCosts

/-! # Common exceptional set for the inner-step endpoint tests -/

@[expose] public section

namespace ChaosF.Proofs

open Set Finset Classical

def out_InnerTests {N : ℕ} (I : Step N) (E : Env) (Z : ℝ → Config N)
    (χ : ℝ → ℝ) (Λ : ℝ) : Prop :=
  ∃ D : Finset (Fin N), (D.card : ℝ) ≤ 4*Λ*I.P ∧
    ∀ S ⊆ Dᶜ, ∀ back,
      (∀ i, ∑ l ∈ S.erase i, min 1
        (I.Bker E back I.d (Z (I.from' back) i) (Z (I.from' back) l)) ≤ Λ) ∧
      ∀ i ∈ S, ∀ u ∈ Icc I.a I.b,
        ‖impulseVec I.h (I.from' back) u
          (fun v => outRow (outForce χ E.ζ (E.ε N) I.d) E.f v
            (I.ref E Z back v) Finset.univ i)‖ ≤ Λ*(I.h*a0 I.d N)

theorem out_inner_tests {N : ℕ} (I : Step N) (E : Env) (χ : ℝ → ℝ)
    (Z : ℝ → Config N) (ht : I.InTime E.T) (hh : 0 < I.h) (hd : 0 < I.d)
    (hp : likelihoodScale N ≤ I.P) (B : ℝ) (m : ℕ) (hB : 0 ≤ B) (hL : 1 ≤ logScale N)
    (h : ∀ back, InlData I E χ back (Z (I.from' back)) B m B m B m B m) :
    out_InnerTests I E Z χ (B*logScale N^m) := by
  let Λ := B*logScale N^m
  have hΛ : 0 ≤ Λ := mul_nonneg hB (pow_nonneg (zero_le_one.trans hL) _)
  choose D₃ hD₃ hCap using fun back => (h back).2.2.1
  choose s hs _ _ R hR hOutside using fun back => (h back).2.2.2
  let D := (Finset.univ : Finset Bool).biUnion fun back => D₃ back ∪ R back
  have hDb (back : Bool) : D₃ back ∪ R back ⊆ D :=
    subset_biUnion_of_mem (fun back => D₃ back ∪ R back) (Finset.mem_univ back)
  have hcount (back : Bool) : (((D₃ back ∪ R back).card) : ℝ) ≤ 2*(Λ*I.P) := by
    have hcard : (((D₃ back ∪ R back).card) : ℝ) ≤ (D₃ back).card + (R back).card := by
      exact_mod_cast Finset.card_union_le (D₃ back) (R back)
    have hp' := mul_le_mul_of_nonneg_left hp hΛ
    dsimp [Λ] at hp' ⊢
    linarith [hD₃ back, hR back]
  refine ⟨D, ?_, ?_⟩
  · have hc : (D.card : ℝ) ≤ ∑ back : Bool, ((D₃ back ∪ R back).card : ℝ) := by
      exact_mod_cast (Finset.card_biUnion_le (s := (Finset.univ : Finset Bool))
        (t := fun back => D₃ back ∪ R back))
    rw [Fintype.sum_bool] at hc
    linarith [hcount true, hcount false]
  · intro S hS back
    have hnot (i : Fin N) (hi : i ∈ S) : i ∉ D₃ back ∪ R back :=
      fun hi' => (Finset.mem_compl.mp (hS hi)) (hDb back hi')
    constructor
    · intro i
      refine (Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.erase_subset_erase i (fun l hl =>
          Finset.mem_compl.mpr fun hl' => hnot l hl (Finset.mem_union_left _ hl')))
        (fun l _ _ => le_min zero_le_one (pointwise_Bker_nonneg (E := E) I ht hh hd back _ _))).trans
          (hCap back i)
    · intro i hi u hu
      have hu' : u ∈ uIcc (I.from' back) (I.to' back) := by
        rw [(price_step_ends ht back).2.2.1]
        exact hu
      exact (hs back i u hu').trans
        (hOutside back i fun hri => hnot i hi (Finset.mem_union_right _ hri))

end ChaosF.Proofs
