module

public import ChaosF.Section7.Proofs.PthCompareBudget
public import ChaosF.Section7.Proofs.PthLargeBoth
public import ChaosF.Section7.Proofs.PthOmitCover

/-! # Bounds for either orientation of the work -/

@[expose] public section

namespace ChaosF.Proofs

open S6 S7 Set Classical

variable {N : ℕ} (F : Pred) (L : Restart N) (Z : ℝ → Config N) (U : Fin N → ℝ → Pos)

theorem pth_mult_reverse (S : Finset (Fin N)) (Q : Fin N → Fin N → Prop)
    (f : Fin N → Fin N → ℝ) :
    pth_total S (fun i j => Q j i) f = pth_total S Q (fun i j => f j i) := by
  have he (R : Fin N → Fin N → Prop) (g : Fin N → Fin N → ℝ) :
      pth_total S R g = ∑ i ∈ S, ∑ j ∈ S, if j ≠ i ∧ R i j then g i j else 0 := by
    unfold pth_total
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.filter_ne' S i, Finset.filter_filter, Finset.sum_filter]
  rw [he, he, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  by_cases hij : i = j
  · subst j
    simp
  · simp [hij, Ne.symm hij]

theorem pth_mult_both (S : Finset (Fin N)) (b : Bool) (κ A B : ℝ)
    (hp : F.P.Ok) {Λ : ℝ} (ho : L.Ok F Λ)
    (hw : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → |pairWork F L Z U b i j| ≤
      A * ∑ z ∈ shells F.E N, Uw F L b (Z (L.I.from' b)) (yv F L Z U b) κ z (Icc L.I.b L.T') i j)
    (R Q : Fin N → Fin N → Prop)
    (hs : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → R i j → mu F L Z false i j ≠ mu F L Z true i j →
      Q i j ∨ Q j i)
    (hc : ∀ f : Fin N → Fin N → ℝ, (∀ i j, 0 ≤ f i j) →
      (∀ i ∈ S, ∀ j ∈ S, i ≠ j → f i j ≤
        A * ∑ z ∈ shells F.E N, Uw F L b (Z (L.I.from' b)) (yv F L Z U b) κ z (Icc L.I.b L.T') i j) →
      pth_total S Q f ≤ B) :
    pth_total S R (pth_mult_cost F L Z U b) ≤ 2 * B := by
  let f := pth_mult_cost F L Z U b
  let Q' := fun i j => Q i j ∨ Q j i
  have hn i j : 0 ≤ f i j := (pth_compare_costs F L Z U hp ho b i j).2.2
  have hle i j : f i j ≤ |pairWork F L Z U b i j| := by
    have hμ (a) : mu F L Z a i j ∈ Icc (0:ℝ) 1 := cap_mult_unit _ _ hp i j
    have hm (a) : mk F L Z a i j ∈ Icc (0:ℝ) 1 := pi_mark_unit _ _ hp _ ho.em_mem i j
    apply mul_le_of_le_one_left (abs_nonneg _)
    exact (mul_le_of_le_one_left (le_min (hm false).1 (hm true).1)
      ((sub_le_self _ (le_min (hμ false).1 (hμ true).1)).trans (hμ b).2)).trans
        ((min_le_left _ _).trans (hm false).2)

  calc
    _ ≤ pth_total S R (fun i j => @ite ℝ (Q' i j) (Classical.propDecidable _) (f i j) 0) := by
      refine pth_total_mono S R _ _ fun i hi j hj hij hr => ?_
      split
      · exact le_rfl
      · rename_i hq
        have he := not_not.mp (mt (hs i hi j hj hij hr) hq)
        cases b <;> simp [pth_mult_cost,he]
    _ = pth_total S (fun i j => R i j ∧ Q' i j) f := pth_omit_indicator S R Q' f
    _ ≤ pth_total S Q' f := pth_total_restrict S _ Q' f (fun _ _ h => h.2)
      (fun i _ j _ _ _ => hn i j)
    _ ≤ pth_total S Q f + pth_total S (fun i j => Q j i) f :=
      pth_total_union S Q (fun i j => Q j i) f (fun i _ j _ _ _ => hn i j)
    _ ≤ _ := by
      rw [pth_mult_reverse S Q f,two_mul]
      refine add_le_add (hc f hn fun i hi j hj hij => (hle i j).trans (hw i hi j hj hij))
        (hc _ (fun i j => hn j i) ?_)
      intro i hi j hj hij
      refine ((hle j i).trans (hw j hj i hi hij.symm)).trans_eq ?_
      exact congrArg (A * ·) (Finset.sum_congr rfl fun z _ =>
        pth_large_uw_symm F L Z U κ z b _ j i)

end ChaosF.Proofs
