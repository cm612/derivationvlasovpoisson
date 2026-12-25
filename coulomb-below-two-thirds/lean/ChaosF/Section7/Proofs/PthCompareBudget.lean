module

public import ChaosF.Section7.Proofs.PthCompareSum
public import ChaosF.Section7.Proofs.PthCompareSplit
public import ChaosF.Section6.Proofs.PiAdd
public import ChaosF.Section6.Proofs.PairCap

/-! # Excluded pairs and the two excesses of the work weights -/

@[expose] public section

namespace ChaosF.Proofs

open S6 S7 Set Classical

variable {N : ℕ} (F : Pred) (L : Restart N) (Z : ℝ → Config N) (U : Fin N → ℝ → Pos)

noncomputable def pth_pair_cost (b : Bool) (i j : Fin N) :=
  mu F L Z b i j * mk F L Z b i j * |pairWork F L Z U b i j|

noncomputable def pth_mark_cost (b : Bool) (i j : Fin N) :=
  mu F L Z b i j * (mk F L Z b i j - min (mk F L Z false i j) (mk F L Z true i j)) *
    |pairWork F L Z U b i j|

noncomputable def pth_mult_cost (b : Bool) (i j : Fin N) :=
  (mu F L Z b i j - min (mu F L Z false i j) (mu F L Z true i j)) *
    min (mk F L Z false i j) (mk F L Z true i j) * |pairWork F L Z U b i j|

theorem pth_compare_costs {Λ : ℝ} (hp : F.P.Ok) (ho : L.Ok F Λ) (b : Bool) (i j : Fin N) :
    0 ≤ pth_pair_cost F L Z U b i j ∧ 0 ≤ pth_mark_cost F L Z U b i j ∧
    0 ≤ pth_mult_cost F L Z U b i j := by
  have hm (a) : mu F L Z a i j ∈ Icc (0:ℝ) 1 :=
    cap_mult_unit _ _ hp i j
  have hr (a) : mk F L Z a i j ∈ Icc (0:ℝ) 1 :=
    pi_mark_unit _ _ hp _ ho.em_mem i j
  have hmin (f : Bool → ℝ) : min (f false) (f true) ≤ f b := by
    cases b
    · exact min_le_left _ _
    · exact min_le_right _ _
  exact ⟨mul_nonneg (mul_nonneg (hm b).1 (hr b).1) (abs_nonneg _),
    mul_nonneg (mul_nonneg (hm b).1 (sub_nonneg.mpr (hmin fun a => mk F L Z a i j)))
      (abs_nonneg _),
    mul_nonneg (mul_nonneg (sub_nonneg.mpr (hmin fun a => mu F L Z a i j))
      (le_min (hr false).1 (hr true).1)) (abs_nonneg _)⟩

theorem pth_compare_budget {Λ : ℝ} (hp : F.P.Ok) (ho : L.Ok F Λ)
    (S : Finset (Fin N)) (Q : Fin N → Fin N → Prop) (K c' B M D : ℝ)
    (hreg : ∀ i j, ¬ Q i j → RegPair F L Z K c' S i j)
    (hB : ∀ b, pth_total S Q (pth_pair_cost F L Z U b) ≤ B)
    (hM : ∀ b, pth_total S (fun i j => ¬ Q i j) (pth_mark_cost F L Z U b) ≤ M)
    (hD : ∀ b, pth_total S (fun i j => ¬ Q i j) (pth_mult_cost F L Z U b) ≤ M)
    (hW : pth_total S (Kept F L Z K c' S Q)
      (fun i j => |pairWork F L Z U false i j - pairWork F L Z U true i j|) ≤ D) :
    ∑ i ∈ S, ∑ j ∈ S.erase i,
      |mu F L Z false i j * mk F L Z false i j * pairWork F L Z U false i j -
       mu F L Z true i j * mk F L Z true i j * pairWork F L Z U true i j| ≤
      2*B + (2*M + 2*M + D) := by
  let R := fun i j => ¬ Q i j
  let w := fun i j => |pairWork F L Z U false i j - pairWork F L Z U true i j|
  let f := fun i j => |mu F L Z false i j * mk F L Z false i j * pairWork F L Z U false i j -
    mu F L Z true i j * mk F L Z true i j * pairWork F L Z U true i j|
  have hm (a i j) : mu F L Z a i j ∈ Icc (0:ℝ) 1 := cap_mult_unit _ _ hp i j
  have hr (a i j) : mk F L Z a i j ∈ Icc (0:ℝ) 1 := pi_mark_unit _ _ hp _ ho.em_mem i j
  have hsplit := pth_total_split S Q (fun _ _ => True) f
  simp only [or_true, and_true, pth_total_all] at hsplit
  rw [hsplit]
  apply add_le_add
  · refine (pth_total_mono S Q f (fun i j => pth_pair_cost F L Z U false i j +
      pth_pair_cost F L Z U true i j) ?_).trans ?_
    · intro i _ j _ _ _
      apply (abs_sub _ _).trans
      simp only [pth_pair_cost, abs_mul, abs_of_nonneg (hm _ i j).1, abs_of_nonneg (hr _ i j).1]
      exact le_rfl
    · rw [pth_total_add, two_mul]
      exact add_le_add (hB _) (hB _)
  · refine (pth_total_mono S R f (fun i j =>
      (∑ b : Bool, pth_mark_cost F L Z U b i j) + (∑ b : Bool, pth_mult_cost F L Z U b i j) +
      (if Active F L Z i j then w i j else 0)) ?_).trans ?_
    · intro i _ j _ _ _
      have hs := pth_compare_split (fun b => mu F L Z b i j) (fun b => mk F L Z b i j)
        (fun b => pairWork F L Z U b i j) (fun b => hm b i j) (fun b => hr b i j)
      split at hs
      · rename_i h
        rw [ite_eq_left (show Active F L Z i j from h)]
        exact hs
      · rename_i h
        rw [ite_eq_right (show ¬ Active F L Z i j from h)]
        exact hs
    rw [pth_total_add, pth_total_add, pth_total_sum S R _ (pth_mark_cost F L Z U),
      pth_total_sum S R _ (pth_mult_cost F L Z U), Fintype.sum_bool, Fintype.sum_bool, two_mul]
    refine add_le_add (add_le_add (add_le_add (hM _) (hM _)) (add_le_add (hD _) (hD _))) ?_
    have he : (fun i j => R i j ∧ Active F L Z i j) = Kept F L Z K c' S Q := by
      funext i j
      exact propext ⟨fun h => ⟨h.1,h.2,hreg i j h.1⟩,fun h => ⟨h.1,h.2.1⟩⟩
    rw [← he] at hW
    refine le_trans ?_ hW
    simp only [pth_total, Finset.sum_filter]
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    by_cases h : R i j <;> simp [h,w]

end ChaosF.Proofs
