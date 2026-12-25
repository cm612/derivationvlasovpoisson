module

public import ChaosF.Section7.Proofs.PthMultBoth
public import ChaosF.Section7.Proofs.PthMultWitness
public import ChaosF.Section7.Proofs.PthExcessProducts
public import ChaosF.Section7.Proofs.PthExcessTerms

/-! # The two endpoint contributions to the marker excess -/

@[expose] public section

namespace ChaosF.Proofs

open S6 S7 Set Classical

private theorem pth_excess_mark_factor {N : ℕ} (F : Pred) (L : Restart N)
    (Z : ℝ → Config N) (hp : F.P.Ok) {Λ : ℝ} (ho : L.Ok F Λ) (b : Bool)
    (i j : Fin N) :
    let d := mu F L Z b i j *
      (mk F L Z b i j - min (mk F L Z false i j) (mk F L Z true i j))
    0 ≤ d ∧ d ≤ 1 ∧ d ≤ mk F L Z b i j ∧
      d ≤ ∑ k ∈ (Finset.univ.erase i).erase j,
        (pth_excess_delta F L Z i k + pth_excess_delta F L Z j k) := by
  have hmu : mu F L Z b i j ∈ Icc (0:ℝ) 1 := cap_mult_unit _ _ hp i j
  have hmk (a : Bool) : mk F L Z a i j ∈ Icc (0:ℝ) 1 :=
    pi_mark_unit _ _ hp _ ho.em_mem i j
  let m := fun a => mk F L Z a i j
  have hmin : min (m false) (m true) ≤ m b := by
    cases b
    · exact min_le_left _ _
    · exact min_le_right _ _
  have hd : 0 ≤ m b - min (m false) (m true) := sub_nonneg.mpr hmin
  have hm := mul_le_of_le_one_left hd hmu.2
  have he : m b - min (m false) (m true) ≤ m b :=
    sub_le_self _ (le_min (hmk false).1 (hmk true).1)
  have hdiff : m b - min (m false) (m true) ≤ |m false - m true| := by
    rw [min_def]
    split <;> cases b
    · simpa only [sub_self] using abs_nonneg (m false - m true)
    · rw [abs_sub_comm]
      exact le_abs_self _
    · exact le_abs_self _
    · simpa only [sub_self] using abs_nonneg (m false - m true)
  exact ⟨mul_nonneg hmu.1 hd, hm.trans (he.trans (hmk b).2), hm.trans he,
    hm.trans (hdiff.trans (pth_excess_mk F L Z hp ho i j))⟩

theorem pth_excess_both {N : ℕ} (F : Pred) (L : Restart N) (Z : ℝ → Config N)
    (U : Fin N → ℝ → Pos) (S : Finset (Fin N)) (b : Bool) (κ K e A B : ℝ)
    (hp : F.P.Ok) {Λ : ℝ} (ho : L.Ok F Λ)
    (hw : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → |pairWork F L Z U b i j| ≤
      A * ∑ z ∈ shells F.E N, Uw F L b (Z (L.I.from' b)) (yv F L Z U b) κ z
        (Icc L.I.b L.T') i j)
    (H : Fin N → Prop)
    (hh : ∀ i j, RegPair F L Z K e S i j → ∀ k, k ∉ S →
      0 < pth_excess_delta F L Z i k → H i)
    (hc : ∀ f : Fin N → Fin N → ℝ, (∀ i j, 0 ≤ f i j) →
      (∀ i ∈ S, ∀ j ∈ S, i ≠ j → f i j ≤
        A * ∑ z ∈ shells F.E N, Uw F L b (Z (L.I.from' b)) (yv F L Z U b) κ z
          (Icc L.I.b L.T') i j) →
      pth_total S (fun i _ => H i) f +
        pth_total S (fun i j => RegPair F L Z K e S i j ∧ 0 < S7.mk F L Z b i j)
          (fun i j => f i j * ∑ k ∈ (S.erase i).erase j, pth_excess_delta F L Z i k) ≤ B) :
    pth_total S (RegPair F L Z K e S) (pth_mark_cost F L Z U b) ≤ 2 * B := by
  let Q := RegPair F L Z K e S
  let P := fun i j => 0 < S7.mk F L Z b i j
  let f := fun i j => |pairWork F L Z U b i j|
  let row := fun i j => ∑ k ∈ (S.erase i).erase j, pth_excess_delta F L Z i k
  let cost := fun (g : Fin N → Fin N → ℝ) i j =>
    (if H i then g i j else 0) + (if P i j then g i j * row i j else 0)
  have hPf i j : P i j ↔ P j i := by
    simp only [P, S7.mk, cap_mark_symm (L.I.from' b) (Z (L.I.from' b)) L.Em i j]
  have hn i j : 0 ≤ f i j := abs_nonneg _
  have hδ i k : 0 ≤ pth_excess_delta F L Z i k := abs_nonneg _
  have hrow i j : 0 ≤ row i j := Finset.sum_nonneg fun k _ => hδ i k
  have hrestrict (i j) (hq : Q i j) (hi : ¬ H i) :
      row i j = ∑ k ∈ (Finset.univ.erase i).erase j, pth_excess_delta F L Z i k := by
    apply Finset.sum_subset <| Finset.erase_subset_erase _ <| Finset.erase_subset_erase _ <|
      Finset.subset_univ S
    intro k hk hnot
    have hk' : k ∉ S := by
      simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hk
      exact fun h => hnot (Finset.mem_erase.mpr ⟨hk.1, Finset.mem_erase.mpr ⟨hk.2,h⟩⟩)
    exact le_antisymm (le_of_not_gt fun h => hi (hh i j hq k hk' h)) (hδ i k)
  have hpoint (i j) (hq : Q i j) :
      pth_mark_cost F L Z U b i j ≤ cost f i j + cost (fun i j => f j i) j i := by
    obtain ⟨hd, hunit, hmk, hsum⟩ := pth_excess_mark_factor F L Z hp ho b i j
    let d := mu F L Z b i j *
      (S7.mk F L Z b i j - min (S7.mk F L Z false i j) (S7.mk F L Z true i j))
    change 0 ≤ d at hd
    change d ≤ 1 at hunit
    change d ≤ S7.mk F L Z b i j at hmk
    change d ≤ _ at hsum
    change d * f i j ≤ cost f i j + cost (fun i j => f j i) j i
    have hcap : d * f i j ≤ f i j := mul_le_of_le_one_left (hn i j) hunit
    have hci : 0 ≤ (if P i j then f i j * row i j else 0) := by
      split
      · exact mul_nonneg (hn i j) (hrow i j)
      · exact le_rfl
    have hcj : 0 ≤ (if P j i then f i j * row j i else 0) := by
      split
      · exact mul_nonneg (hn i j) (hrow j i)
      · exact le_rfl
    by_cases hi : H i <;> by_cases hj : H j <;> simp only [cost, hi, hj, ite_true, ite_false, zero_add]
    · linarith [hn i j]
    · linarith
    · linarith
    · by_cases hP : P i j
      · rw [ite_eq_left hP, ite_eq_left ((hPf i j).mp hP), ← mul_add, mul_comm d]
        refine mul_le_mul_of_nonneg_left (hsum.trans_eq ?_) (hn i j)
        rw [Finset.sum_add_distrib, hrestrict i j hq hi,
          hrestrict j i (pth_mult_reg_reverse F L Z S K e i j hq) hj]
        congr 2
        ext k
        simp only [Finset.mem_erase, Finset.mem_univ, and_true]
        exact and_comm
      · rw [ite_eq_right hP, ite_eq_right (mt (hPf i j).mpr hP), add_zero]
        exact mul_nonpos_of_nonpos_of_nonneg
          (hmk.trans (le_of_not_gt hP)) (hn i j)
  have hbudget (g : Fin N → Fin N → ℝ) (hg : ∀ i j, 0 ≤ g i j) :
      pth_total S Q (cost g) ≤
        pth_total S (fun i _ => H i) g +
          pth_total S (fun i j => Q i j ∧ P i j) (fun i j => g i j * row i j) := by
    dsimp only [cost]
    rw [pth_total_add, pth_omit_indicator S Q (fun i _ => H i) g,
      pth_omit_indicator S Q P (fun i j => g i j * row i j)]
    exact add_le_add (pth_total_restrict S _ _ g (fun _ _ h => h.2)
      (fun i _ j _ _ _ => hg i j)) le_rfl
  have hQ : (fun i j => Q j i) = Q := by
    funext i j
    exact propext ⟨pth_mult_reg_reverse F L Z S K e j i,
      pth_mult_reg_reverse F L Z S K e i j⟩
  have hreverse := pth_mult_reverse S Q (cost (fun i j => f j i))
  rw [hQ] at hreverse
  calc
    _ ≤ pth_total S Q (fun i j => cost f i j + cost (fun i j => f j i) j i) :=
      pth_total_mono S Q _ _ (fun i _ j _ _ => hpoint i j)
    _ = pth_total S Q (cost f) + pth_total S Q (cost (fun i j => f j i)) := by
      rw [pth_total_add, ← hreverse]
    _ ≤ 2 * B := by
      rw [two_mul]
      refine add_le_add ((hbudget f hn).trans (hc f hn hw))
        ((hbudget (fun i j => f j i) (fun i j => hn j i)).trans
          (hc _ (fun i j => hn j i) ?_))
      intro i hi j hj hij
      refine (hw j hj i hi hij.symm).trans_eq ?_
      exact congrArg (A * ·) (Finset.sum_congr rfl fun z _ =>
        pth_large_uw_symm F L Z U κ z b _ j i)

end ChaosF.Proofs
