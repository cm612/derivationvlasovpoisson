module

public import ChaosF.Section7.Proofs.OutOMatGap
public import ChaosF.Section7.Proofs.PdoA
public import ChaosF.Section7.Proofs.OutOMatFive

@[expose] public section
namespace ChaosF.Proofs
open Set S6 S7 Classical

theorem out_o_mat_det_dev {N : ℕ} (F : Pred) (L : Restart N) (b : Bool) (Z : Config N)
    (Λ Λ₀ K : ℝ) (hΛ : 0 ≤ Λ) (hΛK : Λ ≤ K) (hΛ₀K : Λ₀ ≤ K)
    (hq : 0 ≤ charge N) (hZ₀ : 0 < scZ0 N)
    (hbase : 0 ≤ L.I.h * (L.I.h + a0 L.I.d N))
    (S₀ : Finset (Fin N)) (hlist : RList F L b Z Λ S₀)
    (hp : L.I.Prices F.E b Λ₀ S₀ Z) (sl : Fin N → ℝ) (hs : DevBound F L b Z Λ S₀ sl)
    (i : Fin N) (hi : i ∈ S₀) :
    sl i ≤ K * (L.I.h * (L.I.h + a0 L.I.d N) + K*(charge N/scZ0 N) +
      ∑ l ∈ S₀.erase i, if i = l then 0 else out_o_mat_near F L b (Z i) (Z l)) := by
  let A := (S₀.erase i).filter fun l => L.I.near F.E b (Z i) (Z l) ∧ rr L < L.I.pr F.E b (Z i) (Z l)
  let P := fun l => if i = l then 0 else out_o_mat_near F L b (Z i) (Z l)
  have hP (l : Fin N) : 0 ≤ P l := by unfold P; split; exact le_rfl; exact out_o_mat_near_nonneg ..
  have hA : (A.card : ℝ) ≤ K := by
    apply le_trans _ ((hp.degree i hi).trans hΛ₀K)
    exact_mod_cast Finset.card_le_card (show A ⊆ (S₀.erase i).filter (fun l => L.I.near F.E b (Z i) (Z l)) from
      fun l hl => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hl).1, (Finset.mem_filter.mp hl).2.1⟩)
  have hD : 0 ≤ charge N/scZ0 N := div_nonneg hq hZ₀.le
  have hh : ∑ l ∈ S₀.erase i, bn F L b Z S₀ i l ≤
      (∑ l ∈ S₀.erase i, P l) + K*(charge N/scZ0 N) := by
    calc
      _ ≤ ∑ l ∈ S₀.erase i, (P l + if l ∈ A then charge N/scZ0 N else 0) := by
        apply Finset.sum_le_sum
        intro l hl
        obtain ⟨hli, hl₀⟩ := Finset.mem_erase.mp hl
        by_cases hn : L.I.near F.E b (Z i) (Z l)
        · rw [show bn F L b Z S₀ i l = L.I.pb F.E b (Z i) (Z l) by simp [bn, S7.Ne, hi, hl₀, hli.symm, hn]]
          by_cases hle : L.I.pr F.E b (Z i) (Z l) ≤ rr L
          · simp only [P, hli.symm, if_false, out_o_mat_near, hle, if_true]
            exact le_add_of_nonneg_right (by split <;> positivity)
          · have hm : l ∈ A := Finset.mem_filter.mpr ⟨hl, hn, lt_of_not_ge hle⟩
            rw [if_pos hm]
            exact (out_o_mat_gap_price F L b Z Λ S₀ hq hZ₀ hlist i l hi hl₀ hli.symm (le_of_lt (lt_of_not_ge hle))).trans
              (le_add_of_nonneg_left (hP l))
        · rw [show bn F L b Z S₀ i l = 0 by simp [bn, S7.Ne, hn]]
          exact add_nonneg (hP l) (by split <;> positivity)
      _ = (∑ l ∈ S₀.erase i, P l) + (A.card : ℝ)*(charge N/scZ0 N) := by
        rw [Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        rw [show (S₀.erase i).filter (fun l => l ∈ A) = A from by
          ext l
          simp only [A, Finset.mem_filter]
          tauto]
      _ ≤ _ := add_le_add (le_refl _) (mul_le_mul_of_nonneg_right hA hD)
  have hpos : 0 ≤ L.I.h*(L.I.h+a0 L.I.d N) + K*(charge N/scZ0 N) + ∑ l ∈ S₀.erase i, P l :=
    add_nonneg (add_nonneg hbase (mul_nonneg (hΛ.trans hΛK) hD)) (Finset.sum_nonneg fun l _ => hP l)
  refine (hs.edges i hi).trans (mul_le_mul hΛK ?_ (add_nonneg hbase (Finset.sum_nonneg fun l _ => pdo_bn_nonneg F L b Z S₀ i l)) (hΛ.trans hΛK))
  change _ ≤ L.I.h*(L.I.h+a0 L.I.d N) + K*(charge N/scZ0 N) + ∑ l ∈ S₀.erase i, P l
  linarith only [hh]

theorem out_o_mat_det_near_row {N : ℕ} (F : Pred) (L : Restart N) (b : Bool) (Z : Config N)
    (S₀ : Finset (Fin N)) (hr : rr L ≤ dPlus L.I.h N) (i : Fin N) (hi : i ∈ S₀) :
    (∑ l ∈ S₀.erase i, if i = l then 0 else out_o_mat_near F L b (Z i) (Z l)) =
      ∑ l ∈ (S₀.erase i).filter (fun l => L.I.pr F.E b (Z i) (Z l) ≤ 1 * rr L), bn F L b Z S₀ i l := by
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro l hl
  obtain ⟨hne, hl₀⟩ := Finset.mem_erase.mp hl
  by_cases hb : L.I.pr F.E b (Z i) (Z l) ≤ rr L
  · have hn : L.I.near F.E b (Z i) (Z l) := hb.trans hr
    simp [out_o_mat_near, bn, S7.Ne, hi, hl₀, hne.symm, hn, hb]
  · simp [out_o_mat_near, hne.symm, hb]

end ChaosF.Proofs
