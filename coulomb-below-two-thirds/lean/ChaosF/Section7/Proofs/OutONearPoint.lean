module

public import ChaosF.Section7.Proofs.OutONearPrice
public import ChaosF.Section7.Proofs.PthPropNear

/-! # Splitting the two near-price rows around a triple of labels -/

@[expose] public section
namespace ChaosF.Proofs

open S6 S7

private theorem out_o_near_pb_nonneg {N : ℕ} (I : Step N) (E : Env)
    (b : Bool) (x z : Phase) : 0 ≤ I.pb E b x z := by
  have hr : 0 ≤ I.pr E b x z := by
    apply Real.sInf_nonneg
    rintro _ ⟨t, _, rfl⟩
    exact (norm_nonneg _).trans (le_max_right _ _)
  have hu : 0 ≤ I.pu E b x z := (norm_nonneg _).trans (le_max_left _ _)
  exact div_nonneg (by unfold charge; positivity) (mul_nonneg hr hu)

private theorem out_o_near_row {N : ℕ} (F : Pred) (L : Restart N) (b : Bool)
    (Z : Config N) (S₀ : Finset (Fin N)) (Λ : ℝ) (i j k : Fin N)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (J K : Finset (Fin N))
    (hd : Disjoint J K)
    (hu : ∀ l, l ∈ J ∪ K ↔ l ≠ i ∧ l ≠ j ∧ l ≠ k)
    (hr : 0 < rr L) :
    scLam N * (∑ l ∈ (S₀.erase i).filter (fun l => L.I.pr F.E b (Z i) (Z l) ≤ Λ * rr L),
      bn F L b Z S₀ i l) ≤
      out_o_near F L b J (max 1 Λ) Z (Z i) + out_o_near F L b K (max 1 Λ) Z (Z i) +
        scLam N * (bn F L b Z S₀ i j + bn F L b Z S₀ i k) := by
  classical
  let B := bn F L b Z S₀ i
  let Q (l : Fin N) := L.I.pr F.E b (Z i) (Z l) ≤ Λ * rr L
  let A (l : Fin N) := if Q l then B l else 0
  let W (l : Fin N) := if L.I.pr F.E b (Z i) (Z l) ≤ max 1 Λ * rr L then
    L.I.pb F.E b (Z i) (Z l) else 0
  have hp (l : Fin N) := out_o_near_pb_nonneg L.I F.E b (Z i) (Z l)
  have hB (l : Fin N) : 0 ≤ B l := by unfold B bn; split <;> first | exact hp l | exact le_rfl
  have hA (l : Fin N) : 0 ≤ A l := by unfold A; split <;> first | exact hB l | exact le_rfl
  have hAB (l : Fin N) : A l ≤ B l := by unfold A; split <;> first | exact le_rfl | exact hB l
  have hAW (l : Fin N) : A l ≤ W l := by
    by_cases h : Q l
    · have hh : L.I.pr F.E b (Z i) (Z l) ≤ max 1 Λ * rr L :=
        h.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hr.le)
      simp only [A, W, ite_eq_left h, ite_eq_left hh]
      unfold B bn
      split <;> first | exact le_rfl | exact hp l
    · have hh : 0 ≤ W l := by unfold W; split <;> first | exact hp l | exact le_rfl
      simpa [A,h] using hh
  have hset : Finset.univ.erase i = insert j (insert k (J ∪ K)) := by
    ext l
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_insert, hu]
    constructor
    · intro h
      by_cases hj : l = j
      · exact Or.inl hj
      · by_cases hk : l = k
        · exact Or.inr (Or.inl hk)
        · exact Or.inr (Or.inr ⟨h,hj,hk⟩)
    · rintro (rfl | rfl | h)
      · exact hij.symm
      · exact hik.symm
      · exact h.1
  have hj : j ∉ insert k (J ∪ K) := by
    simp [hu, hjk]
  have hk : k ∉ J ∪ K := fun h => (hu k |>.mp h).2.2 rfl
  have h₁ : (∑ l ∈ (S₀.erase i).filter Q, B l) ≤ ∑ l ∈ Finset.univ.erase i, A l := by
    rw [Finset.sum_filter]
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.erase_subset_erase _ (Finset.subset_univ _)) (fun l _ _ => hA l)
  have h₂ : (∑ l ∈ Finset.univ.erase i, A l) ≤
      (∑ l ∈ J, W l) + (∑ l ∈ K, W l) + (B j + B k) := by
    rw [hset, Finset.sum_insert hj, Finset.sum_insert hk, Finset.sum_union hd]
    linarith [hAB j, hAB k, Finset.sum_le_sum (fun l (_ : l ∈ J) => hAW l),
      Finset.sum_le_sum (fun l (_ : l ∈ K) => hAW l)]
  have hlam : 0 ≤ scLam N := Real.rpow_nonneg (Nat.cast_nonneg _) _
  refine (mul_le_mul_of_nonneg_left (h₁.trans h₂) hlam).trans_eq ?_
  change scLam N * (_ + _ + _) =
    scLam N * (∑ l ∈ J, W l) + scLam N * (∑ l ∈ K, W l) + scLam N * (B j + B k)
  ring

theorem out_o_near_point {N : ℕ} (F : Pred) (L : Restart N) (b : Bool) (Z : Config N)
    (S₀ : Finset (Fin N)) (Λ : ℝ) (i j k : Fin N) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (J K : Finset (Fin N)) (hd : Disjoint J K)
    (hu : J ∪ K = ((Finset.univ.erase i).erase j).erase k) (_hh : 0 < L.I.h) (hr : 0 < rr L) :
    scLam N * ((∑ l ∈ (S₀.erase i).filter (fun l => L.I.pr F.E b (Z i) (Z l) ≤ Λ * rr L),
      bn F L b Z S₀ i l) + ∑ l ∈ (S₀.erase k).filter (fun l => L.I.pr F.E b (Z k) (Z l) ≤ Λ * rr L),
      bn F L b Z S₀ k l) ≤
      out_o_near F L b J (max 1 Λ) Z (Z i) + out_o_near F L b J (max 1 Λ) Z (Z k) +
        (out_o_near F L b K (max 1 Λ) Z (Z i) + out_o_near F L b K (max 1 Λ) Z (Z k)) +
        scLam N*(bn F L b Z S₀ i j + 2*(bn F L b Z S₀ i k + bn F L b Z S₀ j k)) := by
  classical
  have hm (l : Fin N) : l ∈ J ∪ K ↔ l ≠ i ∧ l ≠ j ∧ l ≠ k := by
    rw [hu]
    simp only [Finset.mem_erase, Finset.mem_univ, and_true]
    tauto
  have hm' (l : Fin N) : l ∈ J ∪ K ↔ l ≠ k ∧ l ≠ i ∧ l ≠ j := by rw [hm]; tauto
  have h₁ := out_o_near_row F L b Z S₀ Λ i j k hij hik hjk J K hd hm hr
  have h₂ := out_o_near_row F L b Z S₀ Λ k i j hik.symm hjk.symm hij J K hd hm' hr
  have hnb : 0 ≤ bn F L b Z S₀ j k := by
    unfold bn
    split
    · exact out_o_near_pb_nonneg L.I F.E b (Z j) (Z k)
    · exact le_rfl
  have hlam : 0 ≤ scLam N := Real.rpow_nonneg (Nat.cast_nonneg _) _
  rw [pth_prop_bn_symm F L b Z S₀ k i, pth_prop_bn_symm F L b Z S₀ k j] at h₂
  rw [mul_add]
  linarith only [h₁,h₂,mul_nonneg hlam hnb]

end ChaosF.Proofs
