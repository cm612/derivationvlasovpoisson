module

public import ChaosF.Section7.Proofs.MatrixSelectedSums

@[expose] public section
namespace ChaosF.Proofs
open Finset Classical

/-- Expand one matrix row by separating the three selected labels from the fresh sources. -/
theorem out_o_mat_det_point {V : Type*} [DecidableEq V]
    (S₀ : Finset V) (B P : V → V → ℝ) (sl : V → ℝ)
    (K C U H M D G : ℝ) (hK : 0 ≤ K) (hC : 0 ≤ C) (hU : 0 ≤ U) (hH : 0 ≤ H)
    (hM : 0 ≤ M)
    (hB : ∀ x y, 0 ≤ B x y) (hBM : ∀ x y, x ∈ S₀ → y ∈ S₀ → x ≠ y → B x y ≤ M)
    (hP : ∀ x y, 0 ≤ P x y) (hPs : ∀ x y, P x y = P y x) (hPdiag : ∀ x, P x x = 0)
    (i j k m : V) (hi : i ∈ S₀) (hj : j ∈ S₀) (hk : k ∈ S₀)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (hm : m = i ∨ m = k)
    (hsl : ∀ x ∈ S₀, sl x ≤ K * (C + ∑ l ∈ S₀.erase x, P x l))
    (hcap : ∀ x ∈ S₀, sl x ≤ K * U)
    (hrow : ∑ l ∈ S₀.erase m, B m l ≤ D)
    (hcapped : ∑ l ∈ S₀.erase m, B m l ≤ M * K)
    (hold : ∑ l ∈ ({i,j,k} : Finset V).erase m, B m l ≤ G) :
    let A := ((S₀.erase i).erase j).erase k
    H * sl m + ∑ l ∈ S₀.erase m, B m l * (sl m + sl l) ≤ K *
      (H * C + 2 * C * D + (H + M*K) * (∑ l ∈ S₀.erase m, P m l) +
        2 * U * G + M * (∑ l ∈ A, (P i l + P j l + P k l)) +
        ∑ l ∈ A, ∑ n ∈ A.erase l, B m l * P l n) := by
  intro A
  let T : Finset V := {i,j,k}
  let R := fun x => ∑ l ∈ S₀.erase x, P x l
  have hmT : m ∈ T := by rcases hm with rfl | rfl <;> simp [T]
  have hT : T ⊆ S₀ := by simpa only [T, insert_subset_iff, singleton_subset_iff] using And.intro hi (And.intro hj hk)
  have hmS := hT hmT
  have hA : A = S₀ \ T := by
    ext x
    simp only [A, T, mem_erase, mem_sdiff, mem_insert, mem_singleton]
    tauto
  have hAs : A ⊆ S₀.erase m := by
    rw [hA]
    intro l hl
    exact mem_erase.mpr ⟨fun e => (mem_sdiff.mp hl).2 (e.symm ▸ hmT), (mem_sdiff.mp hl).1⟩
  have hTs : T.erase m ⊆ S₀.erase m := fun l hl =>
    mem_erase.mpr ⟨(mem_erase.mp hl).1, hT (mem_erase.mp hl).2⟩
  have hPart : (S₀.erase m) \ (T.erase m) = A := by
    ext x
    rw [hA]
    simp only [mem_erase, mem_sdiff]
    constructor
    · rintro ⟨⟨hne, hx⟩, ht⟩
      exact ⟨hx, fun h => ht ⟨hne, h⟩⟩
    · rintro ⟨hx, ht⟩
      exact ⟨⟨fun he => ht (he.symm ▸ hmT), hx⟩, fun h => ht h.2⟩
  have hR (x : V) : 0 ≤ R x := sum_nonneg fun l _ => hP x l
  have hOld : ∑ l ∈ T.erase m, B m l * (sl m + sl l) ≤ K * (2 * U * G) := by
    calc
      _ ≤ ∑ l ∈ T.erase m, B m l * (K*U + K*U) := sum_le_sum fun l hl =>
        mul_le_mul_of_nonneg_left (add_le_add (hcap m hmS) (hcap l ((mem_erase.mp (hTs hl)).2))) (hB _ _)
      _ = (K*U + K*U) * (∑ l ∈ T.erase m, B m l) := by rw [Finset.mul_sum]; apply sum_congr rfl; intro l hl; ring
      _ ≤ (K*U + K*U) * G := mul_le_mul_of_nonneg_left hold (by positivity)
      _ = _ := by ring
  have hNew : ∑ l ∈ A, B m l * (sl m + sl l) ≤
      K * (2 * C * D + (M*K) * R m + ∑ l ∈ A, B m l * R l) := by
    have hsum : ∑ l ∈ A, B m l ≤ ∑ l ∈ S₀.erase m, B m l :=
      sum_le_sum_of_subset_of_nonneg hAs fun l _ _ => hB _ _
    calc
      _ ≤ ∑ l ∈ A, B m l * (K*(C+R m) + K*(C+R l)) := sum_le_sum fun l hl =>
        mul_le_mul_of_nonneg_left (add_le_add (hsl m hmS) (hsl l ((mem_erase.mp (hAs hl)).2))) (hB _ _)
      _ = K * (2*C*(∑ l ∈ A, B m l) + R m*(∑ l ∈ A, B m l) + ∑ l ∈ A, B m l * R l) := by
        trans ∑ l ∈ A, K * (2*C*B m l + R m*B m l + B m l * R l)
        · exact sum_congr rfl fun l _ => by ring
        · simp only [Finset.mul_sum, mul_add, Finset.sum_add_distrib]
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ hK
        have hb := mul_le_mul_of_nonneg_left (hsum.trans hrow) (show 0 ≤ 2*C by positivity)
        have hc := (mul_le_mul_of_nonneg_left (hsum.trans hcapped) (hR m)).trans_eq (mul_comm _ _)
        exact add_le_add (add_le_add hb hc) (le_refl _)
  have hFresh : ∑ l ∈ A, B m l * R l ≤
      M * (∑ l ∈ A, (P i l + P j l + P k l)) +
        ∑ l ∈ A, ∑ n ∈ A.erase l, B m l * P l n := by
    have he (l : V) (hl : l ∈ A) : R l = (∑ n ∈ T, P l n) + ∑ n ∈ A.erase l, P l n := by
      unfold R
      calc
        _ = ∑ n ∈ S₀, P l n := by
          rw [← sum_erase_add _ _ ((mem_erase.mp (hAs hl)).2), hPdiag, add_zero]
        _ = (∑ n ∈ A, P l n) + ∑ n ∈ T, P l n := by rw [hA, sum_sdiff hT]
        _ = _ := by rw [← sum_erase_add _ _ hl, hPdiag, add_zero, add_comm]
    rw [sum_congr rfl (fun l hl => congrArg (B m l * ·) (he l hl))]
    simp_rw [mul_add, sum_add_distrib]
    have hsplit : M * ((∑ l ∈ A, P i l) + (∑ l ∈ A, P j l) + (∑ l ∈ A, P k l)) =
        ∑ l ∈ A, M * (P i l + P j l + P k l) := by
      simp only [mul_add, Finset.mul_sum, sum_add_distrib]
    rw [hsplit]
    have ha : (∑ l ∈ A, B m l * ∑ n ∈ T, P l n) ≤ ∑ l ∈ A, M * (P i l + P j l + P k l) := by
      apply sum_le_sum
      intro l hl
      have h := mem_erase.mp (hAs hl)
      rw [show (∑ n ∈ T, P l n) = P i l + P j l + P k l by
        simp [T, hij, hik, hjk, hPs l, add_assoc]]
      exact mul_le_mul_of_nonneg_right (hBM m l hmS h.2 h.1.symm)
        (add_nonneg (add_nonneg (hP _ _) (hP _ _)) (hP _ _))
    exact add_le_add ha (le_of_eq (sum_congr rfl fun l _ => Finset.mul_sum _ _ _))
  have hSelf := mul_le_mul_of_nonneg_left (hsl m hmS) hH
  have hNew' := hNew.trans (mul_le_mul_of_nonneg_left (add_le_add (le_refl (2*C*D + M*K*R m)) hFresh) hK)
  rw [← sum_sdiff hTs, hPart]
  change _ ≤ K * (H*C + 2*C*D + (H+M*K)*R m + 2*U*G +
    M * (∑ l ∈ A, (P i l + P j l + P k l)) + ∑ l ∈ A, ∑ n ∈ A.erase l, B m l * P l n)
  nlinarith only [hSelf, hOld, hNew']

end ChaosF.Proofs
