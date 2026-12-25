module

public import ChaosF.Section3.Proofs.LnSA

@[expose] public section

namespace ChaosF.Proofs

variable {ι : Type*} [DecidableEq ι]

lemma sb_ord (A : Finset ι) (g : ι → ι → ι → ℝ) :
    ∑ i ∈ A, ∑ l ∈ A, ∑ j ∈ A, g i l j = ∑ i ∈ A, ∑ j ∈ A, ∑ l ∈ A, g i l j :=
  Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)

lemma sb_rev (A : Finset ι) (g : ι → ι → ι → ℝ) :
    ∑ i ∈ A, ∑ l ∈ A, ∑ j ∈ A, g j l i = ∑ i ∈ A, ∑ l ∈ A, ∑ j ∈ A, g i l j := by
  calc ∑ i ∈ A, ∑ l ∈ A, ∑ j ∈ A, g j l i = ∑ i ∈ A, ∑ j ∈ A, ∑ l ∈ A, g j l i := sb_ord A _
    _ = ∑ j ∈ A, ∑ i ∈ A, ∑ l ∈ A, g j l i := Finset.sum_comm
    _ = ∑ j ∈ A, ∑ l ∈ A, ∑ i ∈ A, g j l i :=
        Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
    _ = ∑ i ∈ A, ∑ l ∈ A, ∑ j ∈ A, g i l j := rfl

lemma sb_cyc (A : Finset ι) (g : ι → ι → ι → ℝ) :
    ∑ i ∈ A, ∑ l ∈ A, ∑ j ∈ A, g j i l = ∑ i ∈ A, ∑ l ∈ A, ∑ j ∈ A, g i l j :=
  (sb_ord A (fun i l j => g j i l)).trans Finset.sum_comm

lemma sb_theta (A : Finset ι) (c : ι → ℝ) (p : ι → ι → ι → ℝ) (u : ι → ι → ℝ) (V e4 : ℝ)
    (hc : ∀ a, 0 ≤ c a) (hsym : ∀ a b d, p a b d = p b a d) (hp : ∀ a b d, 0 ≤ p a b d)
    (hratio : ∀ a b, u a b ≤ V → c b ≤ e4 * c a) (he4 : 0 ≤ e4) :
    ∑ i ∈ A, ∑ l ∈ A, ∑ j ∈ A,
        (if (i ≠ j ∧ i ≠ l ∧ j ≠ l) ∧ u i l ≤ V then
          c j * c l * (p i l j + p l j i + p i j l) else 0)
      ≤ (2 + e4) * ∑ i ∈ A, ∑ l ∈ A, ∑ j ∈ A,
          (if i ≠ j ∧ i ≠ l ∧ j ≠ l then c j * c i * p i l j else 0) := by
  set G : ι → ι → ι → ℝ := fun a b d => if a ≠ d ∧ a ≠ b ∧ d ≠ b then c d * c a * p a b d else 0
    with hG
  have hP : ∑ i ∈ A, ∑ l ∈ A, ∑ j ∈ A,
      (if i ≠ j ∧ i ≠ l ∧ j ≠ l then c j * c i * p i l j else 0)
      = ∑ i ∈ A, ∑ l ∈ A, ∑ j ∈ A, G i l j := rfl
  have T1 : ∑ i ∈ A, ∑ l ∈ A, ∑ j ∈ A,
      (if i ≠ j ∧ i ≠ l ∧ j ≠ l then c j * c l * p i l j else 0)
      = ∑ i ∈ A, ∑ l ∈ A, ∑ j ∈ A, G i l j := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ =>
      Finset.sum_congr rfl (fun d _ => ?_)))
    simp only [hG]
    split_ifs <;> (try rw [hsym]) <;> (try ring) <;> (try tauto)
  have T3 : ∑ i ∈ A, ∑ l ∈ A, ∑ j ∈ A,
      (if i ≠ j ∧ i ≠ l ∧ j ≠ l then c j * c l * p i j l else 0)
      = ∑ i ∈ A, ∑ l ∈ A, ∑ j ∈ A, G i l j := by
    rw [← sb_cyc A G]
    refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ =>
      Finset.sum_congr rfl (fun d _ => ?_)))
    simp only [hG]
    split_ifs <;> (try rw [hsym]) <;> (try ring) <;> (try tauto)
  have T2 : ∑ i ∈ A, ∑ l ∈ A, ∑ j ∈ A,
      (if i ≠ j ∧ i ≠ l ∧ j ≠ l then c j * c i * p l j i else 0)
      = ∑ i ∈ A, ∑ l ∈ A, ∑ j ∈ A, G i l j := by
    rw [← sb_rev A G]
    refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ =>
      Finset.sum_congr rfl (fun d _ => ?_)))
    simp only [hG]
    split_ifs <;> (try rw [hsym]) <;> (try ring) <;> (try tauto)
  have pw : ∀ i l j, (if (i ≠ j ∧ i ≠ l ∧ j ≠ l) ∧ u i l ≤ V then
      c j * c l * (p i l j + p l j i + p i j l) else 0)
      ≤ (if i ≠ j ∧ i ≠ l ∧ j ≠ l then c j * c l * p i l j else 0)
        + e4 * (if i ≠ j ∧ i ≠ l ∧ j ≠ l then c j * c i * p l j i else 0)
        + (if i ≠ j ∧ i ≠ l ∧ j ≠ l then c j * c l * p i j l else 0) := by
    intro i l j
    by_cases h : i ≠ j ∧ i ≠ l ∧ j ≠ l
    · by_cases hu : u i l ≤ V
      · rw [if_pos ⟨h, hu⟩, if_pos h, if_pos h, if_pos h]
        have hr := hratio i l hu
        have k := mul_le_mul_of_nonneg_right hr (mul_nonneg (hc j) (hp l j i))
        nlinarith [k, hc j, hc l, hp i l j, hp i j l]
      · rw [if_neg (fun hh => hu hh.2), if_pos h, if_pos h, if_pos h]
        have n1 := mul_nonneg (mul_nonneg (hc j) (hc l)) (hp i l j)
        have n2 := mul_nonneg he4 (mul_nonneg (mul_nonneg (hc j) (hc i)) (hp l j i))
        have n3 := mul_nonneg (mul_nonneg (hc j) (hc l)) (hp i j l)
        linarith
    · rw [if_neg (fun hh => h hh.1), if_neg h, if_neg h, if_neg h]
      simp
  calc _ ≤ ∑ i ∈ A, ∑ l ∈ A, ∑ j ∈ A,
        ((if i ≠ j ∧ i ≠ l ∧ j ≠ l then c j * c l * p i l j else 0)
        + e4 * (if i ≠ j ∧ i ≠ l ∧ j ≠ l then c j * c i * p l j i else 0)
        + (if i ≠ j ∧ i ≠ l ∧ j ≠ l then c j * c l * p i j l else 0)) :=
        Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun l _ =>
          Finset.sum_le_sum (fun j _ => pw i l j)))
    _ = (∑ i ∈ A, ∑ l ∈ A, ∑ j ∈ A, (if i ≠ j ∧ i ≠ l ∧ j ≠ l then c j * c l * p i l j else 0))
        + e4 * (∑ i ∈ A, ∑ l ∈ A, ∑ j ∈ A, (if i ≠ j ∧ i ≠ l ∧ j ≠ l then c j * c i * p l j i else 0))
        + (∑ i ∈ A, ∑ l ∈ A, ∑ j ∈ A, (if i ≠ j ∧ i ≠ l ∧ j ≠ l then c j * c l * p i j l else 0)) := by
        simp only [Finset.sum_add_distrib, Finset.mul_sum]
    _ = (2 + e4) * ∑ i ∈ A, ∑ l ∈ A, ∑ j ∈ A,
          (if i ≠ j ∧ i ≠ l ∧ j ≠ l then c j * c i * p i l j else 0) := by
        rw [T1, T2, T3, hP]; ring

end ChaosF.Proofs
