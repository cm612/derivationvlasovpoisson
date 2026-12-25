module

public import ChaosF.Section9.LongDefs
public import RepulsiveChaos.Likelihood.TransportProof

/-! # Comparison of pair work on nested label sets -/

@[expose] public section

namespace ChaosF.Proofs

open S9 Set Classical

theorem lngB_compare_pair {N : ℕ} (_hN : 2 ≤ N) {pad Cf cf : ℝ} (E : Env)
    (hE : E.Good pad Cf cf) {t : ℝ} (ht : t ∈ Icc 0 E.T) (Z : Config N) (i j : Fin N) :
    |charge N * pairScore E.f (E.K N) t (Z i) (Z j)| ≤ 2 * Cf * Fω E Z i j := by
  have hpad : t ∈ paddedWindow E.T pad :=
    ⟨by linarith [ht.1, hE.data.pad_pos], by linarith [ht.2, hE.data.pad_pos]⟩
  have hscore (z : Phase) : ‖score E.f t z‖ ≤ Cf := by
    have hb := hE.data.field_score_derivatives t hpad z 0 (by norm_num)
    simp only [norm_iteratedFDeriv_zero] at hb
    exact (le_add_of_nonneg_left (norm_nonneg _)).trans hb
  let R := ‖(Z i).1 - (Z j).1‖ + ‖(Z i).2 - (Z j).2‖
  have hCf : 0 ≤ Cf := hE.data.C_pos.le
  have hdiff : ‖score E.f t (Z i) - score E.f t (Z j)‖ ≤ 2 * Cf * min 1 R := by
    rw [mul_min_of_nonneg _ _ (by positivity : 0 ≤ 2 * Cf), min_def]
    split
    · rw [mul_one]
      exact (norm_sub_le _ _).trans (by linarith [hscore (Z i), hscore (Z j)])
    · have hlip := RepulsiveChaos.shell_score_lip hE.data.toRepulsive hpad (Z i) (Z j)
      have hsum : ‖Z i - Z j‖ ≤ R := by
        rw [Prod.norm_def, Prod.fst_sub, Prod.snd_sub]
        exact max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _))
      refine (hlip.trans (mul_le_mul_of_nonneg_left hsum hCf)).trans ?_
      nlinarith [mul_nonneg hCf (show 0 ≤ R by unfold R; positivity)]
  have hq : 0 ≤ charge N := by unfold charge; positivity
  rw [abs_mul, abs_of_nonneg hq]
  unfold pairScore Fω
  exact (mul_le_mul_of_nonneg_left
    ((abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hdiff (norm_nonneg _))) hq).trans_eq
      (by unfold R; ring)

theorem lngB_compare_subset {N : ℕ} (hN : 2 ≤ N) {pad Cf cf : ℝ} (E : Env)
    (hE : E.Good pad Cf cf) {t : ℝ} (ht : t ∈ Icc 0 E.T) (Z : Config N)
    (A B : Finset (Fin N)) (hAB : A ⊆ B) :
    |charge N * pairSum B (pairScore E.f (E.K N) t) Z -
      charge N * pairSum A (pairScore E.f (E.K N) t) Z| ≤
      2 * Cf * ∑ i ∈ B, ∑ j ∈ B.filter (fun j => i < j ∧ ¬ (i ∈ A ∧ j ∈ A)), Fω E Z i j := by
  let w := fun i j => charge N * pairScore E.f (E.K N) t (Z i) (Z j)
  let old := fun i : Fin N => ∑ j ∈ (B.filter (fun j => i < j)).filter (fun j => i ∈ A ∧ j ∈ A), w i j
  let new := fun i : Fin N => ∑ j ∈ B.filter (fun j => i < j ∧ ¬ (i ∈ A ∧ j ∈ A)), w i j
  have hA : (∑ i ∈ A, ∑ j ∈ A.filter (fun j => i < j), w i j) = ∑ i ∈ B, old i := by
    calc
      _ = ∑ i ∈ A, old i := by
        refine Finset.sum_congr rfl fun i hi => Finset.sum_congr ?_ (fun _ _ => rfl)
        ext j
        simp only [Finset.mem_filter, hi, true_and]
        exact ⟨fun h => ⟨⟨hAB h.1, h.2⟩, h.1⟩, fun h => ⟨h.2, h.1.2⟩⟩
      _ = _ := Finset.sum_subset hAB (fun i _ hi => by simp [old, hi])
  have hB : (∑ i ∈ B, ∑ j ∈ B.filter (fun j => i < j), w i j) =
      (∑ i ∈ B, old i) + (∑ i ∈ B, new i) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold old new
    have he : (B.filter (fun j => i < j ∧ ¬ (i ∈ A ∧ j ∈ A))) =
        (B.filter (fun j => i < j)).filter (fun j => ¬ (i ∈ A ∧ j ∈ A)) := by
      ext j
      simp only [Finset.mem_filter, and_assoc]
    rw [he, Finset.sum_filter_add_sum_filter_not]
  unfold pairSum
  simp only [Finset.mul_sum]
  change |(∑ i ∈ B, ∑ j ∈ B.filter (fun j => i < j), w i j) -
    (∑ i ∈ A, ∑ j ∈ A.filter (fun j => i < j), w i j)| ≤ _
  rw [hA, hB, add_sub_cancel_left]
  calc
    _ ≤ ∑ i ∈ B, ∑ j ∈ B.filter (fun j => i < j ∧ ¬ (i ∈ A ∧ j ∈ A)), |w i j| :=
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ i ∈ B, ∑ j ∈ B.filter (fun j => i < j ∧ ¬ (i ∈ A ∧ j ∈ A)), 2 * Cf * Fω E Z i j :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => lngB_compare_pair hN E hE ht Z i j
    _ = _ := by simp only [Finset.mul_sum]

end ChaosF.Proofs
