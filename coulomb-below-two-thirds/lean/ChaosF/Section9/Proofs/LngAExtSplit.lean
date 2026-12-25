module

public import ChaosF.Section3.Proofs.RegBasicSum

/-! # Pointwise splitting of the long exterior sum -/

@[expose] public section

namespace ChaosF.Proofs

open Classical

private noncomputable def extWeight (p : Prop) (v : ℝ) : ℝ :=
  @ite ℝ p (Classical.propDecidable p) v 0

private lemma lngA_ext_expand {N : ℕ} (S : Finset (Fin N)) (P : Fin N → Fin N → Prop)
    [DecidableRel P] (F : Fin N → Fin N → ℝ) :
    (∑ i ∈ S, ∑ j ∈ Finset.univ.filter (P i), F i j) =
      ∑ i : Fin N, ∑ j : Fin N, extWeight (i ∈ S ∧ P i j) (F i j) := by
  conv_lhs => rw [← Finset.filter_univ_mem S]
  simp only [Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : i ∈ S
  · rw [ite_eq_left hi]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : P i j <;> simp [extWeight, hi, hj]
  · simp [extWeight, hi]

theorem lngA_ext_split {N : ℕ} (A B U : Finset (Fin N)) (hAB : A ⊆ B)
    (F : Fin N → Fin N → ℝ) (hn : ∀ i j, 0 ≤ F i j) (hs : ∀ i j, F i j = F j i)
    (P Q R : Fin N → Fin N → Prop) [DecidableRel P] [DecidableRel Q] [DecidableRel R]
    (hp : ∀ i ∈ A, ∀ j ∉ A, P i j → Q j i)
    (hr : ∀ i ∈ A, ∀ j ∉ A, P i j → R i j) :
    (∑ i ∈ A, ∑ j ∈ Finset.univ.filter (fun j => j ∉ A ∧ P i j), F i j) ≤
      (∑ i ∈ U \ A, ∑ j ∈ Finset.univ.filter (fun j => Q i j), F i j) +
      (∑ i ∈ U, ∑ j ∈ Finset.univ.filter (fun j => j ∉ U), F i j) +
      (∑ i ∈ B \ U, ∑ j ∈ Finset.univ.filter (fun j => j ∉ U ∧ R i j), F i j) := by
  rw [lngA_ext_expand A (fun i j => j ∉ A ∧ P i j),
    lngA_ext_expand (U \ A) Q, lngA_ext_expand U (fun _ j => j ∉ U),
    lngA_ext_expand (B \ U) (fun i j => j ∉ U ∧ R i j)]
  have hswap : (∑ i : Fin N, ∑ j : Fin N, extWeight (i ∈ U \ A ∧ Q i j) (F i j)) =
      ∑ i : Fin N, ∑ j : Fin N, extWeight (j ∈ U \ A ∧ Q j i) (F i j) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hs j i]
  rw [hswap]
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  have hnon (p : Prop) : 0 ≤ extWeight p (F i j) := by
    unfold extWeight
    split_ifs
    · exact hn i j
    · exact le_rfl
  by_cases h : i ∈ A ∧ j ∉ A ∧ P i j
  · obtain ⟨hi, hj, hij⟩ := h
    have hleft : extWeight (i ∈ A ∧ j ∉ A ∧ P i j) (F i j) = F i j := by
      simp [extWeight, hi, hj, hij]
    rw [hleft]
    by_cases hjU : j ∈ U
    · have hc : j ∈ U \ A ∧ Q j i := ⟨Finset.mem_sdiff.mpr ⟨hjU, hj⟩, hp i hi j hj hij⟩
      rw [show extWeight (j ∈ U \ A ∧ Q j i) (F i j) = F i j by simp [extWeight, hc]]
      linarith only [hnon (i ∈ U ∧ j ∉ U), hnon (i ∈ B \ U ∧ j ∉ U ∧ R i j)]
    · by_cases hiU : i ∈ U
      · rw [show extWeight (i ∈ U ∧ j ∉ U) (F i j) = F i j by simp [extWeight, hiU, hjU]]
        linarith only [hnon (j ∈ U \ A ∧ Q j i), hnon (i ∈ B \ U ∧ j ∉ U ∧ R i j)]
      · have hc : i ∈ B \ U ∧ j ∉ U ∧ R i j :=
          ⟨Finset.mem_sdiff.mpr ⟨hAB hi, hiU⟩, hjU, hr i hi j hj hij⟩
        rw [show extWeight (i ∈ B \ U ∧ j ∉ U ∧ R i j) (F i j) = F i j by
          simp [extWeight, hc]]
        linarith only [hnon (j ∈ U \ A ∧ Q j i), hnon (i ∈ U ∧ j ∉ U)]
  · rw [show extWeight (i ∈ A ∧ j ∉ A ∧ P i j) (F i j) = 0 by simp [extWeight, h]]
    exact add_nonneg (add_nonneg (hnon _) (hnon _)) (hnon _)

end ChaosF.Proofs
