module
public import RepulsiveChaos.Restart.Pure.Pairs
public import RepulsiveChaos.Restart.Pure.Canon
public import RepulsiveChaos.Restart.Rest.Canonical.Arithmetic

@[expose] public section
namespace RepulsiveChaos.RestartRest
open MeasureTheory Set Filter Classical
open scoped ENNReal

/-- Removing arbitrary extra labels costs the absolute rows from all centres,
plus the uniform cap on pairs internal to the removed set. -/
theorem pairSum_restrict_from_rows {N : ℕ} (Q : Phase → Phase → ℝ) (hsym : ∀ z z', Q z z'=Q z' z)
    (Z : Config N) (R₀ S : Finset (Fin N)) (M D A : ℝ)
    (hM : ∀ z z', |Q z z'|≤M) (hM0 : 0≤M) (hD : 0≤D) (hA : 0≤A)
    (hcard : ((R₀∪(Finset.univ\S)).card:ℝ)≤A)
    (hrow : ∀ i, (∑ j∈Finset.univ.filter (fun j=>j≠i ∧ j∉R₀),|Q (Z i) (Z j)|)≤D) :
    |pairSum S Q Z|≤|pairSum Finset.univ Q Z|+2*(A*D+A^2*M) := by
  let R := R₀∪(Finset.univ\S)
  have hsub : R₀⊆R := Finset.subset_union_left
  have hS : S\R=Finset.univ\R := by
    ext i
    simp [R,Finset.mem_sdiff]
  have hrow' (i : Fin N) :
      (∑ j∈Finset.univ.filter (fun j=>j≠i ∧ j∉R),|Q (Z i) (Z j)|)≤D := by
    refine (Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun j _ _ => abs_nonneg _)).trans (hrow i)
    intro j hj
    simp only [Finset.mem_filter,Finset.mem_univ,true_and] at hj ⊢
    exact ⟨hj.1,fun hj' => hj.2 (hsub hj')⟩
  have hsum : (∑ i∈R,∑ j∈Finset.univ.filter (fun j=>j≠i ∧ j∉R),|Q (Z i) (Z j)|)≤A*D :=
    (Finset.sum_le_sum fun i _ => hrow' i).trans (by
      rw [Finset.sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hcard hD)
  have hsq : (R.card:ℝ)^2*M≤A^2*M :=
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hcard 2) hM0
  have h₁ := (pairSum_remove_bound Q hsym Z S R M hM).trans (add_le_add hsum hsq)
  have h₂ := (pairSum_remove_bound Q hsym Z Finset.univ R M hM).trans (add_le_add hsum hsq)
  rw [hS] at h₁
  let X := pairSum S Q Z
  let Y := pairSum (Finset.univ\R) Q Z
  let V := pairSum Finset.univ Q Z
  have htri : |X|≤|V|+|X-Y|+|V-Y| := by
    have h := abs_add_le (X-Y) (Y-V)
    have h' := abs_add_le V (X-V)
    rw [show V+(X-V)=X by ring] at h'
    rw [show X-Y+(Y-V)=X-V by ring,abs_sub_comm Y V] at h
    linarith only [h,h']
  exact htri.trans (by linarith only [h₁,h₂])

end RepulsiveChaos.RestartRest
