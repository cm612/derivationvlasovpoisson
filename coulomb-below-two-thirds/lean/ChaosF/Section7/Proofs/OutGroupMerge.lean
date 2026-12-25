module

public import ChaosF.Section7.OuterDefs

/-! # Combining weighted families of group segments -/

@[expose] public section

namespace ChaosF.Proofs

open Set S7
open scoped Classical

private lemma out_group_sum_union {ι : Type} (S : Finset ι) (𝒮 : ι → Finset Seg)
    (w : Seg → ℝ) (hw : ∀ σ, 0 ≤ w σ) :
    ∑ σ ∈ S.biUnion 𝒮, w σ ≤ ∑ i ∈ S, ∑ σ ∈ 𝒮 i, w σ := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert i S hi ih =>
      rw [Finset.biUnion_insert, Finset.sum_insert hi]
      calc
        _ ≤ (∑ σ ∈ 𝒮 i ∪ S.biUnion 𝒮, w σ) +
            ∑ σ ∈ 𝒮 i ∩ S.biUnion 𝒮, w σ :=
          le_add_of_nonneg_right (Finset.sum_nonneg fun σ _ => hw σ)
        _ = (∑ σ ∈ 𝒮 i, w σ) + ∑ σ ∈ S.biUnion 𝒮, w σ := Finset.sum_union_inter
        _ ≤ _ := add_le_add le_rfl ih

/-- The sum of the speed-weighted segment costs does not increase when
coincident segments in different families are identified. -/
theorem out_group_merge {ι : Type} (S : Finset ι) (𝒮 : ι → Finset Seg) (V : ι → ℝ)
    {A B P : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hc : ∀ i ∈ S, ((𝒮 i).card : ℝ) ≤ A)
    (hv : ∀ i ∈ S, ∀ σ ∈ 𝒮 i, ‖σ.v‖ ≤ V i + B)
    (hn : ∀ i ∈ S, 0 ≤ V i) (hp : ∑ i ∈ S, (1 + V i) ≤ P) :
    ∑ σ ∈ S.biUnion 𝒮, (1 + ‖σ.v‖) ≤ A * (1 + B) * P := by
  have hpos : 0 ≤ 1 + B := by linarith
  have hpiece (i : ι) (hi : i ∈ S) :
      ∑ σ ∈ 𝒮 i, (1 + ‖σ.v‖) ≤ A * (1 + B) * (1 + V i) := by
    calc
      _ ≤ ∑ _σ ∈ 𝒮 i, (1 + B) * (1 + V i) := by
        apply Finset.sum_le_sum
        intro σ hσ
        nlinarith [hv i hi σ hσ, mul_nonneg hB (hn i hi)]
      _ = ((𝒮 i).card : ℝ) * ((1 + B) * (1 + V i)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ A * ((1 + B) * (1 + V i)) :=
        mul_le_mul_of_nonneg_right (hc i hi) (mul_nonneg hpos (by linarith [hn i hi]))
      _ = _ := by ring
  calc
    _ ≤ ∑ i ∈ S, ∑ σ ∈ 𝒮 i, (1 + ‖σ.v‖) :=
      out_group_sum_union S 𝒮 _ (fun σ => by positivity)
    _ ≤ ∑ i ∈ S, A * (1 + B) * (1 + V i) := Finset.sum_le_sum hpiece
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left hp (mul_nonneg hA hpos)

/-- The merged family covers each of the original paths with its prescribed
radius and satisfies the common speed-weighted budget. -/
lemma out_group_cover {ι : Type} (S : Finset ι) (𝒮 : ι → Finset Seg) (V : ι → ℝ)
    {A B P : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hc : ∀ i ∈ S, ((𝒮 i).card : ℝ) ≤ A)
    (hv : ∀ i ∈ S, ∀ σ ∈ 𝒮 i, ‖σ.v‖ ≤ V i + B)
    (hn : ∀ i ∈ S, 0 ≤ V i) (hp : ∑ i ∈ S, (1 + V i) ≤ P)
    (X : ι → ℝ → Pos) (a b d : ℝ)
    (hcov : ∀ i ∈ S, ∀ u ∈ Icc a b, ∃ σ ∈ 𝒮 i, σ.Near d u (X i u)) :
    ∃ U : Finset Seg, (∑ σ ∈ U, (1 + ‖σ.v‖)) ≤ A * (1 + B) * P ∧
      ∀ i ∈ S, ∀ u ∈ Icc a b, ∃ σ ∈ U, σ.Near d u (X i u) := by
  refine ⟨S.biUnion 𝒮, out_group_merge S 𝒮 V hA hB hc hv hn hp, ?_⟩
  intro i hi u hu
  obtain ⟨σ, hσ, hnear⟩ := hcov i hi u hu
  exact ⟨σ, Finset.mem_biUnion.mpr ⟨i, hi, hσ⟩, hnear⟩

end ChaosF.Proofs
