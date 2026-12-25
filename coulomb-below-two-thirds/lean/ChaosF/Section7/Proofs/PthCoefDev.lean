module

public import ChaosF.Section7.RestartDefs

/-! # Squared deviations in both directions of a step -/

@[expose] public section

namespace ChaosF.Proofs

open Set S6 S7

theorem pth_coef_dev {N : ℕ} (F : Pred) (L : Restart N) (Z : ℝ → Config N)
    {χ : ℝ → ℝ} {c Λ : ℝ} {m₁ : ℕ} {S₀ S : Finset (Fin N)}
    (hab : L.I.a ≤ L.I.b) (hs : S ⊆ S₀) (hl : StepList L.I F.E χ Z c Λ m₁ S₀) :
    ∑ i ∈ S, dvv F L Z i ^ 2 ≤ 4 * Λ * L.I.h := by
  obtain ⟨f,hf,hf'⟩ := hl.square false
  obtain ⟨g,hg,hg'⟩ := hl.square true
  calc
    _ ≤ ∑ i ∈ S₀, dvv F L Z i ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg hs fun _ _ _ => sq_nonneg _
    _ ≤ ∑ i ∈ S₀, (2 * f i ^ 2 + 2 * g i ^ 2) := by
      refine Finset.sum_le_sum fun i hi => ?_
      have hf₀ : 0 ≤ f i := (norm_nonneg _).trans (hf i hi _ (left_mem_Icc.mpr hab))
      have hg₀ : 0 ≤ g i := (norm_nonneg _).trans (hg i hi _ (left_mem_Icc.mpr hab))
      have hd : 0 ≤ dvv F L Z i := by
        refine Real.sSup_nonneg ?_
        rintro _ ⟨p,_,rfl⟩
        exact norm_nonneg _
      have hle : dvv F L Z i ≤ f i + g i := by
        unfold dvv
        refine csSup_le ⟨_,(false,L.I.a),left_mem_Icc.mpr hab,rfl⟩ ?_
        rintro _ ⟨⟨b,u⟩,hu,rfl⟩
        cases b
        · exact (hf i hi u hu).trans (le_add_of_nonneg_right hg₀)
        · exact (hg i hi u hu).trans (le_add_of_nonneg_left hf₀)
      exact (pow_le_pow_left₀ hd hle 2).trans (by nlinarith [sq_nonneg (f i - g i)])
    _ ≤ _ := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      linarith

end ChaosF.Proofs
