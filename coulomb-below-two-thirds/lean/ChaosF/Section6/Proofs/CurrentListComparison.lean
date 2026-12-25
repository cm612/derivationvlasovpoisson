module
public import ChaosF.Section4.Proofs.FrameFineCanonicalCompare
public import ChaosF.Section4.Proofs.FrameFineRestartAlgebra

@[expose] public section
namespace ChaosF.Proofs
open Finset Classical

/-- The two current-step comparisons use different lists: the shift
estimate is absolute on R, while the signed estimate is on C. Restore
the canonical predictor list A and an arbitrary retained step list B
only after taking the common intersection. The row bound on C is for
the actual shifted-minus-reference weight, not for the predictor. -/
theorem current_list_comparison {ι : Type*} [Fintype ι] [LinearOrder ι]
    (A B C R : Finset ι) (w v z : ι→ι→ℝ) (K₁ K₂ K₃ e₁ e₂ : ℝ)
    (hC : C⊆A) (hK₁ : 0≤K₁) (hK₂ : 0≤K₂) (hK₃ : 0≤K₃)
    (hcapA : ∀ Q : Finset ι, |frameFinePairs A w-frameFinePairs (A\Q) w|≤K₁*(Q.card:ℝ))
    (hcapB : ∀ Q : Finset ι, |frameFinePairs B z-frameFinePairs (B\Q) z|≤K₂*(Q.card:ℝ))
    (hsym : ∀ i j,v i j-z i j=v j i-z j i)
    (hrow : ∀ i∈C,∑ j∈C.erase i,|v i j-z i j|≤K₃)
    (hshift : ∑ i∈R,∑ j∈R.erase i,|w i j-v i j|≤e₁)
    (hsigned : |frameFinePairs C (fun i j=>v i j-z i j)|≤e₂) :
    |frameFinePairs A w-frameFinePairs B z|≤
      (K₁+K₂+2*K₃)*((Bᶜ.card:ℝ)+Cᶜ.card+Rᶜ.card)+e₁+e₂ := by
  let U := (B∩C)∩R
  let Q := Uᶜ
  let D := (Bᶜ.card:ℝ)+Cᶜ.card+Rᶜ.card
  have hUB : U⊆B := Finset.inter_subset_left.trans Finset.inter_subset_left
  have hUC : U⊆C := Finset.inter_subset_left.trans Finset.inter_subset_right
  have hUR : U⊆R := Finset.inter_subset_right
  have hUA : U⊆A := hUC.trans hC
  have heQ : Q=(Bᶜ∪Cᶜ)∪Rᶜ := by ext i; simp [Q,U,not_and_or,or_assoc]
  have hQ : (Q.card:ℝ)≤D := by
    rw [heQ]
    have h₁ : (((Bᶜ∪Cᶜ)∪Rᶜ).card:ℝ)≤((Bᶜ∪Cᶜ).card:ℝ)+Rᶜ.card := by
      exact_mod_cast Finset.card_union_le (Bᶜ∪Cᶜ) Rᶜ
    have h₂ : ((Bᶜ∪Cᶜ).card:ℝ)≤(Bᶜ.card:ℝ)+Cᶜ.card := by
      exact_mod_cast Finset.card_union_le Bᶜ Cᶜ
    dsimp [D]
    linarith
  have heA : A\Q=U := by
    ext i
    simp only [Finset.mem_sdiff,Q,Finset.mem_compl,not_not]
    exact ⟨And.right,fun hi=>⟨hUA hi,hi⟩⟩
  have heB : B\Q=U := by
    ext i
    simp only [Finset.mem_sdiff,Q,Finset.mem_compl,not_not]
    exact ⟨And.right,fun hi=>⟨hUB hi,hi⟩⟩
  have hA := (hcapA Q).trans (mul_le_mul_of_nonneg_left hQ hK₁)
  have hB := (hcapB Q).trans (mul_le_mul_of_nonneg_left hQ hK₂)
  rw [heA] at hA
  rw [heB,abs_sub_comm] at hB
  have hshift' : |frameFinePairs U w-frameFinePairs U v|≤e₁ := by
    rw [frame_fine_pairs_sub]
    exact (frame_fine_pairs_abs_mono R U hUR _).trans hshift
  have hCQ : ((C\U).card:ℝ)≤(Q.card:ℝ) := by
    exact_mod_cast Finset.card_le_card (show C\U⊆Q from fun i hi=>Finset.mem_compl.mpr (Finset.mem_sdiff.mp hi).2)
  have hsig := frame_fine_signed_restrict C U hUC (fun i j=>v i j-z i j) K₃ e₂ hK₃ hsym hrow hsigned
  have hsig' : |frameFinePairs U v-frameFinePairs U z|≤e₂+2*K₃*D := by
    rw [frame_fine_pairs_sub]
    exact hsig.trans (add_le_add_right (mul_le_mul_of_nonneg_left (hCQ.trans hQ) (show 0≤2*K₃ by positivity)) e₂)
  have hsum : |frameFinePairs A w-frameFinePairs B z|≤
      |frameFinePairs A w-frameFinePairs U w|+|frameFinePairs U w-frameFinePairs U v|+
      |frameFinePairs U v-frameFinePairs U z|+|frameFinePairs U z-frameFinePairs B z| := by
    calc
      _ = |((frameFinePairs A w-frameFinePairs U w)+(frameFinePairs U w-frameFinePairs U v))+
          (frameFinePairs U v-frameFinePairs U z)+(frameFinePairs U z-frameFinePairs B z)| := by congr 1; ring
      _ ≤ _ := by
        linarith [abs_add_le (frameFinePairs A w-frameFinePairs U w) (frameFinePairs U w-frameFinePairs U v),
          abs_add_le ((frameFinePairs A w-frameFinePairs U w)+(frameFinePairs U w-frameFinePairs U v)) (frameFinePairs U v-frameFinePairs U z),
          abs_add_le (((frameFinePairs A w-frameFinePairs U w)+(frameFinePairs U w-frameFinePairs U v))+
            (frameFinePairs U v-frameFinePairs U z)) (frameFinePairs U z-frameFinePairs B z)]
  exact hsum.trans ((add_le_add (add_le_add (add_le_add hA hshift') hsig') hB).trans_eq (by unfold D; ring))

end ChaosF.Proofs
