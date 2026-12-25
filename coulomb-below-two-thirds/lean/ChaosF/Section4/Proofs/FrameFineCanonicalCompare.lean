module
public import ChaosF.Section4.Proofs.FrameFineDeletion

@[expose] public section
namespace ChaosF.Proofs
open Finset Classical

noncomputable def frameFinePairs {κ : Type*} [DecidableEq κ] [LinearOrder κ]
    (S : Finset κ) (w : κ→κ→ℝ) : ℝ :=
  ∑ i∈S,∑ j∈S.filter (fun j=>i<j),w i j

theorem frame_fine_pairs_sub {κ : Type*} [DecidableEq κ] [LinearOrder κ]
    (S : Finset κ) (w v : κ→κ→ℝ) :
    frameFinePairs S w-frameFinePairs S v=frameFinePairs S (fun i j=>w i j-v i j) := by
  unfold frameFinePairs
  simp only [sum_sub_distrib]

theorem frame_fine_pairs_abs_mono {κ : Type*} [DecidableEq κ] [LinearOrder κ]
    (S T : Finset κ) (hT : T⊆S) (w : κ→κ→ℝ) :
    |frameFinePairs T w|≤∑ i∈S,∑ j∈S.erase i,|w i j| := by
  unfold frameFinePairs
  calc
    _ ≤ ∑ i∈T,|∑ j∈T.filter (fun j=>i<j),w i j| := by
      simpa only [←Real.norm_eq_abs] using norm_sum_le _ _
    _ ≤ ∑ i∈T,∑ j∈S.erase i,|w i j| := by
      apply sum_le_sum
      intro i hi
      have hsub : T.filter (fun j=>i<j)⊆S.erase i := by
        intro j hj
        exact mem_erase.mpr ⟨(mem_filter.mp hj).2.ne',hT (mem_filter.mp hj).1⟩
      have h : |∑ j∈T.filter (fun j=>i<j),w i j|≤∑ j∈T.filter (fun j=>i<j),|w i j| := by
        simpa only [←Real.norm_eq_abs] using norm_sum_le _ _
      exact h.trans (sum_le_sum_of_subset_of_nonneg hsub (fun j _ _=>abs_nonneg _))
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hT (fun i _ _=>sum_nonneg (fun j _=>abs_nonneg _))

/-- Restore the two canonical arrays after comparison on a common
restricted list, charging only their missing output labels. The
intermediate weight v includes the signed translation on outer steps;
it equals w on inner steps. -/
theorem frame_fine_canonical_compare {κ : Type*} [Fintype κ] [DecidableEq κ] [LinearOrder κ]
    (A B S : Finset κ) (w v z : κ→κ→ℝ) (K₁ K₂ E₁ E₂ : ℝ) (hK₁ : 0≤K₁) (hK₂ : 0≤K₂)
    (hCap₁ : ∀ Q : Finset κ,|frameFinePairs A w-frameFinePairs (A\Q) w|≤K₁*(Q.card:ℝ))
    (hCap₂ : ∀ Q : Finset κ,|frameFinePairs B z-frameFinePairs (B\Q) z|≤K₂*(Q.card:ℝ))
    (hSigned : |frameFinePairs ((A∩B)∩S) (fun i j=>w i j-v i j)|≤E₁)
    (hDiff : ∑ i∈S,∑ j∈S.erase i,|v i j-z i j|≤E₂) :
    |frameFinePairs A w-frameFinePairs B z|≤
      K₁*((Sᶜ.card:ℝ)+Bᶜ.card)+K₂*((Sᶜ.card:ℝ)+Aᶜ.card)+E₁+E₂ := by
  let T := (A∩B)∩S
  let Q₁ := Sᶜ∪Bᶜ
  let Q₂ := Sᶜ∪Aᶜ
  have he₁ : A\Q₁=T := by ext i; simp [T,Q₁,and_comm,and_left_comm,and_assoc]
  have he₂ : B\Q₂=T := by ext i; simp [T,Q₂,and_comm,and_left_comm,and_assoc]
  have hc₁ : (Q₁.card:ℝ)≤(Sᶜ.card:ℝ)+Bᶜ.card := by unfold Q₁; exact_mod_cast card_union_le Sᶜ Bᶜ
  have hc₂ : (Q₂.card:ℝ)≤(Sᶜ.card:ℝ)+Aᶜ.card := by unfold Q₂; exact_mod_cast card_union_le Sᶜ Aᶜ
  have h₁ := (hCap₁ Q₁).trans (mul_le_mul_of_nonneg_left hc₁ hK₁)
  have h₂ := (hCap₂ Q₂).trans (mul_le_mul_of_nonneg_left hc₂ hK₂)
  rw [he₁] at h₁
  rw [he₂] at h₂
  have h₃ : |frameFinePairs T w-frameFinePairs T v|≤E₁ := by rw [frame_fine_pairs_sub]; exact hSigned
  have h₄ : |frameFinePairs T v-frameFinePairs T z|≤E₂ := by
    rw [frame_fine_pairs_sub]
    exact (frame_fine_pairs_abs_mono S T inter_subset_right _).trans hDiff
  have h₅ : |frameFinePairs T z-frameFinePairs B z|≤K₂*((Sᶜ.card:ℝ)+Aᶜ.card) := by rw [abs_sub_comm]; exact h₂
  calc
    _ = |(frameFinePairs A w-frameFinePairs T w)+(frameFinePairs T w-frameFinePairs T v)+
      (frameFinePairs T v-frameFinePairs T z)+(frameFinePairs T z-frameFinePairs B z)| := by congr 1; ring
    _ ≤ _ := by
      linarith [abs_add_le (frameFinePairs A w-frameFinePairs T w) (frameFinePairs T w-frameFinePairs T v),
        abs_add_le ((frameFinePairs A w-frameFinePairs T w)+(frameFinePairs T w-frameFinePairs T v)) (frameFinePairs T v-frameFinePairs T z),
        abs_add_le ((frameFinePairs A w-frameFinePairs T w)+(frameFinePairs T w-frameFinePairs T v)+(frameFinePairs T v-frameFinePairs T z)) (frameFinePairs T z-frameFinePairs B z)]
end ChaosF.Proofs
