module
public import ChaosF.Section5.Proofs.CanonPairRemoval

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory CoulombCutoff RepulsiveChaos

lemma canon_pair_add {N : ℕ} (S : Finset (Fin N)) (P Q : Phase → Phase → ℝ) (Z : Config N) :
    pairSum S (fun z z'=>P z z'+Q z z') Z=pairSum S P Z+pairSum S Q Z := by
  unfold pairSum
  simp only [Finset.sum_add_distrib]

/-- Absolute small-distance change from the full list to any list. The
comparison goes through the common retained set, and pays the cap only
for pairs in the union of the two omission sets. -/
theorem canon_small_change {N : ℕ} (Q : Phase → Phase → ℝ) (hsym : ∀ z z',Q z z'=Q z' z)
    (Z : Config N) (D S : Finset (Fin N)) (M ε A : ℝ)
    (hM : 0≤M) (hε : 0≤ε) (hA : 0≤A)
    (hcap : ∀ z z',|Q z z'|≤M)
    (hrow : ∀ i,∑ j ∈ Dᶜ.erase i,|Q (Z i) (Z j)|≤ε)
    (hcard : ((D∪Sᶜ).card:ℝ)≤A) :
    |pairSum S Q Z-pairSum Finset.univ Q Z|≤2*(A*ε+A^2*M) := by
  classical
  let R := D∪Sᶜ
  have hsub : D⊆R := Finset.subset_union_left
  have hS : SDiff.sdiff S R=SDiff.sdiff Finset.univ R := by
    ext i
    simp [R,Finset.mem_sdiff]
  have hrow' (i : Fin N) : (∑ j∈Finset.univ.filter (fun j=>j≠i ∧ j∉R),|Q (Z i) (Z j)|)≤ε := by
    refine (Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun j _ _=>abs_nonneg _)).trans (hrow i)
    intro j hj
    simp only [Finset.mem_filter,Finset.mem_univ,true_and] at hj
    exact Finset.mem_erase.mpr ⟨hj.1,Finset.mem_compl.mpr (fun hj' => hj.2 (hsub hj'))⟩
  have hsum : (∑ i∈R,∑ j∈Finset.univ.filter (fun j=>j≠i ∧ j∉R),|Q (Z i) (Z j)|)≤A*ε :=
    (Finset.sum_le_sum fun i _=>hrow' i).trans (by
      rw [Finset.sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hcard hε)
  have hsq : (R.card:ℝ)^2*M≤A^2*M :=
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hcard 2) hM
  have h₁ := (pairSum_remove_bound Q hsym Z S R M hcap).trans (add_le_add hsum hsq)
  have h₂ := (pairSum_remove_bound Q hsym Z Finset.univ R M hcap).trans (add_le_add hsum hsq)
  rw [hS] at h₁
  have he : pairSum S Q Z-pairSum Finset.univ Q Z =
    (pairSum S Q Z-pairSum (SDiff.sdiff Finset.univ R) Q Z)+
      (pairSum (SDiff.sdiff Finset.univ R) Q Z-pairSum Finset.univ Q Z) := by ring
  rw [he]
  have h₂' : |pairSum (SDiff.sdiff Finset.univ R) Q Z-pairSum Finset.univ Q Z|≤A*ε+A^2*M := by rwa [abs_sub_comm]
  exact (abs_add_le _ _).trans ((add_le_add h₁ h₂').trans_eq (by ring))

/-- A full weighted primitive is the sum of its small and large pieces.
On arbitrary lists the total change is bounded using absolute small
rows and signed large rows. -/
theorem canon_full_change {N : ℕ} (P Q : Phase → Phase → ℝ)
    (hPsym : ∀ z z',P z z'=P z' z) (hQsym : ∀ z z',Q z z'=Q z' z)
    (Z : Config N) (D S : Finset (Fin N)) (M ε A : ℝ)
    (hM : 0≤M) (hε : 0≤ε) (hA : 0≤A)
    (hcap : ∀ z z',|P z z'|≤M)
    (hrow : ∀ i,∑ j ∈ Dᶜ.erase i,|P (Z i) (Z j)|≤ε)
    (hcard : ((D∪Sᶜ).card:ℝ)≤A)
    (hlarge : ∀ L : Finset (Fin N),S⊆L → ∀ i,|∑ j∈L.erase i,Q (Z i) (Z j)|≤ε) :
    |pairSum S (fun z z'=>P z z'+Q z z') Z-
      pairSum Finset.univ (fun z z'=>P z z'+Q z z') Z|≤3*A*ε+2*A^2*M := by
  have hs := canon_small_change P hPsym Z D S M ε A hM hε hA hcap hrow hcard
  have hl := canon_signed_between Q hQsym Z Finset.univ S (Finset.subset_univ _) ε hε
    (fun L hL _ i=>hlarge L hL i)
  have hcard' : (N:ℝ)-(S.card:ℝ)≤A := by
    have hh' : (Sᶜ.card:ℝ)≤((D∪Sᶜ).card:ℝ) := by exact_mod_cast Finset.card_le_card (Finset.subset_union_right : Sᶜ⊆D∪Sᶜ)
    have hh := hh'.trans hcard
    have he : ((Sᶜ.card:ℕ):ℝ)+(S.card:ℝ)=N := by
      have h := Finset.card_compl_add_card S
      rw [Fintype.card_fin] at h
      exact_mod_cast h
    linarith
  rw [canon_pair_add,canon_pair_add,show pairSum S P Z+pairSum S Q Z-(pairSum Finset.univ P Z+pairSum Finset.univ Q Z)=
    (pairSum S P Z-pairSum Finset.univ P Z)+(pairSum S Q Z-pairSum Finset.univ Q Z) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_sub_comm (pairSum S Q Z)]
  simp only [Finset.card_univ,Fintype.card_fin] at hl
  exact (add_le_add hs (hl.trans (mul_le_mul_of_nonneg_right hcard' hε))).trans_eq (by ring)

end ChaosF.Proofs
