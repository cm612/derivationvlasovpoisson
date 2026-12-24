module
public import ChaosF.Section5.Proofs.CoefPairBudget

@[expose] public section
namespace ChaosF.Proofs
open Set Finset Classical

/-- Symmetric edge expansion of the bad labels. Uniform rows into
the original complement suffice; no estimate on removed-removed
edges is needed. -/
theorem coef_expand_degree {N : ℕ} (R : Fin N→Fin N→Prop)
    (hR : ∀ i j,R i j→R j i) (D₀ B : Finset (Fin N)) (K : ℝ)
    (hK : 0≤K)
    (hrow : ∀ i,((univ.filter (fun j=>j∉D₀ ∧ R i j)).card:ℝ)≤K) :
    ∃ D : Finset (Fin N),D₀∪B⊆D ∧
      (D.card:ℝ)≤((D₀.card:ℝ)+B.card)*(1+K) ∧
      (∀ i∉D,∀ j,R i j→j∉D₀∪B) ∧
      (∀ i∉D,((univ.filter (R i)).card:ℝ)≤K) ∧
      (∀ i,((univ.filter (fun j=>j∉D ∧ R i j)).card:ℝ)≤K) := by
  classical
  let S := D₀∪B
  let W := fun i=>univ.filter (fun j=>j∉D₀ ∧ R i j)
  let D := S∪S.biUnion W
  have hS : S⊆D := subset_union_left
  have hD₀ : D₀⊆D := subset_union_left.trans hS
  have hno (i : Fin N) (hi : i∉D) (j : Fin N) (hij : R i j) : j∉S := by
    intro hj
    exact hi (mem_union_right _ (mem_biUnion.mpr ⟨j,hj,mem_filter.mpr ⟨mem_univ _,fun h=>hi (hD₀ h),hR _ _ hij⟩⟩))
  refine ⟨D,hS,?_,hno,?_,?_⟩
  · have hcardS : (S.card:ℝ)≤(D₀.card:ℝ)+B.card := by exact_mod_cast card_union_le D₀ B
    have hcardD : (D.card:ℝ)≤(S.card:ℝ)+(S.biUnion W).card := by exact_mod_cast card_union_le S (S.biUnion W)
    have hcardW : ((S.biUnion W).card:ℝ)≤∑ i∈S,((W i).card:ℝ) := by exact_mod_cast card_biUnion_le
    calc
      _ ≤ (S.card:ℝ)+∑ i∈S,((W i).card:ℝ) := by linarith
      _ ≤ (S.card:ℝ)+∑ _∈S,K := add_le_add_right (sum_le_sum fun i _=>hrow i) _
      _ = (S.card:ℝ)*(1+K) := by simp; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hcardS (by linarith)
  · intro i hi
    have hs : univ.filter (R i) ⊆ W i := by
      intro j hj
      have hjR := (mem_filter.mp hj).2
      exact mem_filter.mpr ⟨mem_univ _,fun h=>hno i hi j hjR (Finset.mem_union_left _ h),hjR⟩
    exact (show ((univ.filter (R i)).card:ℝ)≤(W i).card by exact_mod_cast Finset.card_le_card hs).trans (hrow i)
  · intro i
    have hs : univ.filter (fun j=>j∉D ∧ R i j) ⊆ W i := by
      intro j hj
      have hjR := (mem_filter.mp hj).2
      exact mem_filter.mpr ⟨mem_univ _,fun h=>hjR.1 (hD₀ h),hjR.2⟩
    exact (show ((univ.filter (fun j=>j∉D ∧ R i j)).card:ℝ)≤(W i).card by exact_mod_cast Finset.card_le_card hs).trans (hrow i)

/-- Incidence of the adaptive directed pair list is bounded by
twice the row cap, even for a centre not in the retained list. -/
theorem coef_degree_incidence {N : ℕ} (R : Fin N→Fin N→Prop) (hR : ∀ i j,R i j→R j i)
    (D : Finset (Fin N)) (K : ℝ) (hK : 0≤K)
    (hout : ∀ i∉D,((univ.filter (R i)).card:ℝ)≤K)
    (hin : ∀ i,((univ.filter (fun j=>j∉D ∧ R i j)).card:ℝ)≤K) :
    let A : Finset (Fin N×Fin N) := univ.filter (fun p=>p.1∉D ∧ R p.1 p.2)
    ∀ i,((A.filter (fun p=>i∈coefPairSupport p)).card:ℝ)≤2*K := by
  classical
  intro A i
  let F := (univ.filter (R i)).image (fun j=>(i,j))
  let H := (univ.filter (fun j=>j∉D ∧ R i j)).image (fun j=>(j,i))
  let F' := if i∈D then ∅ else F
  have hF : (F'.card:ℝ)≤K := by
    unfold F'; split
    · simpa using hK
    · rename_i hi
      exact (by exact_mod_cast card_image_le : (F.card:ℝ)≤(univ.filter (R i)).card).trans (hout i hi)
  have hH : (H.card:ℝ)≤K := (by exact_mod_cast card_image_le : (H.card:ℝ)≤(univ.filter (fun j=>j∉D ∧ R i j)).card).trans (hin i)
  have hs : A.filter (fun p=>i∈coefPairSupport p)⊆F'∪H := by
    intro p hp
    have ha := (mem_filter.mp (mem_filter.mp hp).1).2
    have hb := (mem_filter.mp hp).2
    have he : i=p.1 ∨ i=p.2 := by simpa [coefPairSupport] using hb
    rcases he with he|he
    · subst i
      apply Finset.mem_union_left
      unfold F'
      rw [if_neg ha.1]
      exact mem_image.mpr ⟨p.2,mem_filter.mpr ⟨mem_univ _,ha.2⟩,by simp⟩
    · subst i
      exact mem_union_right _ (mem_image.mpr ⟨p.1,mem_filter.mpr ⟨mem_univ _,ha.1,hR _ _ ha.2⟩,by simp⟩)
  have h := (show ((A.filter (fun p=>i∈coefPairSupport p)).card:ℝ)≤(F'∪H).card by exact_mod_cast Finset.card_le_card hs).trans
    (show ((F'∪H).card:ℝ)≤(F'.card:ℝ)+H.card by exact_mod_cast card_union_le F' H)
  linarith

end ChaosF.Proofs
