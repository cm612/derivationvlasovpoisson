module
public import ChaosF.Section4.Proofs.RatioPrefix

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Finset Classical
set_option backward.isDefEq.respectTransparency false

/-- The price-test omissions and all their near neighbours, within the
fixed source list. Degree control prevents multiplication by N. -/
noncomputable def fdiffBad {N : ℕ} (I : Step N) (E : Env) (Z : Config N) (back : Bool)
    (S D : Finset (Fin N)) : Finset (Fin N) :=
  (D∩S).biUnion fun j=> insert j ((S.erase j).filter fun i=>I.near E back (Z j) (Z i))

theorem fdiff_bad_card {N : ℕ} (I : Step N) (E : Env) (Z : Config N) (back : Bool)
    (S D : Finset (Fin N)) (Λ : ℝ) (hΛ : 0≤Λ) (hP : I.Prices E back Λ S Z) :
    ((fdiffBad I E Z back S D).card:ℝ)≤(D.card:ℝ)*(1+Λ) := by
  classical
  unfold fdiffBad
  have hc : (((D∩S).biUnion fun j=> insert j ((S.erase j).filter fun i=>I.near E back (Z j) (Z i))).card:ℝ)≤
      ∑ j∈D∩S,((insert j ((S.erase j).filter fun i=>I.near E back (Z j) (Z i))).card:ℝ) := by
    exact_mod_cast card_biUnion_le
  refine hc.trans ?_
  calc
    _ ≤ ∑ j∈D∩S,(1+Λ) := by
      apply sum_le_sum
      intro j hj
      have h1 : ((insert j ((S.erase j).filter fun i=>I.near E back (Z j) (Z i))).card:ℝ)≤
          (((S.erase j).filter fun i=>I.near E back (Z j) (Z i)).card:ℝ)+1 := by exact_mod_cast card_insert_le _ _
      linarith [hP.degree j (mem_inter.mp hj).2]
    _ = ((D∩S).card:ℝ)*(1+Λ) := by simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_card Finset.inter_subset_left) (by linarith)

theorem fdiff_bad_excludes {N : ℕ} (I : Step N) (E : Env) (Z : Config N) (back : Bool)
    (S D : Finset (Fin N)) (i j : Fin N) (hi : i∈S) (hj : j∈S) (hij : i≠j)
    (hnear : I.near E back (Z i) (Z j)) (hbad : i∉fdiffBad I E Z back S D) :
    i∉D ∧ j∉D := by
  classical
  refine ⟨?_,?_⟩
  · intro hiD
    exact hbad (mem_biUnion.mpr ⟨i,mem_inter.mpr ⟨hiD,hi⟩,mem_insert_self _ _⟩)
  · intro hjD
    have hnear' : I.near E back (Z j) (Z i) := by unfold Step.near; rwa [ratio_pr_symm]
    exact hbad (mem_biUnion.mpr ⟨j,mem_inter.mpr ⟨hjD,hj⟩,mem_insert_of_mem (mem_filter.mpr ⟨mem_erase.mpr ⟨hij,hi⟩,hnear'⟩)⟩)

/-- Deleting the components meeting a bad set preserves the entire
component structure of the target list. -/
theorem fdiff_prune_components {N : ℕ} (I : Step N) (Z : ℝ → Config N) (S Bad : Finset (Fin N))
    (Λ : ℝ) (m₁ : ℕ) (hS : I.IsList Z Λ m₁ S) :
    ∃ S'⊆S, (∀ i∈S',i∉Bad) ∧
      (∀ i∈S',I.comp Z i⊆S') ∧ (∀ i∈S',(I.comp Z i).card ≤ m₁) ∧
      (S'ᶜ.card:ℝ)≤Λ*I.P+(m₁:ℝ)*Bad.card := by
  classical
  let Loss := (Bad∩S).biUnion (I.comp Z)
  let S' := S\Loss
  have hLossS : Loss⊆S := by
    intro i hi
    obtain ⟨j,hj,hji⟩ := mem_biUnion.mp hi
    exact hS.closed j (mem_inter.mp hj).2 hji
  refine ⟨S',sdiff_subset,?_,?_,fun i hi=>hS.bounded i (mem_sdiff.mp hi).1,?_⟩
  · intro i hi hiB
    have hiS := (mem_sdiff.mp hi).1
    have hii : i∈I.comp Z i := by simp [Step.comp]
    exact (mem_sdiff.mp hi).2 (mem_biUnion.mpr ⟨i,mem_inter.mpr ⟨hiB,hiS⟩,hii⟩)
  · intro i hi j hj
    have hiS := (mem_sdiff.mp hi).1
    refine mem_sdiff.mpr ⟨hS.closed i hiS hj,?_⟩
    intro hjL
    obtain ⟨k,hk,hkj⟩ := mem_biUnion.mp hjL
    have hij : (I.graph Z).Reachable i j := by simpa [Step.comp] using hj
    have hkj' : (I.graph Z).Reachable k j := by simpa [Step.comp] using hkj
    have hki : i∈I.comp Z k := by simpa [Step.comp] using hkj'.trans hij.symm
    exact (mem_sdiff.mp hi).2 (mem_biUnion.mpr ⟨k,hk,hki⟩)
  · have heq : S'ᶜ=Sᶜ∪Loss := by ext i; simp [S']; tauto
    have hcard : (S'ᶜ.card:ℝ)≤(Sᶜ.card:ℝ)+(Loss.card:ℝ) := by rw [heq]; exact_mod_cast Finset.card_union_le _ _
    have hLoss : (Loss.card:ℝ)≤(m₁:ℝ)*Bad.card := by
      unfold Loss
      calc
        _ ≤ ∑ i∈Bad∩S,((I.comp Z i).card:ℝ) := by exact_mod_cast card_biUnion_le
        _ ≤ ∑ _i∈Bad∩S,(m₁:ℝ) := sum_le_sum fun i hi=>by exact_mod_cast hS.bounded i (mem_inter.mp hi).2
        _ = (m₁:ℝ)*((Bad∩S).card:ℝ) := by simp [mul_comm]
        _ ≤ _ := mul_le_mul_of_nonneg_left (by exact_mod_cast Finset.card_le_card Finset.inter_subset_left) (by positivity)
    exact hcard.trans (add_le_add hS.missing hLoss)
end ChaosF.Proofs
