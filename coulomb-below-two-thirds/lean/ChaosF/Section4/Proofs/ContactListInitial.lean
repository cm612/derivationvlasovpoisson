module
public import ChaosF.Section4.Proofs.ContactTouched

@[expose] public section
namespace ChaosF.Proofs
open Set Finset Classical
set_option backward.isDefEq.respectTransparency false

theorem contact_seed_subset_touched {N : ℕ} (I : Step N) (Z : ℝ → Config N) :
    contactSeeds I Z⊆I.touched Z := by
  intro i hi
  obtain ⟨_,_,j,hj,hij⟩ := Finset.mem_filter.mp hi
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,j,hj,by simpa [Step.comp] using hij.reachable⟩

theorem contact_fixed_subset_touched {N : ℕ} (I : Step N) (Z : ℝ → Config N) :
    I.J⊆I.touched Z := by
  intro i hi
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,i,hi,by simp [Step.comp]⟩

/-- The initial list uses the actual allowance P=p+|touched|; the
constant is independent of the size of the physical contact set. -/
theorem contact_list_initial {N : ℕ} (I : Step N) (Z : ℝ → Config N) (Ex D : Finset (Fin N)) (m : ℕ)
    (p Λ : ℝ) (hp : 0≤p) (hΛ : 1≤Λ) (hP : I.P=p+(I.touched Z).card)
    (hEx : (Ex.card:ℝ)≤Λ*p) (hD : (D.card:ℝ)≤Λ*p)
    (hGood : ∀ i,i∉I.J→i∉Ex→(I.regComp Z i).card≤m ∧ ∀ u∈Set.Icc I.a I.b,‖(Z u i).2‖≤2*logScale N^2) :
    ∃ S : Finset (Fin N),I.IsList Z ((2+3*(m:ℝ))*Λ) m S ∧ Disjoint S D := by
  obtain ⟨S,hcard,hdisj,hclosed⟩ := contact_remove_components I Z Ex D m (fun i hi hExi=>(hGood i hi hExi).1)
  have ht : 0≤(I.touched Z).card := by positivity
  have hU : (I.J.card:ℝ)≤(I.touched Z).card := by exact_mod_cast Finset.card_le_card (contact_fixed_subset_touched I Z)
  have hSeed : ((contactSeeds I Z).card:ℝ)≤(I.touched Z).card := by exact_mod_cast Finset.card_le_card (contact_seed_subset_touched I Z)
  have hP0 : 0≤I.P := by rw [hP]; positivity
  have hpP : p≤I.P := by rw [hP]; exact le_add_of_nonneg_right (by positivity)
  have htP : (I.touched Z).card≤I.P := by rw [hP]; linarith
  have hcard' : (Sᶜ.card:ℝ)≤(I.J.card:ℝ)+Ex.card+(m:ℝ)*((Ex.card:ℝ)+D.card+(contactSeeds I Z).card) := by exact_mod_cast hcard
  refine ⟨S,⟨fun i hi=>(hclosed i hi).1,?_,fun i hi=>(hclosed i hi).2.2,?_,?_⟩,?_⟩
  · apply Finset.disjoint_left.mpr
    intro i hi hJ
    exact (Finset.disjoint_left.mp hdisj hi) (Finset.mem_union_left _ (Finset.mem_union_left _ hJ))
  · intro i hi u hu
    have hJ : i∉I.J := fun h=>Finset.disjoint_left.mp hdisj hi (Finset.mem_union_left _ (Finset.mem_union_left _ h))
    have hExi : i∉Ex := fun h=>Finset.disjoint_left.mp hdisj hi (Finset.mem_union_left _ (Finset.mem_union_right _ h))
    exact (hGood i hJ hExi).2 u hu
  · calc
      _ ≤ (I.touched Z).card+Λ*p+(m:ℝ)*(Λ*p+Λ*p+(I.touched Z).card) :=
        hcard'.trans (add_le_add (add_le_add hU hEx) (mul_le_mul_of_nonneg_left (add_le_add (add_le_add hEx hD) hSeed) (by positivity)))
      _ ≤ (2+3*(m:ℝ))*Λ*I.P := by
        have hp' := mul_le_mul_of_nonneg_left hpP (by linarith : 0≤Λ)
        have ht' := htP.trans (le_mul_of_one_le_left hP0 hΛ)
        have he := mul_le_mul_of_nonneg_left (add_le_add (add_le_add hp' hp') ht') (show 0≤(m:ℝ) by positivity)
        linarith only [ht',hp',he]
  · exact Finset.disjoint_left.mpr (fun i hi hd=>Finset.disjoint_left.mp hdisj hi (Finset.mem_union_right _ hd))
end ChaosF.Proofs
