module
public import ChaosF.Section4.Proofs.ContactComponents
public import ChaosF.Section4.Proofs.ContactBlockPartition

@[expose] public section
namespace ChaosF.Proofs
open Set Finset Classical
set_option backward.isDefEq.respectTransparency false

theorem contact_touched_bound {N : ℕ} (I : Step N) (Z : ℝ → Config N)
    (Ex : Finset (Fin N)) (m : ℕ)
    (hEx : ∀ i,i∉I.J→i∉Ex→(I.regComp Z i).card≤m) :
    (I.touched Z).card≤I.J.card+Ex.card+m*(Ex.card+(contactSeeds I Z).card) := by
  obtain ⟨S,hcard,hdisj,hcomp⟩ := contact_remove_components I Z Ex ∅ m hEx
  have hsub : I.touched Z⊆Sᶜ := by
    intro i hi
    obtain ⟨_,j,hj,hij⟩ := Finset.mem_filter.mp hi
    apply Finset.mem_compl.mpr
    intro his
    have hjs := (hcomp i his).1 hij
    rw [Finset.disjoint_left] at hdisj
    exact hdisj hjs (Finset.mem_union_left _ (Finset.mem_union_left _ hj))
  exact (Finset.card_le_card hsub).trans (by simpa using hcard)

theorem contact_touched_sum {N : ℕ} (J : Finset ℕ) (I : ℕ→Step N) (Z : ℝ → Config N)
    (Ex : ℕ→Finset (Fin N)) (m : ℕ) (p E C : ℝ)
    (hEx : ∀ j∈J,∀ i,i∉(I j).J→i∉Ex j→((I j).regComp Z i).card≤m)
    (hU : ∀ j∈J,((I j).J.card:ℝ)≤p)
    (hExc : ∀ j∈J,((Ex j).card:ℝ)≤E)
    (hSeed : (∑ j∈J,((contactSeeds (I j) Z).card:ℝ))≤C) :
    (∑ j∈J,(((I j).touched Z).card:ℝ))≤(J.card:ℝ)*(p+(1+(m:ℝ))*E)+(m:ℝ)*C := by
  calc
    _ ≤ ∑ j∈J,(((I j).J.card:ℝ)+((Ex j).card:ℝ)+(m:ℝ)*(((Ex j).card:ℝ)+((contactSeeds (I j) Z).card:ℝ))) := by
      apply Finset.sum_le_sum
      intro j hj
      exact_mod_cast contact_touched_bound (I j) Z (Ex j) m (hEx j hj)
    _ ≤ ∑ j∈J,(p+E+(m:ℝ)*(E+((contactSeeds (I j) Z).card:ℝ))) :=
      Finset.sum_le_sum fun j hj=>add_le_add (add_le_add (hU j hj) (hExc j hj))
        (mul_le_mul_of_nonneg_left (add_le_add_left (hExc j hj) _) (by positivity))
    _ = (J.card:ℝ)*(p+(1+(m:ℝ))*E)+(m:ℝ)*(∑ j∈J,((contactSeeds (I j) Z).card:ℝ)) := by
      simp only [mul_add,Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_const,nsmul_eq_mul]
      ring
    _ ≤ _ := add_le_add_right (mul_le_mul_of_nonneg_left hSeed (by positivity)) _

end ChaosF.Proofs
