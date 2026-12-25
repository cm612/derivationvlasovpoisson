module
public import ChaosF.Section4.Proofs.RegularBlockSlot
public import ChaosF.Section4.Proofs.BlockCountScales

@[expose] public section
namespace ChaosF.Proofs
open Set Classical
set_option backward.isDefEq.respectTransparency false

theorem contact_block_floor (j k : ℕ) (h H : ℝ) (hh : 0<h) (hk : 0<k) (hH : H=(k:ℝ)*h) :
    ⌊(j:ℝ)*h/H⌋₊=j/k := by
  have hk' : (0:ℝ)<k := by exact_mod_cast hk
  rw [hH,show (j:ℝ)*h/((k:ℝ)*h)=(j:ℝ)/k by field_simp]
  apply (Nat.floor_eq_iff (div_nonneg (Nat.cast_nonneg _) hk'.le)).mpr
  constructor
  · exact (le_div_iff₀ hk').mpr (by exact_mod_cast Nat.div_mul_le_self j k)
  · apply (div_lt_iff₀ hk').mpr
    have hm := Nat.mod_lt j hk
    have he := Nat.div_add_mod j k
    have h : j<(j/k+1)*k := by
      rw [Nat.add_mul,one_mul,mul_comm (j/k) k]
      omega
    exact_mod_cast h

theorem contact_block_step_card (J : Finset ℕ) (l k : ℕ)
    (hJ : ∀ j∈J,j/k=l) (hk : 0<k) : J.card≤k := by
  have hsub : J⊆Finset.Ico (l*k) ((l+1)*k) := by
    intro j hj
    have he := hJ j hj
    have h1 := Nat.div_mul_le_self j k
    have h2 := Nat.div_add_mod j k
    have hm := Nat.mod_lt j hk
    rw [he] at h1 h2
    refine Finset.mem_Ico.mpr ⟨h1,?_⟩
    rw [Nat.add_mul,one_mul,mul_comm l k]
    omega
  exact (Finset.card_le_card hsub).trans (by simp [Nat.add_mul])

theorem contact_step_pairs_card {κ : Type*} [DecidableEq κ] (J : Finset ℕ) (S : ℕ→Finset κ) :
    (J.biUnion (fun j=>(S j).image (Prod.mk j))).card=∑ j∈J,(S j).card := by
  rw [Finset.card_biUnion]
  · exact Finset.sum_congr rfl fun j _=>Finset.card_image_of_injective _ (fun x y h=>Prod.mk.inj h |>.2)
  · intro j hj k hk hjk
    apply Finset.disjoint_left.mpr
    intro p hp hpk
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨i',hi',he⟩ := Finset.mem_image.mp hpk
    exact hjk (Prod.mk.inj he).1.symm

end ChaosF.Proofs
