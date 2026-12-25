module
public import ChaosF.Section4.Proofs.ContactMixed
public import ChaosF.Section3.Proofs.EncCountB

@[expose] public section
namespace ChaosF.Proofs
open Set Classical
set_option backward.isDefEq.respectTransparency false

noncomputable def contactPairForce {N : ℕ} (ζ : ℝ → ℝ) (ε : ℝ) (Z : Config N) (i j : Fin N) : Pos :=
  charge N • coreForce ζ ε ((Z i).1-(Z j).1)

theorem contact_pair_force_neg {N : ℕ} (ζ : ℝ → ℝ) (ε : ℝ) (Z : Config N) (i j : Fin N) :
    contactPairForce ζ ε Z j i = -contactPairForce ζ ε Z i j := by
  unfold contactPairForce
  rw [← neg_sub (Z i).1 (Z j).1,coreForce_neg,smul_neg]

/-- Symmetrisation separates the signed velocity part and the spatial
difference at the velocity of the first label. -/
theorem contact_work_split {N : ℕ} (ζ : ℝ → ℝ) (ε : ℝ) (Z : Config N)
    (U : Finset (Fin N)) (g : ℝ → Phase → ℝ) (u : ℝ) :
    ∑ i∈U, ∑ j∈U.erase i,
      Work.Ag g u (Z i).1 (Z i).2 (contactPairForce ζ ε Z i j) =
      (∑ i∈U, ∑ j∈U.filter (fun j => i<j),
        (Work.Ag g u (Z j).1 (Z i).2-Work.Ag g u (Z j).1 (Z j).2) (contactPairForce ζ ε Z i j)) +
      ∑ i∈U, ∑ j∈U.filter (fun j => i<j),
        (Work.Ag g u (Z i).1 (Z i).2-Work.Ag g u (Z j).1 (Z i).2) (contactPairForce ζ ε Z i j) := by
  rw [ec_pair_sym U (fun i w => Work.Ag g u (Z i).1 (Z i).2 w)
    (contactPairForce ζ ε Z) (fun i w => map_neg _ _) (contact_pair_force_neg ζ ε Z)]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j hj
  simp

theorem contact_full_force_split {N : ℕ} (ζ : ℝ → ℝ) (ε : ℝ) (Z : Config N)
    (U : Finset (Fin N)) (i : Fin N) :
    charge N • (∑ j∈Finset.univ.erase i,coreForce ζ ε ((Z i).1-(Z j).1)) =
      (∑ j∈U.erase i,contactPairForce ζ ε Z i j) + Work.acc ζ ε U Z i := by
  have h1 : (Finset.univ.erase i).filter (fun j => j∈U) = U.erase i := by
    ext j; simp
  have h2 : (Finset.univ.erase i).filter (fun j => j∉U) =
      Finset.univ.filter (fun j => j∉U ∧ j≠i) := by ext j; simp; tauto
  unfold contactPairForce Work.acc
  rw [← Finset.smul_sum,← smul_add,← h1,← h2,Finset.sum_filter_add_sum_filter_not]

/-- The full work of the scalar test is the signed velocity part,
the spatial part, and the external acceleration. -/
theorem contact_full_work_split {N : ℕ} (ζ : ℝ → ℝ) (ε : ℝ) (Z : Config N)
    (U : Finset (Fin N)) (g : ℝ → Phase → ℝ) (u : ℝ) :
    ∑ i∈U, Work.Ag g u (Z i).1 (Z i).2
        (charge N • ∑ j∈ Finset.univ.erase i,coreForce ζ ε ((Z i).1-(Z j).1)) =
      (∑ i∈U, ∑ j∈U.filter (fun j => i<j),
        (Work.Ag g u (Z j).1 (Z i).2-Work.Ag g u (Z j).1 (Z j).2) (contactPairForce ζ ε Z i j)) +
      (∑ i∈U, ∑ j∈U.filter (fun j => i<j),
        (Work.Ag g u (Z i).1 (Z i).2-Work.Ag g u (Z j).1 (Z i).2) (contactPairForce ζ ε Z i j)) +
      ∑ i∈U,Work.Ag g u (Z i).1 (Z i).2 (Work.acc ζ ε U Z i) := by
  simp_rw [contact_full_force_split ζ ε Z U,map_add,map_sum,Finset.sum_add_distrib]
  rw [contact_work_split ζ ε Z U g u]

end ChaosF.Proofs
