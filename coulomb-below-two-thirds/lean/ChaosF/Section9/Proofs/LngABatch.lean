module

public import ChaosF.Setting.Basic
public import ChaosF.Section3.Proofs.VisitCountsOmit
public import ChaosF.Level0.Proofs.DisjointWitness

/-! # Batches of tuples with disjoint supports for the launch tests -/

@[expose] public section

namespace ChaosF.Proofs

open Set Classical

def lngA_bdis {ι : Type} {N M : ℕ} (X : Fin M → Finset (Fin N))
    (F : Finset (VcBatch ι M)) : Prop :=
  ∀ x ∈ F, ∀ i ∈ x.2, ∀ y ∈ F, ∀ j ∈ y.2,
    (x,i) ≠ (y,j) → Disjoint (X i) (X j)

def lngA_bev {ι : Type} {N M : ℕ} (W : ι → Fin M → Set (Config N))
    (F : Finset (VcBatch ι M)) : Set (Config N) :=
  {Z | ∀ x ∈ F, ∀ i ∈ x.2, Z ∈ W x.1 i}

end ChaosF.Proofs
