module

public import ChaosF.Section9.Proofs.LngCPartSum
public import ChaosF.Section9.Proofs.LngCPartIntegral
public import ChaosF.Section9.Proofs.LngCPartRowBound
public import ChaosF.Section9.Proofs.LngAPartSpeed
public import ChaosF.Section9.Proofs.LngAClosed

/-! # From counts to the impulse along a tracked target -/

@[expose] public section
namespace ChaosF.Proofs
open S3 (Block Entries sc)
open S9 Set Classical

variable {N : ℕ} {D : Block N} {H : Entries N} {a b M v ρ : ℝ}

def lngC_PartMotion (D : Block N) (H : Entries N) : Prop :=
  ∀ u ∈ Icc 0 D.tf, ∀ i, u ≤ entry D H i →
    ‖(D.γ u i).2-(D.γ 0 i).2‖ ≤ sc (xr-2*lngC_part_δ) N / 8

def lngC_PartPair (D : Block N) (H : Entries N) (a b v : ℝ) (u : ℝ) (i j : Fin N) : Prop :=
  j ∉ D.O ∧ u ≤ entry D H j ∧ lngC_PartTrack D i u a ∧
    (lngC_PartTrack D j u b ∨ Sec D j ∧ lngC_PartTrack D j u (-xDm) ∨
      Strong D j ∧ lngC_PartTrack D j u (-xf)) ∧
    D.r u i j ≤ sc xb N ∧ D.w u i j ∈ Icc (sc (-v-lngC_part_δ) N) (sc lngC_part_δ N)

def lngC_PartEstimate (D : Block N) (H : Entries N) (a b M v : ℝ) (i : Fin N) : Prop :=
  ∀ y : ℝ, M ≤ 261/1000+y+lngC_part_δ → ∀ t ∈ Icc 0 D.tf, t ≤ entry D H i →
    ∀ V : ℝ → Finset (Fin N),
      (∀ u ∈ Icc 0 t, ∀ j ∈ V u, lngC_PartPair D H a b v u i j) →
      (∫ u in (0:ℝ)..t, ∑ j∈V u, D.F u i j) ≤ (N:ℝ)^(-lngC_part_δ)*sc y N

end ChaosF.Proofs
