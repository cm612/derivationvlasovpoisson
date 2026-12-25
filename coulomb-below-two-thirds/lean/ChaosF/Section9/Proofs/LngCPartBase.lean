module

public import ChaosF.Section9.Proofs.LngCPartCount

/-! # Common hypotheses and the sets of distinct partners -/

@[expose] public section
namespace ChaosF.Proofs
open S3 (Block sc)
open S9 Set Classical

variable {N : ℕ}

structure lngC_PartBase (P : Pm) (D : Block N) : Prop where
  n : 2 ≤ N
  m : 4 ≤ P.m
  κ : 0 < P.κ ∧ P.κ ≤ lngC_part_δ
  pos : 0 < P.C
  range : D.tf ∈ Icc 0 (2*sc xT N)
  launch : LaunchTests P D
  slabs : SlabTests P D
  visits : TwoVisit P D
  flow : lngC_PartFlow D
  lc : 0 ≤ P.Lc N
  small : P.Lc N ≤ sc lngC_part_δ N
  eight : 8 ≤ sc lngC_part_δ N

noncomputable def lngC_part_set (D : Block N) (a b x : ℝ) (i : Fin N) :=
  Finset.univ.filter fun j => j ∉ D.O ∧ ∃ u, lngC_PartTouch D a b x i j u

noncomputable def lngC_part_hits (D : Block N) (a b x : ℝ) (i : Fin N) (s l : ℝ) :=
  Finset.univ.filter fun j => j ∉ D.O ∧ ∃ u ∈ Icc s (s+l), lngC_PartTouch D a b x i j u

end ChaosF.Proofs
