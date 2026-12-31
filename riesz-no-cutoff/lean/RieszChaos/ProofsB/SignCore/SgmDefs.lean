module

public import RieszChaos.ProofsB.SignCore.SgtDefs
public import RieszChaos.ProofsB.SignCore.SgaEndpoint
public import RieszChaos.ProofsB.S5.Limit.S5LimitCore
public import RieszChaos.ProofsB.Sign.SignPotential
public import RieszChaos.ProofsB.Cut.TrialTransfer

/-! # Local coordinates for `lem:sign`

The varied marks are the marks `j_e`, one for each block, in the scaled coordinates
`(X, hV)/b'`, listed as real numbers. -/

@[expose] public section
namespace RieszChaos.ProofsB
open Set Filter MeasureTheory Metric
open scoped ENNReal

/-- The six components of a phase point. -/
abbrev SgmK : Type := Sum (Fin 3) (Fin 3)
/-- The coordinates of the varied marks. -/
abbrev SgmX (r : ℕ) : Type := Fin r × SgmK → ℝ

/-- The point of phase space of each block. -/
noncomputable def sgmPt {r : ℕ} (x : SgmX r) (e : Fin r) : Phase := ∑ a, x (e, a) • phaseBasis a

/-- Parameters: number of particles, time, blocks, offsets, frozen marks. -/
structure SgmPar (D : CutTrial) (r N₀ : ℕ) where
  N : ℕ
  hN : N₀ ≤ N ∧ 1 ≤ N
  s : ℝ
  hs : s ∈ Icc 0 D.T
  blocks : Fin r → SignBlock N
  disj : SignBlocksDisjoint blocks
  u : Fin r → ℝ
  hu : ∀ e, u e ∈ Icc 0 (signH D.row N)
  Z : Config N

variable {D : CutTrial} {r N₀ : ℕ}

/-- The configuration with the varied marks. -/
noncomputable def sgmZ (p : SgmPar D r N₀) (x : SgmX r) : Config p.N :=
  sgaConfig D.row p.blocks p.Z (sgmPt x)

/-- The relative endpoints of the blocks, in coordinates. -/
noncomputable def sgmY (n : ℕ) (p : SgmPar D r N₀) (x : SgmX r) : SgmX r := fun i =>
  phaseCoordB i.2 (sgaEndpoint D.α D.χ D.row D.flow.Φ n p.s p.blocks p.u p.Z (sgmPt x) i.1)

/-- The differential of the endpoint map. -/
noncomputable def sgmA (n : ℕ) (p : SgmPar D r N₀) (x : SgmX r) :
    Matrix (Fin r × SgmK) (Fin r × SgmK) ℝ :=
  Matrix.of fun i j => sgqPd j (fun y => sgmY n p y i) x

/-- Logarithm of the density of the varied marks in the scaled coordinates. -/
noncomputable def sgmL (p : SgmPar D r N₀) (x : SgmX r) : ℝ :=
  ∑ e, (Real.log (D.F p.N p.s (unscalePhase (signBPrime D.row p.N) (signH D.row p.N) (sgmPt x e)))
    + Real.log ((signBPrime D.row p.N ^ 2 / signH D.row p.N) ^ 3))

/-- One component of the difference of the symbols at the predicted end points. -/
noncomputable def sgmSym (n : ℕ) (a : Fin r → Fin 3) (e : Fin r) (p : SgmPar D r N₀)
    (x : SgmX r) : ℝ :=
  let i := sgaLeft (p.blocks e)
  let j := sgaRight (p.blocks e)
  let path := fun k => predictedPath D.α D.χ D.row D.flow.Φ n p.s p.N i j k (p.u e) (sgmZ p x)
  D.a p.N (flowClamp D.T (p.s + p.u e)) (path i) (a e) -
    D.a p.N (flowClamp D.T (p.s + p.u e)) (path j) (a e)

/-- The potential of one block, in the scaled relative coordinates. -/
noncomputable def sgmPot (D : CutTrial) (N : ℕ) (z : Phase) : ℝ :=
  predictionPotential D.α D.χ D.row N (signBPrime D.row N • position z) *
    (1 - D.χ (‖(signBPrime D.row N / signH D.row N) • velocity z‖ / signW D.row N))

/-- The product of the potentials. -/
noncomputable def sgmG (D : CutTrial) (N : ℕ) (y : SgmX r) : ℝ := ∏ e, sgmPot D N (sgmPt y e)

/-- The strict good set of the marks: half the constant, marks at most `N^δ₀ / 2`. -/
def sgmGood (D : CutTrial) (N : ℕ) (s δ₀ : ℝ) : Set (Config N) :=
  {Z | PredictionGoodRow (1/2) D.α D.T D.g D.χ D.row D.flow s N Z} ∩
    {Z | ∀ i, japaneseBracket (Z i) < (N : ℝ) ^ δ₀ / 2}

/-- The good varied marks and their neighbourhood. -/
def sgmGset (δ₀ : ℝ) (p : SgmPar D r N₀) : Set (SgmX r) := {x | sgmZ p x ∈ sgmGood D p.N p.s δ₀}
def sgmU (δ δ₀ : ℝ) (p : SgmPar D r N₀) : Set (SgmX r) := thickening δ (sgmGset δ₀ p)

/-- The link of two labels, both orders, with a small power as margin. -/
noncomputable def sgmLink (D : CutTrial) (N : ℕ) (s κ : ℝ) (Z : Config N) : Sym2 (Fin N) → ℝ :=
  Sym2.lift ⟨fun i j => (N : ℝ) ^ κ *
      (G.linkWeight D.row N D.flow.Φ s Z i j + G.linkWeight D.row N D.flow.Φ s Z j i), fun i j => by
    simp only [add_comm]⟩

/-- The marks of a block. -/
def sgmLam (p : SgmPar D r N₀) (e : Fin r) : Finset (Fin p.N) := (p.blocks e).indices

/-- The contracted edge weights. -/
noncomputable def sgmW₀ (κ : ℝ) (p : SgmPar D r N₀) (x : SgmX r) :
    Sym2 (Fin r ⊕ SgtOut (sgmLam p)) → ℝ :=
  sgtW (sgmLam p) (sgmLink D p.N p.s κ (sgmZ p x))

/-- The weight of a set of blocks. -/
noncomputable def sgmW (κ : ℝ) (m : ℕ) (p : SgmPar D r N₀) (E : Finset (Fin r)) (x : SgmX r) : ℝ :=
  sgqHull (sgwBlock (sgmW₀ κ p x) m) E

/-- The gain. -/
noncomputable def sgmBeta (κ : ℝ) (p : SgmPar D r N₀) : ℝ :=
  (p.N : ℝ) ^ κ * (signBPrime D.row p.N / signH D.row p.N)

end RieszChaos.ProofsB
