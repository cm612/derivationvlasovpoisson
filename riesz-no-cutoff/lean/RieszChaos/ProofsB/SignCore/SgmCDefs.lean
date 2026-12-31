module

public import RieszChaos.ProofsB.SignCore.SgmInputs

/-! # Functions of the configuration which dominate the local integrals -/

@[expose] public section
namespace RieszChaos.ProofsB
open Set Filter MeasureTheory Metric
open scoped ENNReal

variable (D : CutTrial) {N r : ℕ}

/-- The product of the block values. -/
noncomputable def sgmcX (n : ℕ) (blocks : Fin r → SignBlock N) (s : ℝ) (u : Fin r → ℝ)
    (Z : Config N) : ℝ := ∏ e, cut_block_value D n (blocks e) s (u e) Z

/-- The product of the multipliers. -/
noncomputable def sgmcT (blocks : Fin r → SignBlock N) (Z : Config N) : ℝ :=
  ∏ e, |(blocks e).multiplierApply Z|

/-- The product of the potentials at the predicted end points. -/
noncomputable def sgmcV (n : ℕ) (blocks : Fin r → SignBlock N) (s : ℝ) (u : Fin r → ℝ)
    (Z : Config N) : ℝ :=
  ∏ e, |sgmPot D N (scalePhase (signBPrime D.row N) (signH D.row N)
    (predictedPath D.α D.χ D.row D.flow.Φ n s N (sgaLeft (blocks e)) (sgaRight (blocks e))
        (sgaRight (blocks e)) (u e) Z -
      predictedPath D.α D.χ D.row D.flow.Φ n s N (sgaLeft (blocks e)) (sgaRight (blocks e))
        (sgaLeft (blocks e)) (u e) Z))|

/-- The contracted edge weights. -/
noncomputable def sgmcW₀ (κ : ℝ) (blocks : Fin r → SignBlock N) (s : ℝ) (Z : Config N) :
    Sym2 (Fin r ⊕ SgtOut fun e => (blocks e).indices) → ℝ :=
  sgtW (fun e => (blocks e).indices) (sgmLink D N s κ Z)

/-- The price of the partitions. -/
noncomputable def sgmcP (κ : ℝ) (m : ℕ) (blocks : Fin r → SignBlock N) (s : ℝ)
    (Z : Config N) : ℝ :=
  sgqPrice (sgqHull (sgwBlock (sgmcW₀ D κ blocks s Z) m))
    ((N : ℝ) ^ κ * (signBPrime D.row N / signH D.row N))

/-- The configurations over which the forests are integrated. -/
def sgmcSet (κ δ₀ : ℝ) (blocks : Fin r → SignBlock N) (s : ℝ) : Set (Config N) :=
  cut_tri_good_marks D s N δ₀ ∩ {Z | ∀ e, 0 ≤ sgmcW₀ D κ blocks s Z e ∧ sgmcW₀ D κ blocks s Z e ≤ 1}

/-- The main dominating function. -/
noncomputable def sgmcMain (κ δ₀ C : ℝ) (m n : ℕ) (blocks : Fin r → SignBlock N) (s : ℝ)
    (u : Fin r → ℝ) : Config N → ℝ≥0∞ :=
  (sgmcSet D κ δ₀ blocks s).indicator fun Z => ENNReal.ofReal
    (C * (signBPrime D.row N)⁻¹ ^ r * ((N : ℝ) ^ κ) ^ r *
      (sgmcT blocks Z * sgmcV D n blocks s u Z * sgmcP D κ m blocks s Z))

/-- The negligible part. -/
noncomputable def sgmcRest (δ₀ C : ℝ) (n : ℕ) (blocks : Fin r → SignBlock N) (s : ℝ)
    (u : Fin r → ℝ) : Config N → ℝ≥0∞ :=
  (sgmGood D N s δ₀)ᶜ.indicator fun Z =>
    ENNReal.ofReal (C * (N : ℝ) ^ C) + ENNReal.ofReal |sgmcX D n blocks s u Z|

/-- The assumption on the multipliers. -/
def SgmcMult (blocks : Fin r → SignBlock N) : Prop :=
  (∀ e, (blocks e).valid) ∧ ∀ e z w, |(blocks e).multiplier z w| ≤
    if (blocks e).isTriple then switchS D.row N z w else 1

end RieszChaos.ProofsB
