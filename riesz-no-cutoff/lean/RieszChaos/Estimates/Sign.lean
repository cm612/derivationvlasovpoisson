module

public import RieszChaos.Setting.Profile
public import RieszChaos.Setting.ParticleFlow
public import RieszChaos.Setting.Measures
public import RieszChaos.Infra.Asymptotics
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Cancellation between disjoint predicted pairs (`lem:sign`)

This module states Lemma 9 (`lem:sign`, `eq:sign`) of
`Coulomb-subcritical-rev1.tex`, TeX 1707–1724, using the actual predicted
paths, the cutoff `q = K(χ(|·|/R_*)-χ(|·|/a))`, and the switch indicator
`S_ik` defined by the ellipsoid minimum at TeX 1499–1512.

Blocks are pairs or triples of `Fin N` labels with pairwise-disjoint index
sets.  A triple multiplier depends only on its two indicated initial marks
and satisfies the pointwise `StarBound` `|Θ_ik| ≲_* S_ik`.  The final constant
is uniform over the time `s` and all offsets `u_e ∈ [0,h]`; the exponent `r`
is the block count and `r'` the number of triples.  Integrability of the
product is an explicit conclusion.
-/

@[expose] public section

open Filter MeasureTheory
open scoped Topology InnerProductSpace

namespace RieszChaos

/-! ## Exact scale sequences -/

/-- `h = N^{-x}` from a row of `eq:scales`. -/
noncomputable def signH (row : ScalesRow) (N : ℕ) : ℝ := lengthScale row.h N
/-- `R_* = N^{-z_*}`. -/
noncomputable def signRstar (row : ScalesRow) (N : ℕ) : ℝ := lengthScale row.Rstar N
/-- The coarse prediction radius `b`. -/
noncomputable def signB (row : ScalesRow) (N : ℕ) : ℝ := lengthScale row.b N
/-- The fine prediction radius `b'`. -/
noncomputable def signBPrime (row : ScalesRow) (N : ℕ) : ℝ := lengthScale row.bPrime N
/-- The switch length `m`. -/
noncomputable def signm (row : ScalesRow) (N : ℕ) : ℝ := lengthScale row.m N
/-- The inner force cutoff `a`. -/
noncomputable def signA (row : ScalesRow) (N : ℕ) : ℝ := lengthScale row.a N
/-- The velocity cutoff `w`. -/
noncomputable def signW (row : ScalesRow) (N : ℕ) : ℝ := lengthScale row.w N
/-- The switch weight `M = mb²`. -/
noncomputable def signM (row : ScalesRow) (N : ℕ) : ℝ :=
  signm row N * signB row N ^ 2

/-- The two rows printed in `eq:scales` are the allowed prediction scales. -/
def IsSignScaleRow (row : ScalesRow) : Prop :=
  row = scalesRowSubcritical ∨ row = scalesRowCoulomb

/-- Non-vacuity of the scale-row predicate. -/
theorem exists_isSignScaleRow : ∃ row : ScalesRow, IsSignScaleRow row :=
  ⟨scalesRowSubcritical, Or.inl rfl⟩

/-! ## Pair-dependent predicted paths -/

/-- Pair-dependent predicted paths for every label, with the initial-value,
measurability and omission properties of the construction at TeX 1290–1326. -/
structure PredictionData (α T : ℝ) (f : ℝ → Phase → ℝ)
    (row : ScalesRow) (χ : ℝ → ℝ) where
  predicted : (N : ℕ) → (i j k : Fin N) → ℝ → Config N → Phase
  initial : ∀ N i j k Z, predicted N i j k 0 Z = Z k
  measurable : ∀ N i j k, Measurable (fun p : ℝ × Config N =>
    predicted N i j k p.1 p.2)
  left_omission : ∀ N i j u Z Z', (∀ k, k ≠ j → Z k = Z' k) →
    predicted N i j i u Z = predicted N i j i u Z'
  right_omission : ∀ N i j u Z Z', (∀ k, k ≠ i → Z k = Z' k) →
    predicted N i j j u Z = predicted N i j j u Z'

/-- **Open construction node (predicted paths).**  Under `eq:base` and
`eq:strong`, the finite iteration at TeX 1290–1326 gives pair-dependent
predicted paths with the stated initial, measurability and omission
properties. -/
theorem exists_predictionData {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hα : IsRieszExponent α) (hf : StrongProfile α T f)
    (row : ScalesRow) (hrow : IsSignScaleRow row)
    (χ : ℝ → ℝ) (hχ : SmoothCutoff χ) :
    Nonempty (PredictionData α T f row χ) := by
  sorry

/-- The predicted paths chosen from `exists_predictionData`. -/
noncomputable def chosenPredictionData {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hα : IsRieszExponent α) (hf : StrongProfile α T f)
    (row : ScalesRow) (hrow : IsSignScaleRow row)
    (χ : ℝ → ℝ) (hχ : SmoothCutoff χ) : PredictionData α T f row χ :=
  Classical.choice (exists_predictionData hα hf row hrow χ hχ)

/-! ## The predicted force and multiplier `L_{ij}` -/

/-- The force `q(Y) = K(Y)(χ(|Y|/R_*)-χ(|Y|/a))` of Section 4. -/
noncomputable def predictionForce (α : ℝ) (χ : ℝ → ℝ)
    (row : ScalesRow) (N : ℕ) (Y : Pos) : Pos :=
  (χ (‖Y‖ / signRstar row N) - χ (‖Y‖ / signA row N)) • rieszKernel α Y

/-- The predicted multiplier
`L_{ij}(u) = (ψ_{s+u}(Z_i^*)-ψ_{s+u}(Z_j^*)) · q(X_i^*-X_j^*)
(1-χ(|V_i^*-V_j^*|/w))`. -/
noncomputable def predictionL {α T : ℝ} {f : ℝ → Phase → ℝ}
    {row : ScalesRow} {χ : ℝ → ℝ} (D : PredictionData α T f row χ)
    (s : ℝ) {N : ℕ} (i j : Fin N) (u : ℝ) (Z : Config N) : ℝ :=
  let Zi := D.predicted N i j i u Z
  let Zj := D.predicted N i j j u Z
  ⟪velocityScore f (s + u) Zi - velocityScore f (s + u) Zj,
    predictionForce α χ row N (position Zi - position Zj)⟫_ℝ *
    (1 - χ (‖velocity Zi - velocity Zj‖ / signW row N))

/-! ## The switch ellipsoid and indicator `S_ik` -/

/-- `p = 1/(1-d)`. -/
noncomputable def predictionP (row : ScalesRow) : ℝ := 1 / (1 - (row.d : ℝ))

/-- `θ_l = (l/h)^{1/(1+p)}`. -/
noncomputable def predictionTheta (row : ScalesRow) (N : ℕ) (lval : ℝ) : ℝ :=
  (lval / signH row N) ^ (1 / (1 + predictionP row))

/-- `ρ_l(W) = ((θ_l²+|W|²)/(1+|W|²))^{1/2}`. -/
noncomputable def predictionRho (row : ScalesRow) (N : ℕ) (lval : ℝ)
    (W : Pos) : ℝ :=
  Real.sqrt ((predictionTheta row N lval ^ 2 + ‖W‖ ^ 2) / (1 + ‖W‖ ^ 2))

/-- `B_l(W) = l ρ_l(W)^{-p}`. -/
noncomputable def predictionRadius (row : ScalesRow) (N : ℕ) (lval : ℝ)
    (W : Pos) : ℝ :=
  lval * predictionRho row N lval W ^ (-predictionP row)

/-- The quadratic whose minimum defines the switch ellipsoid. -/
noncomputable def switchQuadratic (row : ScalesRow) (N : ℕ)
    (Y W : Pos) (τ : ℝ) : ℝ :=
  ‖Y + τ • W‖ ^ 2 / predictionRadius row N (signB row N) W ^ 2 +
    τ ^ 2 / signm row N ^ 2

/-- The minimiser `-Y·W/(|W|²+B²/m²)` given at TeX 1505–1506. -/
noncomputable def switchMinimizer (row : ScalesRow) (N : ℕ) (Y W : Pos) : ℝ :=
  -⟪Y, W⟫_ℝ /
    (‖W‖ ^ 2 + predictionRadius row N (signB row N) W ^ 2 / signm row N ^ 2)

/-- The ellipsoid minimum, evaluated at the explicit minimiser. -/
noncomputable def switchMinimum (row : ScalesRow) (N : ℕ) (Y W : Pos) : ℝ :=
  switchQuadratic row N Y W (switchMinimizer row N Y W)

/-- The switch cutoff `C_ik`, using the initial relative marks. -/
noncomputable def switchC (χ : ℝ → ℝ) (row : ScalesRow) (N : ℕ)
    (zi zk : Phase) : ℝ :=
  χ ((1 / 4 : ℝ) * switchMinimum row N
    (position zi - position zk) (velocity zi - velocity zk))

/-- The support indicator `S_ik` (one when the ellipsoid minimum is at most
`8`, zero otherwise). -/
noncomputable def switchS (row : ScalesRow) (N : ℕ) (zi zk : Phase) : ℝ :=
  if switchMinimum row N (position zi - position zk) (velocity zi - velocity zk) ≤ 8
  then 1 else 0

/-- The pointwise multiplier hypothesis `|Θ_ik| ≲_* S_ik`, with one
eventual constant family uniform in `N` and in the two marks.  Applications
must first cut off the velocities to `|v_i|, |v_k| ≤ N^η`, as required by the
switch derivative estimate at TeX 1508–1514. -/
def MultiplierStarBound (Θ S : (N : ℕ) → Phase → Phase → ℝ) : Prop :=
  ∀ η : ℝ, 0 < η → ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop, ∀ zi zk : Phase,
    |Θ N zi zk| ≤ C * (N : ℝ) ^ η * S N zi zk

/-! ## Disjoint pair and triple blocks -/

/-- A pair block, or a triple block with a multiplier depending on the
indicated initial marks `z_i,z_k`. -/
inductive SignBlock (N : ℕ) where
  | pair (i j : Fin N) (hij : i ≠ j) : SignBlock N
  | triple (i j k : Fin N) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (Θ : Phase → Phase → ℝ) : SignBlock N

namespace SignBlock

/-- The labels occurring in a block. -/
def indices {N : ℕ} : SignBlock N → Finset (Fin N)
  | pair i j _ => {i, j}
  | triple i j k _ _ _ _ => {i, j, k}

/-- Whether a block is a triple. -/
def isTriple {N : ℕ} : SignBlock N → Bool
  | pair _ _ _ => false
  | triple _ _ _ _ _ _ _ => true

/-- The multiplier of a block (`1` for a pair). -/
def multiplier {N : ℕ} : SignBlock N → Phase → Phase → ℝ
  | pair _ _ _ => fun _ _ => 1
  | triple _ _ _ _ _ _ Θ => Θ

/-- The two indices used by a triple multiplier; pairs have no such indices. -/
def multiplierIndices {N : ℕ} : SignBlock N → Option (Fin N × Fin N)
  | pair _ _ _ => none
  | triple i _ k _ _ _ _ => some (i, k)

/-- Measurability of the block multiplier. -/
def valid {N : ℕ} : SignBlock N → Prop
  | pair _ _ _ => True
  | triple _ _ _ _ _ _ Θ => Measurable (Function.uncurry Θ)

/-- The block multiplier evaluated on a configuration. -/
def multiplierApply {N : ℕ} (b : SignBlock N) (Z : Config N) : ℝ :=
  match b with
  | pair _ _ _ => 1
  | triple i _ k _ _ _ Θ => Θ (Z i) (Z k)

/-- The value `Θ_e L_{i_ej_e}(u_e)` of a block. -/
noncomputable def value {α T : ℝ} {f : ℝ → Phase → ℝ}
    {row : ScalesRow} {χ : ℝ → ℝ} (D : PredictionData α T f row χ)
    {N : ℕ} (b : SignBlock N) (s u : ℝ) (Z : Config N) : ℝ :=
  match b with
  | pair i j _ => predictionL D s i j u Z
  | triple i j k _ _ _ Θ => Θ (Z i) (Z k) * predictionL D s i j u Z

end SignBlock

/-- Pairwise disjointness of the blocks' label sets. -/
def SignBlocksDisjoint {N r : ℕ} (blocks : Fin r → SignBlock N) : Prop :=
  Pairwise fun e₁ e₂ => Disjoint (SignBlock.indices (blocks e₁))
    (SignBlock.indices (blocks e₂))

/-- Measurability of every multiplier and one uniform `StarBound` for each
block family.  For a pair the comparison is the harmless `1 ≲_* 1`; for a
triple it is exactly `|Θ_ik| ≲_* S_ik`. -/
def SignBlocksValid {r : ℕ} (row : ScalesRow)
    (blocks : (N : ℕ) → Fin r → SignBlock N) : Prop :=
  (∀ N e, SignBlock.valid (blocks N e)) ∧
    ∀ e : Fin r, MultiplierStarBound
      (fun N => SignBlock.multiplier (blocks N e))
      (fun N zi zk => if (blocks N e).isTriple then switchS row N zi zk else 1)

/-- The number of triple blocks. -/
def signTripleCount {N r : ℕ} (blocks : Fin r → SignBlock N) : ℕ :=
  ∑ e : Fin r, if (blocks e).isTriple then 1 else 0

/-- The empty family of blocks, used for non-vacuity checks. -/
def emptySignBlocks (N : ℕ) : Fin 0 → SignBlock N := fun e => Fin.elim0 e

/-- Empty blocks satisfy the multiplier-validity predicate. -/
theorem signBlocksValid_empty (row : ScalesRow) : SignBlocksValid row emptySignBlocks := by
  constructor
  · intro N e
    exact Fin.elim0 e
  · intro e
    exact Fin.elim0 e

/-- Empty blocks are pairwise disjoint. -/
theorem signBlocksDisjoint_empty (N : ℕ) : SignBlocksDisjoint (emptySignBlocks N) := by
  intro e
  exact Fin.elim0 e

/-- The product whose expectation is estimated in `eq:sign`. -/
noncomputable def signProduct {α T : ℝ} {f : ℝ → Phase → ℝ}
    {row : ScalesRow} {χ : ℝ → ℝ} (D : PredictionData α T f row χ)
    {N r : ℕ} (blocks : Fin r → SignBlock N) (s : ℝ)
    (u : Fin r → ℝ) (Z : Config N) : ℝ :=
  ∏ e : Fin r, SignBlock.value D (blocks e) s (u e) Z

/-! ## Lemma 9 -/

/-- Lemma 9 (`lem:sign`) of `Coulomb-subcritical-rev1.tex`, TeX 1707–1724.
For at most `64` pairwise-disjoint blocks, arbitrary valid multipliers and
arbitrary offsets, the product is integrable and its absolute expectation is
bounded by arbitrary polynomial losses times
`M^{r'}(R_*^{2+d}/h)^r`. -/
theorem lemma_sign {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hα : IsRieszExponent α) (hf : StrongProfile α T f)
    (row : ScalesRow) (hrow : IsSignScaleRow row)
    (hd : (row.d : ℝ) ≤ 2 - α)
    (χ : ℝ → ℝ) (hχ : SmoothCutoff χ)
    (r : ℕ) (hr : r ≤ 64)
    (blocks : (N : ℕ) → Fin r → SignBlock N)
    (hvalid : SignBlocksValid row blocks)
    (hdisjoint : ∀ N, SignBlocksDisjoint (blocks N)) :
    let D : PredictionData α T f row χ := chosenPredictionData hα hf row hrow χ hχ
    (∀ N s, s ∈ Set.Icc (0 : ℝ) T → ∀ u : Fin r → ℝ,
      (∀ e, u e ∈ Set.Icc (0 : ℝ) (signH row N)) →
      Integrable (signProduct D (blocks N) s u) (productLaw f s N)) ∧
    ∀ η : ℝ, 0 < η → ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,
      ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ u : Fin r → ℝ,
      (∀ e, u e ∈ Set.Icc (0 : ℝ) (signH row N)) →
        |∫ Z : Config N, signProduct D (blocks N) s u Z ∂productLaw f s N| ≤
          C * (N : ℝ) ^ η * signM row N ^ signTripleCount (blocks N) *
            (signRstar row N ^ (2 + (row.d : ℝ)) / signH row N) ^ r := by
  sorry

end RieszChaos
