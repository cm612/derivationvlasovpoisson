module

public import ChaosF.Section4.StepDefs

/-! # `signed_to_triple` (L3884-4075): definitions and the statements of the pieces

The assembly is `stt_assembly` in `SttTop.lean`.  Pieces: `stt_Identity`, `stt_LinPiece`, `stt_MeanPiece`, `stt_SrcPiece`, `stt_InnPiece`, `stt_ExtPiece`;
auxiliary statements used to prove them: `stt_Taylor`, `stt_PairRem` (for the linearisation), `stt_FarTest` (the new product test, for `src` and `inn`). -/

@[expose] public section

namespace ChaosF.Proofs
open Set MeasureTheory Finset Classical ChaosF.S4

variable {N : ℕ}

/-- `r_* = ε N^{-ν₁/2}`. -/
noncomputable def stt_r (E : Env) (N : ℕ) : ℝ := E.ε N * powScale (-10350) N

/-- `∫_{from'}^t (t-v) F(v) dv`. -/
noncomputable def stt_duh (I : Step N) (back : Bool) (F : ℝ → Pos) (t : ℝ) : Pos := ∫ v in (I.from' back)..t, (t - v) • F v

/-- `∑_{i≠j∈S} ∫_I H_ij(t)·W_ij(t) dt`. -/
noncomputable def stt_sumH (E : Env) (χ : ℝ → ℝ) (Z : ℝ → Config N) (I : Step N) (back : Bool) (S : Finset (Fin N))
    (W : Fin N → Fin N → ℝ → Pos) : ℝ :=
  ∑ i ∈ S, ∑ j ∈ S.erase i, ∫ t in I.a..I.b, Step.Hform N E χ (nearK E χ N) (stt_r E N) t
    (I.path E back t (Z (I.from' back) i)) (I.path E back t (Z (I.from' back) j)) (W i j t)

/-- Actual force of the repeated source `j`. -/
noncomputable def stt_Fsrc (E : Env) (Z : ℝ → Config N) (i j : Fin N) (v : ℝ) : Pos := charge N • E.K N ((Z v i).1 - (Z v j).1)
/-- Actual inner forces (split at `d♭/4`) of the other sources. -/
noncomputable def stt_Fin (E : Env) (χ : ℝ → ℝ) (Z : ℝ → Config N) (i j : Fin N) (v : ℝ) : Pos :=
  ∑ k ∈ (univ.erase i).erase j, charge N • radialForce χ (E.K N) (Step.dFlat N / 4) ((Z v i).1 - (Z v k).1)
/-- Exterior force differences of the other sources. -/
noncomputable def stt_Fext (E : Env) (χ : ℝ → ℝ) (Z : ℝ → Config N) (I : Step N) (back : Bool) (i j : Fin N) (v : ℝ) : Pos :=
  ∑ k ∈ (univ.erase i).erase j, charge N • (outForce χ E.ζ (E.ε N) (Step.dFlat N) ((Z v i).1 - (Z v k).1) -
    outForce χ E.ζ (E.ε N) (Step.dFlat N) ((I.ref E Z back v i).1 - (I.ref E Z back v k).1))
/-- The share of the mean field assigned to `j`. -/
noncomputable def stt_Fmean (E : Env) (Z : ℝ → Config N) (I : Step N) (back : Bool) (i : Fin N) (v : ℝ) : Pos :=
  ((N : ℝ) - 1)⁻¹ • ChaosF.E E.f v (I.ref E Z back v i).1

/-! ## The five error terms -/

/-- The type of an error term on a list. -/
abbrev stt_Term := ∀ N : ℕ, Env → (ℝ → Config N) → Step N → Bool → Finset (Fin N) → ℝ

/-- Linearisation of the force difference. -/
noncomputable def stt_tLin (χ : ℝ → ℝ) : stt_Term := fun N E Z I back S =>
  I.signedWork E Z (nearK E χ N) back S - stt_sumH E χ Z I back S (fun i _ t => (Z t i).1 - (I.ref E Z back t i).1)
noncomputable def stt_tMean (χ : ℝ → ℝ) : stt_Term := fun _ E Z I back S =>
  stt_sumH E χ Z I back S (fun i _ => stt_duh I back (stt_Fmean E Z I back i))
noncomputable def stt_tSrc (χ : ℝ → ℝ) : stt_Term := fun _ E Z I back S =>
  stt_sumH E χ Z I back S (fun i j => stt_duh I back (stt_Fsrc E Z i j))
noncomputable def stt_tInn (χ : ℝ → ℝ) : stt_Term := fun _ E Z I back S =>
  stt_sumH E χ Z I back S (fun i j => stt_duh I back (stt_Fin E χ Z i j))
noncomputable def stt_tExt (χ : ℝ → ℝ) : stt_Term := fun _ E Z I back S =>
  stt_sumH E χ Z I back S (fun i j => stt_duh I back (stt_Fext E χ Z I back i j))

/-- The difference estimated by `signed_to_triple`. -/
noncomputable def stt_tAll (χ : ℝ → ℝ) : stt_Term := fun N E Z I back S =>
  I.signedWork E Z (nearK E χ N) back S -
    I.tripleSum E χ (nearK E χ N) (E.ε N * powScale (-10350) N) (Step.dFlat N) back (fun _ _ => 1) (Z (I.from' back)) S

/-- **P1**, the exact identity. -/
def stt_Identity (χ : ℝ → ℝ) (pad Cf cf : ℝ) : Prop :=
  ∀ (N : ℕ) (E : Env), E.Good pad Cf cf → ∀ I : Step N, I.InTime E.T → 0 < I.h → 2 ≤ N → 0 < E.ε N →
    ∀ Z : ℝ → Config N, E.Solution Z → ∀ (back : Bool) (S : Finset (Fin N)),
      stt_tAll χ N E Z I back S =
        stt_tLin χ N E Z I back S + stt_tSrc χ N E Z I back S + stt_tInn χ N E Z I back S + stt_tExt χ N E Z I back S -
          stt_tMean χ N E Z I back S

/-- The common shape of the error bounds: a consequence of tests, on every sublist of a pruned list of targets. -/
def stt_Piece (χ : ℝ → ℝ) (T pad Cf cf : ℝ) (r : RunConst) (term : stt_Term) : Prop :=
  ∀ a : ℝ, 0 < a → ∀ (Cl : ℝ) (ml m₁ : ℕ), ∃ C : ℝ, 0 < C ∧ ∃ m mt : ℕ, ∀ (C' : ℝ) (m' : ℕ), ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ,
    ∀ E : Env, E.Good pad Cf cf → E.T = T → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
    Tested (N := N) E a mt fun Z te => ∀ R : Run N, R.Valid E Z te pad Cf cf r → ∀ j < nSteps (innerLen T N) te, let I := R.inner E Z te j
      ∀ S₀ S : Finset (Fin N), InnerLists I E χ Z (Cl * logScale N ^ ml) m₁ S₀ S → ∃ S₁ ⊆ S, I.IsList Z (C * logScale N ^ m) m₁ S₁ ∧
        ∀ back, ∀ S' ⊆ S₁, I.IsList Z (C' * logScale N ^ m') m₁ S' →
          |term N E Z I back S'| ≤ (N : ℝ) ^ (-c) * (likelihoodScale N * scH N)

/-- **P2** -/
def stt_LinPiece (χ : ℝ → ℝ) (T pad Cf cf : ℝ) (r : RunConst) : Prop := stt_Piece χ T pad Cf cf r (stt_tLin χ)
/-- **P3** -/
def stt_MeanPiece (χ : ℝ → ℝ) (T pad Cf cf : ℝ) (r : RunConst) : Prop := stt_Piece χ T pad Cf cf r (stt_tMean χ)
/-- **P4** -/
def stt_SrcPiece (χ : ℝ → ℝ) (T pad Cf cf : ℝ) (r : RunConst) : Prop := stt_Piece χ T pad Cf cf r (stt_tSrc χ)
/-- **P5** -/
def stt_InnPiece (χ : ℝ → ℝ) (T pad Cf cf : ℝ) (r : RunConst) : Prop := stt_Piece χ T pad Cf cf r (stt_tInn χ)
/-- **P6** -/
def stt_ExtPiece (χ : ℝ → ℝ) (T pad Cf cf : ℝ) (r : RunConst) : Prop := stt_Piece χ T pad Cf cf r (stt_tExt χ)

/-! ## The linearisation -/

/-- The integrable envelope of the derivative of the kernel: `ε⁻² (ε/|y|)^{1/2}` in the core, `|y|⁻²` outside. -/
noncomputable def stt_env (ε : ℝ) (y : Pos) : ℝ := if ‖y‖ ≤ 2 * ε then ε⁻¹ ^ 2 * Real.sqrt (ε / ‖y‖) else (‖y‖ ^ 2)⁻¹

/-- `K x - K y - θ(y) DK(y) (x-y)` for `K = K^R`. -/
noncomputable def stt_rem (E : Env) (χ : ℝ → ℝ) (N : ℕ) (x y : Pos) : Pos :=
  nearK E χ N x - nearK E χ N y - (1 - χ (‖y‖ / stt_r E N)) • fderiv ℝ (nearK E χ N) y (x - y)

/-- **P2a**, the pointwise Taylor bound of the kernel: gain `δ ε/r_*` outside `2 r_*`, and the core power below. -/
def stt_Taylor (χ : ℝ → ℝ) (pad Cf cf : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ E : Env, E.Good pad Cf cf → ∀ N ≥ N₀, ∀ x y : Pos, y ≠ 0 → ∀ δ : ℝ, 0 ≤ δ → δ ≤ powScale (-20000) N →
    ‖x - y‖ ≤ δ * max (E.ε N) ‖y‖ →
    ‖stt_rem E χ N x y‖ ≤ C * δ * (δ * E.ε N / stt_r E N * stt_env (E.ε N) y +
      (if ‖y‖ < 2 * stt_r E N then (E.ε N)⁻¹ ^ 2 * (E.ε N / ‖y‖) ^ sigmaStar else 0))

/-- **P2b**, the integrated remainder of one near pair (the analogue of `FdiffPairInput`). -/
def stt_PairRem (χ : ℝ → ℝ) (T pad Cf cf Cl : ℝ) (ml : ℕ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ m N₀ : ℕ, ∀ E : Env, E.Good pad Cf cf → E.T = T → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ I : Step N, I.Inner → I.InTime T →
    ∀ Z : ℝ → Config N, E.Solution Z → ∀ back, ∀ S₀ : Finset (Fin N), I.Prices E back (Cl * logScale N ^ ml) S₀ (Z (I.from' back)) →
      ∀ i ∈ S₀, ∀ j ∈ S₀, i ≠ j → I.near E back (Z (I.from' back) i) (Z (I.from' back) j) → ∀ Δ : ℝ, 0 ≤ Δ → Δ ≤ 1 / 2 →
        (∀ u ∈ Icc I.a I.b, ‖((Z u i).1 - (Z u j).1) - ((I.ref E Z back u i).1 - (I.ref E Z back u j).1)‖ ≤
          Δ * max (E.ε N) ‖(I.ref E Z back u i).1 - (I.ref E Z back u j).1‖) →
        (∀ u ∈ Icc I.a I.b, ‖((Z u i).1 - (Z u j).1) - ((I.ref E Z back u i).1 - (I.ref E Z back u j).1)‖ ≤
          Cl * logScale N ^ ml * powScale (-20700) N * max (E.ε N) ‖(I.ref E Z back u i).1 - (I.ref E Z back u j).1‖) →
        (∫ u in I.a..I.b, charge N * ‖stt_rem E χ N ((Z u i).1 - (Z u j).1) ((I.ref E Z back u i).1 - (I.ref E Z back u j).1)‖) ≤
          C * logScale N ^ m * (I.pb E back (Z (I.from' back) i) (Z (I.from' back) j) * Δ) * powScale (-9600) N

/-! ## The far pairs: the new product test -/

/-- The two-time kernel `q² ∫∫ |t-v| max(d_+,|x̄(t)|)⁻³ max(d_+,|x̄(v)|)⁻²` (L3999-4011). -/
noncomputable def stt_J (I : Step N) (E : Env) (back : Bool) (z z' : Phase) : ℝ :=
  charge N ^ 2 * ∫ t in I.a..I.b, (max (dPlus I.h N) ‖(I.path E back t z).1 - (I.path E back t z').1‖ ^ 3)⁻¹ *
    ∫ v in I.a..I.b, |t - v| * (max (dPlus I.h N) ‖(I.path E back v z).1 - (I.path E back v z').1‖ ^ 2)⁻¹

/-- The sums over the far pairs of a list: the repeated source and the other inner forces (L4009-4031). -/
structure stt_FarPrices (I : Step N) (E : Env) (back : Bool) (Λ : ℝ) (S : Finset (Fin N)) (Z : Config N) : Prop where
  src : ∑ i ∈ S, ∑ j ∈ (S.erase i).filter (fun j => ¬ I.near E back (Z i) (Z j)), stt_J I E back (Z i) (Z j) ≤ Λ * I.h
  inn : ∑ i ∈ S, ∑ j ∈ (S.erase i).filter (fun j => ¬ I.near E back (Z i) (Z j)),
      ∑ k ∈ ((S.erase i).erase j).filter (fun k => I.pr E back (Z i) (Z k) ≤ Step.dFlat N),
        I.Bker E back (dPlus I.h N) (Z i) (Z j) * I.pb E back (Z i) (Z k) ≤ Λ * (N * I.h * Step.dFlat N)

/-- **P7**, the new product test, after a pruning of the targets. -/
def stt_FarTest (χ : ℝ → ℝ) (T pad Cf cf : ℝ) (r : RunConst) : Prop :=
  ∀ a : ℝ, 0 < a → ∀ (Cl : ℝ) (ml m₁ : ℕ), ∃ C : ℝ, 0 < C ∧ ∃ m mt N₀ : ℕ,
    ∀ E : Env, E.Good pad Cf cf → E.T = T → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
    Tested (N := N) E a mt fun Z te => ∀ R : Run N, R.Valid E Z te pad Cf cf r → ∀ j < nSteps (innerLen T N) te, let I := R.inner E Z te j
      ∀ S₀ S : Finset (Fin N), InnerLists I E χ Z (Cl * logScale N ^ ml) m₁ S₀ S → ∃ S₁ ⊆ S, I.IsList Z (C * logScale N ^ m) m₁ S₁ ∧
        ∀ back, stt_FarPrices I E back (C * logScale N ^ m) S₁ (Z (I.from' back))

end ChaosF.Proofs
