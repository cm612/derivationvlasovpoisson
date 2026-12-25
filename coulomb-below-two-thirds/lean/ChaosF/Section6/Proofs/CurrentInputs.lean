module
public import ChaosF.Section7.SignedDefs
public import ChaosF.Section7.OuterRestartDefs
public import ChaosF.Gen.EnvVel

@[expose] public section
namespace ChaosF.Proofs
open Set Finset Classical MeasureTheory ChaosF.S6 ChaosF.S7
open scoped ENNReal

/-- Exact current-step inputs, kept outside the frozen node file. -/
def CurrentShiftInput : Prop :=
  ∀ (P : Prof) (Bs : ℕ→ℝ) (T pad Cf cf : ℝ) (hP : P.Ok) (χ : ℝ→ℝ) (hχ : RadialCutoff χ) (a : ℝ) (ha : 0 < a) (Cl : ℝ) (ml : ℕ),
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∃ m N₀ : ℕ, ∀ (F : Pred) (N : ℕ) (L : Restart N), N₀ ≤ N → F.Setup L.I.a P Bs T pad Cf cf N → L.Ok F (Cl * logScale N ^ ml) → L.InnerL →
      F.OffGood N L.I.a a fun Zh ξ => let Z := shift Zh ξ; ∀ S₀ : Finset (Fin N), L.I.Prices F.E false (Cl * logScale N ^ ml) S₀ Z → ∀ S ⊆ S₀,
        (∀ i ∈ S, ∀ k, k ∉ S₀ → ∀ u ∈ Icc L.I.a L.I.b, dPlus L.I.h N ≤ ‖(F.rel L.I.a Z i k u).1‖) → ∃ O : Finset (Fin N), (O.card : ℝ) ≤ C * logScale N ^ m * likelihoodScale N ∧
          ∑ i ∈ S \ O, ∑ j ∈ (S \ O).erase i, |F.mult L.I.a Z i j * F.work L.I.a Z (Icc L.I.a L.I.b) i j - F.workAt L.I.a Z (ycur F L χ Zh Z i j) (Icc L.I.a L.I.b) i j| ≤ tiny L c

def CurrentSignedInput : Prop :=
  ∀ (P : Prof) (Bs : ℕ→ℝ) (T pad Cf cf : ℝ) (hP : P.Ok) (χ : ℝ→ℝ) (hχ : RadialCutoff χ) (A : ℝ) (hA : 20 ≤ A) (a : ℝ) (ha : 0 < a) (Cl : ℝ) (ml : ℕ),
    ∃ m₀ : ℕ, ∀ m₁ ≥ m₀, ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∃ m N₀ : ℕ, ∀ (F : Pred) (N : ℕ) (L : Restart N), N₀ ≤ N → F.Setup L.I.a P Bs T pad Cf cf N → L.Ok F (Cl * logScale N ^ ml) → L.InnerL →
      F.OffGood N L.I.a a fun Zh ξ => let Z := shift Zh ξ; ∃ S : Finset (Fin N), (Sᶜ.card : ℝ) ≤ C * logScale N ^ m * likelihoodScale N ∧ S ⊆ F.canon L.I.a Z A m₁ ∧
        |∑ i ∈ S, ∑ j ∈ S.filter (fun j => i < j), (F.workAt L.I.a Z (ycur F L χ Zh Z i j) (Icc L.I.a L.I.b) i j - F.workAt L.I.a Z (fun t => (F.rel L.I.a Z i j t).1) (Icc L.I.a L.I.b) i j)| ≤ tiny L c

def CurrentCapInput : Prop :=
  ∀ (P : Prof) (Bs : ℕ→ℝ) (T pad Cf cf : ℝ) (hP : P.Ok) (χ : ℝ→ℝ) (hχ : RadialCutoff χ) (C : ℝ) (m : ℕ),
    ∃ C' : ℝ, 0 < C' ∧ ∃ N₀ : ℕ, ∀ (F : Pred) (N : ℕ) (L : Restart N) (Λ : ℝ), N₀ ≤ N → F.Setup L.I.a P Bs T pad Cf cf N → L.Ok F Λ → L.InnerL → ∀ (Z : Config N) (i j : Fin N) (y : ℝ → Pos), ContDiff ℝ 1 y →
      (∀ t ∈ Icc L.I.a L.I.b, ‖y t‖ + L.I.h * ‖deriv y t‖ ≤ C * logScale N ^ m * dCur L) →
        |F.workAt L.I.a Z (fun t => (F.rel L.I.a Z i j t).1 + y t) (Icc L.I.a L.I.b) i j| ≤ C' * sStar2 F.E N ∧
        ((∀ t ∈ Icc L.I.a L.I.b, 20 * scRf N < ‖(F.rel L.I.a Z i j t).1‖) → F.workAt L.I.a Z (fun t => (F.rel L.I.a Z i j t).1 + y t) (Icc L.I.a L.I.b) i j = 0)

def CurrentSlowInput : Prop :=
  ∀ (P : Prof) (Bs : ℕ→ℝ) (T pad Cf cf : ℝ) (hP : P.Ok) (a : ℝ) (ha : 0 < a) (Cl : ℝ) (ml : ℕ),
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∃ m N₀ : ℕ, ∀ (F : Pred) (N : ℕ) (L : Restart N), N₀ ≤ N → F.Setup L.I.a P Bs T pad Cf cf N → L.Ok F (Cl * logScale N ^ ml) → L.InnerL →
      ∃ G : Set (Config N), SampleGood a 1 (productLaw F.E.f L.I.a N) G ∧ ∀ Z ∈ G, ∃ O : Finset (Fin N), (O.card : ℝ) ≤ C * logScale N ^ m * likelihoodScale N ∧
        ∑ i ∈ Finset.univ \ O, ∑ j ∈ (Finset.univ \ O).erase i, charge N * |∫ t in L.I.a..L.I.b, (1 - P.ω (‖(F.rel L.I.a Z i j F.α).2‖ / scBf N)) *
          inner ℝ (fineK F.E F.Kt N (F.rel L.I.a Z i j t).1) (F.E.s t (F.path L.I.a Z i t) - F.E.s t (F.path L.I.a Z j t))| ≤ tiny L c

def CurrentProjectionInput : Prop :=
  ∀ (P : Prof) (Bs : ℕ→ℝ) (T pad Cf cf : ℝ) (hP : P.Ok),
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ (F : Pred) (N : ℕ) (L : Restart N) (Λ : ℝ), N₀ ≤ N → F.Setup L.I.a P Bs T pad Cf cf N → L.Ok F Λ → L.InnerL → ∀ (Z : Config N) (S : Finset (Fin N)), (∀ i ∈ S, ‖(Z i).2‖ ≤ logScale N ^ 2) →
    |(∫ u in L.I.a..L.I.b, charge N * pairSum S (centredS F.E.s F.E.f (fineK F.E F.Kt N) u) (fun i => F.path L.I.a Z i u)) -
      ∑ i ∈ S, ∑ j ∈ S.filter (fun j => i < j), charge N * ∫ t in L.I.a..L.I.b, inner ℝ (fineK F.E F.Kt N (F.rel L.I.a Z i j t).1) (F.E.s t (F.path L.I.a Z i t) - F.E.s t (F.path L.I.a Z j t))| ≤ tiny L c

/-- The actual shifted-minus-reference pair weight whose signed sum
is controlled at the current step. -/
noncomputable def currentSignedWeight {N : ℕ} (F : Pred) (L : Restart N)
    (χ : ℝ→ℝ) (Zh Z : Config N) (i j : Fin N) : ℝ :=
  F.workAt L.I.a Z (ycur F L χ Zh Z i j) (Icc L.I.a L.I.b) i j -
    F.workAt L.I.a Z (fun t=>(F.rel L.I.a Z i j t).1) (Icc L.I.a L.I.b) i j

/-- Companion target for cur_signed: the same retained list on which
the signed sum is small must also have the row cap for the same weight.
This is a target to prove from the signed-comparison construction, not
a new assumption of the frozen current_step or cur_signed statements.
The manuscript obtains it by imposing the coarse receiver tests and
deleting their exceptional labels *before* colouring into matchings. -/
def CurrentProtectedSignedInput : Prop :=
  ∀ (P : Prof) (Bs : ℕ→ℝ) (T pad Cf cf : ℝ) (hP : P.Ok) (χ : ℝ→ℝ) (hχ : RadialCutoff χ)
    (A : ℝ) (hA : 20≤A) (a : ℝ) (ha : 0 < a) (Cl : ℝ) (ml : ℕ),
    ∃ m₀ : ℕ,∀ m₁≥m₀,∃ C c : ℝ,0 < C ∧ 0 < c ∧ ∃ m N₀ : ℕ,
      ∀ (F : Pred) (N : ℕ) (L : Restart N),N₀≤N→F.Setup L.I.a P Bs T pad Cf cf N→
        L.Ok F (Cl*logScale N^ml)→L.InnerL→
      F.OffGood N L.I.a a fun Zh ξ=>let Z := shift Zh ξ
        ∃ S : Finset (Fin N),(Sᶜ.card:ℝ)≤C*logScale N^m*likelihoodScale N ∧
          S⊆F.canon L.I.a Z A m₁ ∧
          |∑ i∈S,∑ j∈S.filter (fun j=>i < j),currentSignedWeight F L χ Zh Z i j|≤tiny L c ∧
          ∀ i∈S,∑ j∈S.erase i,|currentSignedWeight F L χ Zh Z i j|≤C*logScale N^m*sStar2 F.E N

end ChaosF.Proofs
