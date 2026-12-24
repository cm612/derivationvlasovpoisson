module

public import ChaosF.Section4.StepDefs
public import ChaosF.Section6.PredDefs

/-! # Part F, Section 7: outer steps and auxiliary intervals (L6060-6480), definitions

The outer steps have the scales `(h₁, d₁)`; each is divided into auxiliary intervals of `nAux` inner steps, with the scales `(h_m, d₁)`.  The set `J` which the retained labels must avoid contains `𝓤` and the labels discarded
on the shorter steps; it is a parameter of the step.  The allowance `P` of a step is `p l/h_in` plus the allowances of the inner steps inside.
-/

@[expose] public section

namespace ChaosF

open MeasureTheory Set Classical
open scoped ENNReal

namespace S7

/-- `h_m = h₁ N^{-14200 η}`. -/
noncomputable def scHm : ℕ → ℝ := powScale (-233783)

variable {N : ℕ} (R : Run N) (E : Env) (Z : ℝ → Config N) (te : ℝ)

/-- The number of inner steps in an auxiliary interval. -/
noncomputable def nAux (T : ℝ) (N : ℕ) : ℕ := ⌊scHm N / innerLen T N⌋₊

/-- The fixed set `𝓤` of the block of the outer step `jo`. -/
noncomputable def outU (jo : ℕ) : Finset (Fin N) := R.U E Z te ⌊startOf (outerLen E.T N) jo / blockLen E.T N⌋₊

/-- The outer step number `jo`, with the set `J`. -/
noncomputable def outStep (J : Finset (Fin N)) (jo : ℕ) : Step N where
  a := startOf (outerLen E.T N) jo
  b := endOf (outerLen E.T N) te jo
  h := sch1 N
  d := scd1 N
  J := J
  P := R.outerP E Z te jo

/-- The auxiliary interval number `k` of the outer step `jo`, with the set `J`.  It is used when it starts before the end of the outer step. -/
noncomputable def auxStep (J : Finset (Fin N)) (jo k : ℕ) : Step N where
  a := startOf (outerLen E.T N) jo + k * (nAux E.T N * innerLen E.T N)
  b := min (startOf (outerLen E.T N) jo + (k + 1) * (nAux E.T N * innerLen E.T N)) (endOf (outerLen E.T N) te jo)
  h := scHm N
  d := scd1 N
  J := J
  P := likelihoodScale N * (scHm N / scH N) +
    ∑ i ∈ (Finset.range (nSteps (innerLen E.T N) te)).filter (fun i => i / nInner E.T N = jo ∧ (i % nInner E.T N) / nAux E.T N = k), (R.inner E Z te i).P

/-- The steps of the two longer kinds, before the time `te`. -/
inductive IsLong (J : Finset (Fin N)) (jo : ℕ) : Step N → Prop
  | outer : jo < nSteps (outerLen E.T N) te → IsLong J jo (outStep R E Z te J jo)
  | aux (k : ℕ) : jo < nSteps (outerLen E.T N) te → (auxStep R E Z te J jo k).a < (auxStep R E Z te J jo k).b → IsLong J jo (auxStep R E Z te J jo k)

/-- What is known of the set `J` from the shorter steps (L6103-6144): it contains `𝓤`, has `≤ Λ P_I` members, the other labels stay within `N^{-c} d` of their Vlasov paths and of their free flights from both ends,
and make no contact with `𝓤` within `d`. -/
structure Inherited (I : Step N) (U : Finset (Fin N)) (c Λ : ℝ) : Prop where
  sub : U ⊆ I.J
  card : (I.J.card : ℝ) ≤ Λ * I.P
  error : ∀ i, i ∉ I.J → ∀ u ∈ Icc I.a I.b, ∀ back, ‖(Z u i).1 - (I.ref E Z back u i).1‖ ≤ (N : ℝ) ^ (-c) * I.d ∧
    ‖(Z u i).1 - ((Z (I.from' back) i).1 + (u - I.from' back) • (Z (I.from' back) i).2)‖ ≤ (N : ℝ) ^ (-c) * I.d
  apart : ∀ i, i ∉ I.J → ∀ i' ∈ U, ∀ u ∈ Icc I.a I.b, I.d < ‖(Z u i).1 - (Z u i').1‖

/-- An affine path `u ↦ x + (u - lo) v` on `[lo, hi]`. -/
structure Seg where
  x : Pos
  v : Pos
  lo : ℝ
  hi : ℝ

/-- `u` is a time of the segment, and `y` is within `r` of it at this time. -/
def Seg.Near (σ : Seg) (r u : ℝ) (y : Pos) : Prop := u ∈ Icc σ.lo σ.hi ∧ ‖y - (σ.x + (u - σ.lo) • σ.v)‖ ≤ r

/-! ## Small pairs -/

section Small
variable (I : Step N)

/-- A small pair: `r_e ≤ σ`. -/
def Small (back : Bool) (z z' : Phase) : Prop := I.pr E back z z' ≤ scSigma N

/-- `U(r) = u₀ ε / r`, for `r = r_e ≥ ε`. -/
noncomputable def Uof (back : Bool) (z z' : Phase) : ℝ := scu0 N * E.ε N / I.pr E back z z'

/-- The product tests for the small pairs on the list `S` (L6284-6338), for the marks `Z` at the start of the step in the direction `back`. -/
structure SmallTests (back : Bool) (Λ : ℝ) (S : Finset (Fin N)) (Z : Config N) : Prop where
  /-- Every ball of radius `L³ h` contains `≤ Λ` participants of small pairs. -/
  ball : ∀ x : Pos, ((S.filter fun i => ‖(Z i).1 - x‖ ≤ logScale N ^ 3 * I.h ∧ ∃ j ∈ S, j ≠ i ∧ Small E I back (Z i) (Z j)).card : ℝ) ≤ Λ
  /-- No slow small pair. -/
  slow : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Small E I back (Z i) (Z j) → 2 * Uof E I back (Z i) (Z j) ≤ I.pu E back (Z i) (Z j)
  /-- No slow third label near a small pair. -/
  third : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Small E I back (Z i) (Z j) → ∀ k ∈ S, k ≠ i → k ≠ j → ∀ y ∈ Icc I.d (2 * scDprime N), I.pr E back (Z i) (Z k) ≤ y →
    Uof E I back (Z i) (Z j) * I.d / y ≤ max (y / I.h) ‖(Z i).2 - (Z k).2‖
  /-- The degrees at all radii between `d` and `h` and all effective speeds. -/
  degree : ∀ i ∈ S, ∀ y ∈ Icc I.d I.h, ∀ u : ℝ, y / I.h ≤ u →
    (((S.erase i).filter fun k => I.pr E back (Z i) (Z k) ≤ y ∧ ‖(Z i).2 - (Z k).2‖ ≤ u).card : ℝ) ≤ Λ * (1 + N * I.h * y ^ 2 * u ^ 4)

/-- The labels outside `S₀` stay at distance `≥ h` of `i`, on the physical array and on both reference arrays. -/
def Isolated (Z : ℝ → Config N) (S₀ : Finset (Fin N)) (i : Fin N) : Prop :=
  ∀ k, k ∉ S₀ → ∀ u ∈ Icc I.a I.b, I.h ≤ ‖(Z u i).1 - (Z u k).1‖ ∧ ∀ back, I.h ≤ ‖(I.ref E Z back u i).1 - (I.ref E Z back u k).1‖

/-- The displacement of `i` by the difference between the physical exterior force, cut at `d`, and the field on the reference path. -/
noncomputable def extDisp (χ : ℝ → ℝ) (back : Bool) (Z : ℝ → Config N) (t : ℝ) (i : Fin N) : Pos :=
  ∫ u in (I.from' back)..t, (t - u) • (∑ k ∈ Finset.univ.erase i, charge N • outForce χ E.ζ (E.ε N) I.d ((Z u i).1 - (Z u k).1) - ChaosF.E E.f u (I.ref E Z back u i).1)

/-- The centred reference force above the radius `r` on `i`, integrated from the start of the step. -/
noncomputable def farImp (χ : ℝ → ℝ) (r : ℝ) (back : Bool) (Z : Config N) (t : ℝ) (i : Fin N) : Pos :=
  ∫ u in (I.from' back)..t, (∑ k ∈ Finset.univ.erase i, charge N • outForce χ E.ζ (E.ε N) r ((I.path E back u (Z i)).1 - (I.path E back u (Z k)).1) - ChaosF.E E.f u (I.path E back u (Z i)).1)

end Small

/-! ## The lists of a step -/

/-- What the comparison of two forecasts uses of the step comparison: the frozen list `S₀` with contacts, prices, square estimate, `new:di` and small relative displacements.  All sources outside `S₀` are treated as omitted.
It holds on inner steps (from `InnerLists`) and on the longer steps (`LongLists`). -/
structure StepList (I : Step N) (E : Env) (χ : ℝ → ℝ) (Z : ℝ → Config N) (c Λ : ℝ) (m₁ : ℕ) (S₀ : Finset (Fin N)) : Prop where
  contact : I.IsContactList E Z ((N : ℝ) ^ (-c) * I.d) Λ m₁ S₀
  prices : ∀ back, I.Prices E back Λ S₀ (Z (I.from' back))
  square : ∀ back, ∃ s : Fin N → ℝ, (∀ i ∈ S₀, ∀ u ∈ Icc I.a I.b, ‖I.dev E Z back u i‖ ≤ s i) ∧ ∑ i ∈ S₀, s i ^ 2 ≤ Λ * I.h
  missplus : ∀ back, ∑ i ∈ S₀, I.miss E Z (outForce χ E.ζ (E.ε N) I.d) back S₀ i ≤ Λ * (I.h * I.P * (charge N / I.d ^ 2 + I.h))
  capped : ∀ back, ∀ i, ∑ l ∈ S₀.erase i, min 1 (I.Bker E back I.d (Z (I.from' back) i) (Z (I.from' back) l)) ≤ Λ
  relative : ∀ back, ∀ i ∈ S₀, ∀ j ∈ S₀, i ≠ j → ∀ u ∈ Icc I.a I.b, ‖((Z u i).1 - (Z u j).1) - ((I.ref E Z back u i).1 - (I.ref E Z back u j).1)‖ ≤
    (N : ℝ) ^ (-c) * max (E.ε N) ‖(I.ref E Z back u i).1 - (I.ref E Z back u j).1‖
  /-- `S:pointwise` (L3617-3640) in the form `new:di`: the scaled deviations are bounded by `h a₁`, `a₁ = h + a₀` (`d B_* = q/d²` is a part of `a₀`), and the edges of the label. -/
  pointwise : ∀ back, ∀ i ∈ S₀, ∀ u ∈ Icc I.a I.b, ‖I.dev E Z back u i‖ ≤
    Λ * (I.h * (I.h + a0 I.d N) + ∑ j ∈ (S₀.erase i).filter (fun j => I.pr E back (Z (I.from' back) i) (Z (I.from' back) j) ≤ I.d), I.pb E back (Z (I.from' back) i) (Z (I.from' back) j))

/-- `λ`, `Γ`, `r = d_+/λ`, `γ₀`, `Z₀ = q h/(r γ₀)` of the signed estimate on outer steps (L8424-8434, 8650-8655). -/
noncomputable def scLam : ℕ → ℝ := powScale 108759
noncomputable def scGam : ℕ → ℝ := powScale 108819
noncomputable def scrr (N : ℕ) : ℝ := dPlus (sch1 N) N / scLam N
noncomputable def scZ0 (N : ℕ) : ℝ := charge N * sch1 N / (scrr N * powScale (-10000) N)

/-- The data on a longer step: `S₁` is the contact list with the tests for the small pairs, `S₀ ⊆ S₁` the frozen list. -/
structure LongLists (I : Step N) (E : Env) (χ : ℝ → ℝ) (Z : ℝ → Config N) (c Λ : ℝ) (m₁ : ℕ) (S₁ S₀ : Finset (Fin N)) : Prop where
  source : I.IsContactList E Z ((N : ℝ) ^ (-c) * I.d) Λ m₁ S₁
  sub : S₀ ⊆ S₁
  small : ∀ back, SmallTests E I back Λ S₁ (Z (I.from' back))
  isolated : ∀ back, ∀ i ∈ S₀, ∀ j ∈ S₀, i ≠ j → Small E I back (Z (I.from' back) i) (Z (I.from' back) j) → Isolated E I Z S₁ i
  list : StepList I E χ Z c Λ m₁ S₀
  /-- The far reference force above `D` on isolated vertices (outer steps). -/
  far : I.h = sch1 N → ∀ back, ∀ i ∈ S₀, Isolated E I Z S₁ i → ∀ t ∈ Icc I.a I.b, ‖farImp E I χ (scD N) back (Z (I.from' back)) t i‖ ≤ Λ * (I.h * scD N)
  /-- No weak visit at radii above `r = d_+/λ`, and the rows of the kernel cut at `r` (outer steps, L8640-8670). -/
  gap : I.h = sch1 N → ∀ back, ∀ i ∈ S₀, ∀ l ∈ S₀, i ≠ l → ∀ y, scrr N ≤ y → I.pr E back (Z (I.from' back) i) (Z (I.from' back) l) ≤ y →
    scZ0 N ≤ y * max (y / I.h) ‖(Z (I.from' back) i).2 - (Z (I.from' back) l).2‖
  capped_r : I.h = sch1 N → ∀ back, ∀ i ∈ S₀, ∑ l ∈ S₀.erase i, (min 1 (I.Bker E back (scrr N) (Z (I.from' back) i) (Z (I.from' back) l)) +
    min 1 (I.Bker E back (scrr N) (Z (I.from' back) l) (Z (I.from' back) i))) ≤ Λ

end S7

end ChaosF
