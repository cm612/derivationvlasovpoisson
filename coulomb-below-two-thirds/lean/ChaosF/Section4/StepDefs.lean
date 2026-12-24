module

public import ChaosF.Section4.FrameDefs

/-! # Part F, Section 4: definitions for the comparison on one step (L3147-4169)

The step `I : Step N` has general scales; it is used with `(h, d)` on inner steps, `(h₁, d₁)` on outer steps and `(h_m, d₁)` on auxiliary intervals (`Step.Scales`).
A direction is a Boolean `back`; the reference array is issued from `I.from' back`.  Quantities of a pair on the reference array are functions of the two marks at that time.
-/

@[expose] public section

namespace ChaosF

open MeasureTheory Set Classical
open scoped ENNReal

/-- `d_+ = (N h)^{-1/2}`. -/
noncomputable def dPlus (h : ℝ) (N : ℕ) : ℝ := (N * h) ^ (-(1 / 2 : ℝ))

namespace Step
variable {N : ℕ} (I : Step N) (E : Env)

/-- The scales of the inner steps. -/
def Inner : Prop := I.h = scH N ∧ I.d = scd N
/-- The pairs of scales used: inner steps, outer steps, and the auxiliary intervals of length `h_m = h₁ N^{-14200 η}` (L6092). -/
def Scales : Prop := I.Inner ∨ (I.h = sch1 N ∧ I.d = scd1 N) ∨ (I.h = powScale (-233783) N ∧ I.d = scd1 N)

/-- The time interval of the step. -/
structure InTime (T : ℝ) : Prop where
  start : 0 ≤ I.a
  order : I.a ≤ I.b
  stop : I.b ≤ T
  length : I.b - I.a ≤ I.h

/-- The Vlasov characteristic at the time `u` issued from the mark `z` at the start of the step. -/
def path (back : Bool) (u : ℝ) (z : Phase) : Phase := E.φ u (I.from' back) z

/-- `r_e = min_I max(ε, |\bar x_e|)`. -/
noncomputable def pr (back : Bool) (z z' : Phase) : ℝ := sInf ((fun u => max (E.ε N) ‖(I.path E back u z).1 - (I.path E back u z').1‖) '' Icc I.a I.b)
/-- `u_e = max(|V_i - V_j|, r_e/h)`. -/
noncomputable def pu (back : Bool) (z z' : Phase) : ℝ := max ‖z.2 - z'.2‖ (I.pr E back z z' / I.h)
/-- `b_e = q/(r_e u_e)`. -/
noncomputable def pb (back : Bool) (z z' : Phase) : ℝ := charge N / (I.pr E back z z' * I.pu E back z z')
/-- Near pairs. -/
def near (back : Bool) (z z' : Phase) : Prop := I.pr E back z z' ≤ dPlus I.h N

/-- `S:prices` on the list `S`; `Z` are the marks at the start of the step.  The paper has `L^{-10}` in the last two maxima, `10` being replaceable by any larger power; since our
constants are chosen later we use `N^{-9/1000}`, which the same counts give on all three pairs of scales. -/
structure Prices (back : Bool) (Λ : ℝ) (S : Finset (Fin N)) (Z : Config N) : Prop where
  speed : ∀ i ∈ S, ‖(Z i).2‖ ≤ logScale N ^ 2
  degree : ∀ i ∈ S, (((S.erase i).filter fun j => I.near E back (Z i) (Z j)).card : ℝ) ≤ Λ
  sum₁ : ∑ i ∈ S, ∑ j ∈ (S.erase i).filter (fun j => I.near E back (Z i) (Z j)), I.pb E back (Z i) (Z j) ^ 2 / I.pu E back (Z i) (Z j) ≤ Λ * I.h
  sum₂ : ∑ i ∈ S, ∑ j ∈ (S.erase i).filter (fun j => I.near E back (Z i) (Z j)), ∑ k ∈ ((S.erase i).erase j).filter (fun k => I.pr E back (Z i) (Z k) ≤ I.d),
    I.h * I.pb E back (Z i) (Z j) * I.pb E back (Z i) (Z k) / I.pr E back (Z i) (Z j) ≤ Λ * (I.h * Real.sqrt (N * I.h ^ 3))
  max₁ : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → I.near E back (Z i) (Z j) → I.pb E back (Z i) (Z j) ^ 2 / I.pu E back (Z i) (Z j) ≤ I.h / likelihoodScale N
  max₂ : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → I.near E back (Z i) (Z j) → I.pb E back (Z i) (Z j) / I.pu E back (Z i) (Z j) ≤ powScale (-9000) N
  max₃ : ∀ i ∈ S, ∀ j ∈ S, ∀ k ∈ S, i ≠ j → i ≠ k → j ≠ k → I.near E back (Z i) (Z j) → I.pr E back (Z i) (Z k) ≤ I.d →
    I.h * I.pb E back (Z i) (Z k) / I.pr E back (Z i) (Z j) ≤ powScale (-9000) N

/-- `d^♭ = d N^{-8/1000}`. -/
noncomputable def dFlat (N : ℕ) : ℝ := scd N * powScale (-8000) N

/-- The strengthened bounds on inner steps (`ν₁ = 207/10000`), including `h b_e/r_e ≤ Ω`. -/
structure InnerPrices (back : Bool) (Λ : ℝ) (S : Finset (Fin N)) (Z : Config N) : Prop where
  sum₂ : ∑ i ∈ S, ∑ j ∈ (S.erase i).filter (fun j => I.near E back (Z i) (Z j)), ∑ k ∈ ((S.erase i).erase j).filter (fun k => I.pr E back (Z i) (Z k) ≤ dFlat N),
    I.h * I.pb E back (Z i) (Z j) * I.pb E back (Z i) (Z k) / I.pr E back (Z i) (Z j) ≤ Λ * (N * I.h ^ 3 * dFlat N)
  max₂ : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → I.near E back (Z i) (Z j) → I.pb E back (Z i) (Z j) / I.pu E back (Z i) (Z j) ≤ powScale (-41400) N
  max₃ : ∀ i ∈ S, ∀ j ∈ S, ∀ k ∈ S, i ≠ j → i ≠ k → j ≠ k → I.near E back (Z i) (Z j) → I.pr E back (Z i) (Z k) ≤ I.d →
    I.h * I.pb E back (Z i) (Z k) / I.pr E back (Z i) (Z j) ≤ powScale (-41400) N
  omega : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → I.near E back (Z i) (Z j) → I.h * I.pb E back (Z i) (Z j) / I.pr E back (Z i) (Z j) ≤ Omega (E.ε N) I.h N

/-- The integrated truncated kernel `(q/h) ∫_I max(r, |\bar X_i - \bar X_l|)^{-3}`: `\bar B` for `r = d`, `B^+` for `r = d_+`. -/
noncomputable def Bker (back : Bool) (r : ℝ) (z z' : Phase) : ℝ :=
  charge N / I.h * ∫ u in I.a..I.b, (max r ‖(I.path E back u z).1 - (I.path E back u z').1‖ ^ 3)⁻¹

/-- `A_{i,S}^{out}(t)` on the reference array, with the exterior force cut at `d'/4`. -/
noncomputable def extImp (χ : ℝ → ℝ) (d' : ℝ) (back : Bool) (Z : Config N) (S : Finset (Fin N)) (t : ℝ) (i : Fin N) : Phase :=
  impulseVec I.h (I.from' back) t fun u => outRow (outForce χ E.ζ (E.ε N) d') E.f u (fun j => I.path E back u (Z j)) S i

section Path
variable (Z : ℝ → Config N)

/-- The bound `C h (h + d_s)` for the position errors of regular labels on inner steps. -/
noncomputable def regErr (C : ℝ) (N : ℕ) : ℝ := C * (scH N * (scH N + scds N))

/-- With position errors at most `δ` (`regErr` on inner steps, `o(d)` on outer steps): the complete output of the contact lemma for a list, in both directions: `C:contact` (2), (3), `S:omitted`, occupancy of balls of radius `D`. -/
structure IsContactList (δ Λ : ℝ) (m₁ : ℕ) (S : Finset (Fin N)) : Prop where
  list : I.IsList Z Λ m₁ S
  error : ∀ i ∈ S, ∀ u ∈ Icc I.a I.b, ∀ back, ‖(Z u i).1 - (I.ref E Z back u i).1‖ ≤ δ
  visit : ∀ back, ∀ i ∈ S, ∀ i', i' ≠ i → (∃ u ∈ Icc I.a I.b, ‖(I.ref E Z back u i).1 - (I.ref E Z back u i').1‖ ≤ I.d / 2) → i' ∈ I.comp Z i
  ball : ∀ u ∈ Icc I.a I.b, ∀ x : Pos, ((S.filter fun i => ‖(Z u i).1 - x‖ ≤ scD N).card : ℝ) ≤ Λ ∧ ∀ back, ((S.filter fun i => ‖(I.ref E Z back u i).1 - x‖ ≤ scD N).card : ℝ) ≤ Λ
  small_ball : ∀ u ∈ Icc I.a I.b, ∀ x : Pos, ((S.filter fun i => ‖(Z u i).1 - x‖ ≤ I.d).card : ℝ) ≤ Λ ∧ ∀ back, ((S.filter fun i => ‖(I.ref E Z back u i).1 - x‖ ≤ I.d).card : ℝ) ≤ Λ
  rows : ∀ i ∈ S, (∫ u in I.a..I.b, ∑ k ∈ Finset.univ.erase i, charge N / max I.d ‖(Z u i).1 - (Z u k).1‖ ^ 3) ≤ Λ * (I.h * charge N / I.d ^ 3) ∧
    ∀ back, (∫ u in I.a..I.b, ∑ k ∈ Finset.univ.erase i, charge N / max I.d ‖(I.ref E Z back u i).1 - (I.ref E Z back u k).1‖ ^ 3) ≤ Λ * (I.h * charge N / I.d ^ 3)
  omitted : ∑ j ∈ Sᶜ, (1 + ‖(Z I.a j).2‖ + ‖(Z I.b j).2‖ + I.h⁻¹ * ∫ u in I.a..I.b, ‖(Z u j).2‖) ≤ Λ * I.P

/-- `D_i^{miss}`: the integrated absolute exterior force differences at `i` from the sources outside `S`, for the kernel `Kout`. -/
noncomputable def miss (Kout : Pos → Pos) (back : Bool) (S : Finset (Fin N)) (i : Fin N) : ℝ :=
  ∑ k ∈ Sᶜ.erase i, ∫ u in I.a..I.b, charge N * ‖Kout ((Z u i).1 - (Z u k).1) - Kout ((I.ref E Z back u i).1 - (I.ref E Z back u k).1)‖

/-- The integrated absolute differences of the full force of the pair `i j`. -/
noncomputable def fdiff (K : Pos → Pos) (back : Bool) (i j : Fin N) : ℝ :=
  ∫ u in I.a..I.b, charge N * ‖K ((Z u i).1 - (Z u j).1) - K ((I.ref E Z back u i).1 - (I.ref E Z back u j).1)‖

/-- `∑_{i ∈ S'} ∫ A(\bar Z_i)·q ∑_{j ∈ S'} (K(X_i-X_j) - K(\bar X_i - \bar X_j))`: the work of the change of the force against the scores at the reference marks. -/
noncomputable def signedWork (K : Pos → Pos) (back : Bool) (S : Finset (Fin N)) : ℝ :=
  ∫ u in I.a..I.b, ∑ i ∈ S, ∑ j ∈ S.erase i, inner ℝ (score E.f u (I.ref E Z back u i))
    (charge N • (K ((Z u i).1 - (Z u j).1) - K ((I.ref E Z back u i).1 - (I.ref E Z back u j).1)))

end Path

/-- `H_{ij}(t) = q D^♯K(\bar x_{ij})^T (A_i - A_j)`, with the derivative of `K` cut to zero below `r`: here `θ` is the radial cutoff (`0` on `|x| ≤ r`, `1` for `|x| ≥ 2 r`).
As a linear form: `w ↦ q θ ⟨A_i - A_j, DK(\bar x_{ij}) w⟩`. -/
noncomputable def Hform (N : ℕ) (E : Env) (χ : ℝ → ℝ) (K : Pos → Pos) (r : ℝ) (t : ℝ) (z z' : Phase) (w : Pos) : ℝ :=
  charge N * ((1 - χ (‖z.1 - z'.1‖ / r)) * inner ℝ (score E.f t z - score E.f t z') (fderiv ℝ K (z.1 - z'.1) w))

/-- The triple sum `signed:main` over a list `S`, with a symmetric factor `g`, `|g| ≤ 1`, evaluated at the marks `Z` at the start of the step. -/
noncomputable def tripleSum (χ : ℝ → ℝ) (K : Pos → Pos) (r d' : ℝ) (back : Bool) (g : Phase → Phase → ℝ) (Z : Config N) (S : Finset (Fin N)) : ℝ :=
  I.h * ∑ i ∈ S, ∑ j ∈ S.erase i, g (Z i) (Z j) * ∫ t in I.a..I.b,
    Hform N E χ K r t (I.path E back t (Z i)) (I.path E back t (Z j)) (I.extImp E χ d' back Z ((Finset.univ.erase i).erase j) t i).1

end Step

namespace S4

/-- The graph of free flights of speed at most `L²` which come within `r` for some `u ∈ [lo, hi]`. -/
def flightGraph {N : ℕ} (r lo hi : ℝ) (Z : Config N) : SimpleGraph (Fin N) :=
  SimpleGraph.fromRel fun i j => ‖(Z i).2‖ ≤ logScale N ^ 2 ∧ ‖(Z j).2‖ ≤ logScale N ^ 2 ∧ ∃ u ∈ Icc lo hi, ‖((Z i).1 + u • (Z i).2) - ((Z j).1 + u • (Z j).2)‖ ≤ r

/-- `w = W N^{-28314 η}` and `r_c' = max(d, h_c' w)`. -/
noncomputable def scw (N : ℕ) : ℝ := powScale (-108590) N
noncomputable def rc' (N : ℕ) : ℝ := max (scd N) (hc' N * scw N)

/-- The affine paths with velocities in the shell `[V₀, V₁]` meet at most `M` of the contacts `(u_j, y_j)` in a time `a`. -/
def ContactTubes {n : ℕ} (u : Fin n → ℝ) (y : Fin n → Pos) (a r M V₀ V₁ : ℝ) : Prop :=
  ∀ (u₀ : ℝ) (x v : Pos), V₀ ≤ ‖v‖ → ‖v‖ ≤ V₁ → ((Finset.univ.filter fun j => u j ∈ Icc u₀ (u₀ + a) ∧ ‖x + (u j - u₀) • v - y j‖ ≤ r).card : ℝ) ≤ M

/-- The speed classes: `|v| ≤ 2L²` with `B = 1`, and `V ≤ |v| < 2V` with `B = V/L²`; the tube counts are needed on the larger shell `[V₀, V₁]`. -/
def SpeedClass (N : ℕ) (B V₀ V₁ : ℝ) (v : Pos) : Prop :=
  (B = 1 ∧ V₀ = 0 ∧ V₁ = 4 * logScale N ^ 2 ∧ ‖v‖ ≤ 2 * logScale N ^ 2) ∨ ∃ V, logScale N ^ 2 ≤ V ∧ B = V / logScale N ^ 2 ∧ V₀ = V / 2 ∧ V₁ = 4 * V ∧ V ≤ ‖v‖ ∧ ‖v‖ ≤ 2 * V

/-- The data available on an inner step after all the reference tests: contact list, prices in both directions, square estimate.  `S₀` is the frozen source list and
`S ⊆ S₀` the list of targets (L3689-3735). -/
structure InnerLists {N : ℕ} (I : Step N) (E : Env) (χ : ℝ → ℝ) (Z : ℝ → Config N) (Λ : ℝ) (m₁ : ℕ) (S₀ S : Finset (Fin N)) : Prop where
  source : I.IsContactList E Z (Step.regErr Λ N) Λ m₁ S₀
  target : I.IsList Z Λ m₁ S
  sub : S ⊆ S₀
  prices : ∀ back, I.Prices E back Λ S₀ (Z (I.from' back)) ∧ I.InnerPrices E back Λ S₀ (Z (I.from' back))
  square : ∀ back, ∃ s : Fin N → ℝ, (∀ i ∈ S₀, ∀ u ∈ Icc I.a I.b, ‖I.dev E Z back u i‖ ≤ s i) ∧ ∑ i ∈ S₀, s i ^ 2 ≤ Λ * scH N
  /-- `S:missplus`: the sources outside `S₀` cost `O_L(h p (q/d² + h))` on `S` and on the near neighbours of `S`. -/
  missplus : ∀ back, ∑ i ∈ S₀.filter (fun i => i ∈ S ∨ ∃ j ∈ S, i ≠ j ∧ I.near E back (Z (I.from' back) i) (Z (I.from' back) j)),
    I.miss E Z (outForce χ E.ζ (E.ε N) I.d) back S₀ i ≤ Λ * (I.h * likelihoodScale N * (charge N / I.d ^ 2 + I.h))
  /-- The relative displacement of all pairs is at most `N^{-ν₁}`. -/
  relative : ∀ back, ∀ i ∈ S₀, ∀ j ∈ S₀, i ≠ j → ∀ u ∈ Icc I.a I.b, ‖((Z u i).1 - (Z u j).1) - ((I.ref E Z back u i).1 - (I.ref E Z back u j).1)‖ ≤
    Λ * powScale (-20700) N * max (E.ε N) ‖(I.ref E Z back u i).1 - (I.ref E Z back u j).1‖

/-- `a₁ = h + a₀ + h (q/d³)(h + d_s)` on inner steps, and `A_* = 1 + N h² a₁` (L3611-3612). -/
noncomputable def aOne (N : ℕ) : ℝ := scH N + a0 (scd N) N + scH N * (charge N / scd N ^ 3) * (scH N + scds N)
noncomputable def aStep (N : ℕ) : ℝ := 1 + N * scH N ^ 2 * aOne N

end S4

end ChaosF
