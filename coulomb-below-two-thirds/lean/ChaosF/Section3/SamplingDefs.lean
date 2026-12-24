module

public import ChaosF.Section3.GroupsDefs

/-! # Part F, Section 3: additional sampling on a block (L1494-1706; nodes F-G10 to F-G13), definitions -/

@[expose] public section

namespace ChaosF

open MeasureTheory Set Classical
open scoped ENNReal

namespace S3

/-- A test: a path in phase space, a time slab `[start, start + len]`, a width `B` and a speed `U`. -/
structure VisitTest where
  path : ℝ → Phase
  start : ℝ
  len : ℝ
  B : ℝ
  U : ℝ

namespace VisitTest

/-- The mark `z` visits the test, at a time of `J`: its reference is within `B` of the path at relative speed at most `K U`. -/
def Hit (φ : ℝ → ℝ → Phase → Phase) (t₀ K : ℝ) (τ : VisitTest) (u : ℝ) (z : Phase) : Prop :=
  u ∈ Icc τ.start (τ.start + τ.len) ∧ ‖(τ.path u).1 - (ref φ t₀ u z).1‖ ≤ τ.B ∧ ‖(τ.path u).2 - (ref φ t₀ u z).2‖ ≤ K * τ.U

/-- The path is a Vlasov characteristic, or a straight line with `B ≤ U²`, from the box of size `N^m`; the slab lies in `[0,3H]`, `B/U ≤ len`, and the parameters lie between
powers of `N`. -/
structure Ok (φ : ℝ → ℝ → Phase → Phase) (t₀ : ℝ) (N m : ℕ) (τ : VisitTest) : Prop where
  path : ∃ z : Phase, ‖z‖ ≤ (N : ℝ) ^ m ∧ (τ.path = (fun u => ref φ t₀ u z) ∨ (τ.path = fun u => (z.1 + u • z.2, z.2)) ∧ τ.B ≤ τ.U ^ 2)
  slab : 0 ≤ τ.start ∧ τ.start + τ.len ≤ 3 * sc eH N
  mesh : τ.B / τ.U ≤ τ.len
  poly : ∀ x ∈ ({τ.B, τ.U} : Set ℝ), (N : ℝ) ^ (-(m : ℝ)) ≤ x ∧ x ≤ (N : ℝ) ^ m

/-- `a B² U min(1,U³)`. -/
noncomputable def mean (τ : VisitTest) : ℝ := τ.len * τ.B ^ 2 * τ.U * min 1 (τ.U ^ 3)

/-- `a₁ a₂ U₁ U₂ B₁² B₂² / (D')³`, `pc:two`. -/
noncomputable def mean₂ (D' : ℝ) (τ τ' : VisitTest) : ℝ := τ.len * τ'.len * τ.U * τ'.U * τ.B ^ 2 * τ'.B ^ 2 / D' ^ 3

/-- Visits of `z` to `τ` and of `z'` to `τ'` at times separated by at least `D'`. -/
def Hit₂ (φ : ℝ → ℝ → Phase → Phase) (t₀ K D' : ℝ) (τ τ' : VisitTest) (z z' : Phase) : Prop :=
  ∃ u u', D' ≤ |u - u'| ∧ τ.Hit φ t₀ K u z ∧ τ'.Hit φ t₀ K u' z'

end VisitTest

/-- A set of at most `m₀` labels, connected by group edges between its own members. -/
def IsTreeSet {N : ℕ} (φ : ℝ → ℝ → Phase → Phase) (t₀ : ℝ) (Z : Config N) (m₀ : ℕ) (T : Finset (Fin N)) : Prop :=
  T.Nonempty ∧ T.card ≤ m₀ ∧ ((linkGraph φ t₀ Z).induce (T : Set (Fin N))).Connected

/-- The tubes of the second list in the forest estimate at the level `g` (L1637-1644): straight, width `K θ₂ W/J₂`, speed `K U₂`, duration at most `θ₂/max(1,U₂)`;
`U₂ ≥ U_{c,2}/2`. -/
noncomputable def J2 (N : ℕ) (g : ℝ) : ℝ := sc ((T2 g / 3 - 1 / 1000) * eP) N
noncomputable def theta2 (N : ℕ) (g : ℝ) : ℝ := sc (eH - T2 g * eP) N

structure ForestTube (N : ℕ) (g K U₂ : ℝ) (m : ℕ) (τ : VisitTest) : Prop where
  line : ∃ z : Phase, ‖z‖ ≤ (N : ℝ) ^ m ∧ τ.path = fun u => (z.1 + u • z.2, z.2)
  slab : 0 ≤ τ.start ∧ 0 ≤ τ.len ∧ τ.start + τ.len ≤ 3 * sc eH N ∧ τ.len ≤ theta2 N g / max 1 U₂
  width : τ.B = K * (theta2 N g * sc eW N / J2 N g)
  speed : τ.U = U₂

/-- `m_{*,2} = Λ k s² P^{T₂(g)}/(D_g min(1,U₂))`. -/
noncomputable def forestListSize (β : ℝ) (N : ℕ) (k g U₂ Λ : ℝ) : ℝ := Λ * (k * scS β N ^ 2 * sc (T2 g * eP) N / (sc (eD g) N * min 1 U₂))

/-- The set `T` qualifies relative to the velocity `v` for the list `Lst`, at the level `g`: a member has launch velocity within `K U_{c,1}(g)` of `v`, and a (possibly different) member
visits a tube of the list. -/
def Qualifies {N : ℕ} (φ : ℝ → ℝ → Phase → Phase) (t₀ : ℝ) (Z : Config N) (g K : ℝ) (Lst : Finset VisitTest) (T : Finset (Fin N)) (v : Pos) : Prop :=
  (∃ j ∈ T, ‖(Z j).2 - v‖ ≤ K * sc (-(v1 g) * eP) N) ∧ ∃ j ∈ T, ∃ τ ∈ Lst, ∃ u, τ.Hit φ t₀ K u (Z j)

/-- The construction of the set `S` of labels from roots (L1662-1671): `R` ordinary roots, `Aux` auxiliary velocities, and additions `T i`, in this order, each a connected set of at most `m₀`
new labels which qualifies for one of the lists relative to the launch velocity of a previous label or to an auxiliary velocity. -/
structure IsBuilt {N : ℕ} (φ : ℝ → ℝ → Phase → Phase) (t₀ : ℝ) (Z : Config N) (m₀ m : ℕ) (K : ℝ) (lists : ℕ → Finset VisitTest) (S R : Finset (Fin N))
    (Aux : Finset Pos) {n : ℕ} (T : Fin n → Finset (Fin N)) : Prop where
  union : S = R ∪ Finset.univ.biUnion T
  disjoint : (∀ i, Disjoint R (T i)) ∧ ∀ i j, i ≠ j → Disjoint (T i) (T j)
  tree : ∀ i, IsTreeSet φ t₀ Z m₀ (T i)
  aux : ∀ v ∈ Aux, ‖v‖ ≤ (N : ℝ) ^ m
  parent : ∀ i, ∃ l : ℕ, ∃ v : Pos, Qualifies φ t₀ Z EStar K (lists l) (T i) v ∧
    (v ∈ Aux ∨ (∃ j ∈ R, v = (Z j).2) ∨ ∃ i' < i, ∃ j ∈ T i', v = (Z j).2)

end S3

end ChaosF
