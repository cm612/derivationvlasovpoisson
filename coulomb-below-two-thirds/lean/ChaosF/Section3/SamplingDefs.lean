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

/-- The sharp form of `mean₂`: `U₁ U₂ B₁² B₂² ∫∫ |u-u'|^{-3}` over the pairs of times of the two slabs with `|u-u'| ≥ D'/2` (L2814-2830 needs it). -/
noncomputable def meanSharp (D' : ℝ) (τ τ' : VisitTest) : ℝ :=
  τ.U * τ'.U * τ.B ^ 2 * τ'.B ^ 2 * ∫ u in τ.start..(τ.start + τ.len), ∫ u' in τ'.start..(τ'.start + τ'.len),
    if D' / 2 ≤ |u - u'| then (|u - u'| ^ 3)⁻¹ else 0

/-- Visits of `z` to `τ` and of `z'` to `τ'` at times separated by at least `D'`. -/
def Hit₂ (φ : ℝ → ℝ → Phase → Phase) (t₀ K D' : ℝ) (τ τ' : VisitTest) (z z' : Phase) : Prop :=
  ∃ u u', D' ≤ |u - u'| ∧ τ.Hit φ t₀ K u z ∧ τ'.Hit φ t₀ K u' z'

end VisitTest

/-- A set of at most `m₀` labels, connected by group edges between its own members. -/
def IsTreeSet {N : ℕ} (φ : ℝ → ℝ → Phase → Phase) (t₀ : ℝ) (Z : Config N) (m₀ : ℕ) (T : Finset (Fin N)) : Prop :=
  T.Nonempty ∧ T.card ≤ m₀ ∧ ((linkGraph φ t₀ Z).induce (T : Set (Fin N))).Connected

/-- The tubes of the second list in the forest estimate at the level `g` (L1637-1644): straight, width at most `K θ₂ W/J₂`, speed `K U₂`, duration at most `θ₂/max(1,U₂)`;
`U₂ ≥ U_{c,2}/2`.  Shorter tubes are allowed: the set of visits grows with the length, and `B/U₂ ≤ θ₂/max(1,U₂)`. -/
noncomputable def J2 (N : ℕ) (g : ℝ) : ℝ := sc ((T2 g / 3 - 1 / 1000) * eP) N
noncomputable def theta2 (N : ℕ) (g : ℝ) : ℝ := sc (eH - T2 g * eP) N

structure ForestTube (N : ℕ) (g K U₂ : ℝ) (m : ℕ) (τ : VisitTest) : Prop where
  line : ∃ z : Phase, ‖z‖ ≤ (N : ℝ) ^ m ∧ τ.path = fun u => (z.1 + u • z.2, z.2)
  slab : 0 ≤ τ.start ∧ 0 ≤ τ.len ∧ τ.start + τ.len ≤ 3 * sc eH N ∧ τ.len ≤ theta2 N g / max 1 U₂
  width : 0 ≤ τ.B ∧ τ.B ≤ K * (theta2 N g * sc eW N / J2 N g)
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

/-! ## The outcomes of the sample used on a block -/

/-- `visit_counts`. -/
def VisitOK {N : ℕ} (φ : ℝ → ℝ → Phase → Phase) (t₀ : ℝ) (Z : Config N) (O : Finset (Fin N)) (m : ℕ) (K C : ℝ) : Prop :=
  (∀ τ : VisitTest, τ.Ok φ t₀ N m → ((live O fun j => ∃ u, τ.Hit φ t₀ K u (Z j)).card : ℝ) ≤ C * logScale N ^ 4 * (1 + N * τ.mean)) ∧
    ∀ τ τ' : VisitTest, τ.Ok φ t₀ N m → τ'.Ok φ t₀ N m → ∀ D' : ℝ, (N : ℝ) ^ (-(m : ℝ)) ≤ D' →
      ((live O fun j => τ.Hit₂ φ t₀ K D' τ' (Z j) (Z j)).card : ℝ) ≤ C * logScale N ^ 4 * (1 + N * τ.mean₂ D' τ')

/-- `pc:list`: the labels outside `O` with visits to both lists at times separated by `D'`, and the disjoint connected sets of at most `m₀` labels with two designated members making the
visits (for `H² ≪ D'`), are fewer than `C p P^{-κ}`, for all lists of size at most `p P^{-2κ}` with total mean at most `p P^{-2κ}`. -/
def ListOK {N : ℕ} (φ : ℝ → ℝ → Phase → Phase) (t₀ : ℝ) (Z : Config N) (O : Finset (Fin N)) (m m₀ : ℕ) (K κ c₁ C : ℝ) : Prop :=
  ∀ (L₁ L₂ : Finset VisitTest) (D' : ℝ), (∀ τ ∈ L₁ ∪ L₂, τ.Ok φ t₀ N m ∧ τ.B / τ.U ≤ D' / 8) → (N : ℝ) ^ (-(m : ℝ)) ≤ D' →
    (L₁.card : ℝ) ≤ likelihoodScale N * sc (-(2 * κ) * eP) N → (L₂.card : ℝ) ≤ likelihoodScale N * sc (-(2 * κ) * eP) N →
    N * ∑ τ ∈ L₁, ∑ τ' ∈ L₂, τ.meanSharp D' τ' ≤ likelihoodScale N * sc (-(2 * κ) * eP) N →
      ((live O fun j => ∃ τ ∈ L₁, ∃ τ' ∈ L₂, τ.Hit₂ φ t₀ K D' τ' (Z j) (Z j)).card : ℝ) ≤ C * likelihoodScale N * sc (-κ * eP) N ∧
      (sc (2 * eH) N * (N : ℝ) ^ c₁ ≤ D' → ∀ 𝒯 : Finset (Finset (Fin N)), (∀ T ∈ 𝒯, ∀ T' ∈ 𝒯, T ≠ T' → Disjoint T T') →
        (∀ T ∈ 𝒯, Disjoint T O ∧ IsTreeSet φ t₀ Z m₀ T ∧ ∃ j ∈ T, ∃ j' ∈ T, ∃ τ ∈ L₁, ∃ τ' ∈ L₂, τ.Hit₂ φ t₀ K D' τ' (Z j) (Z j')) →
        (𝒯.card : ℝ) ≤ C * likelihoodScale N * sc (-κ * eP) N)

/-- The first forest estimate, for one list at the level `g` and at most `2k` velocities. -/
def ForestOK₁ {N : ℕ} (φ : ℝ → ℝ → Phase → Phase) (t₀ β k : ℝ) (Z : Config N) (m m₀ : ℕ) (K Λ C : ℝ) : Prop :=
  ∀ g, IsLevel N g → cStar ≤ g → ∀ l : ℕ, let U₂ := 2 ^ l * (sc (-(v2 g) * eP) N / 2)
    U₂ ≤ (N : ℝ) ^ m → ∀ Lst : Finset VisitTest, (∀ τ ∈ Lst, ForestTube N g K U₂ m τ) → (Lst.card : ℝ) ≤ forestListSize β N k g U₂ Λ →
      ∀ Vs : Finset Pos, (Vs.card : ℝ) ≤ 2 * k → (∀ v ∈ Vs, ‖v‖ ≤ (N : ℝ) ^ m) →
      ∀ 𝒯 : Finset (Finset (Fin N)), (∀ T ∈ 𝒯, ∀ T' ∈ 𝒯, T ≠ T' → Disjoint T T') →
        (∀ T ∈ 𝒯, IsTreeSet φ t₀ Z m₀ T ∧ ∃ v ∈ Vs, Qualifies φ t₀ Z g K Lst T v) → (𝒯.card : ℝ) ≤ C * k * sc (max (2 * cStar - g) 0 * eP) N

/-- The lists of the second forest estimate: one for each dyadic second speed, at the level `E_*`. -/
def ForestLists (N : ℕ) (β k : ℝ) (m : ℕ) (K Λ : ℝ) (lists : ℕ → Finset VisitTest) : Prop :=
  ∀ l, let U₂ := 2 ^ l * (sc (-(v2 EStar) * eP) N / 2)
    (∀ τ ∈ lists l, ForestTube N EStar K U₂ m τ) ∧ ((N : ℝ) ^ m < U₂ → lists l = ∅) ∧ ((lists l).card : ℝ) ≤ forestListSize β N k EStar U₂ Λ

/-- The second forest estimate. -/
def ForestOK₂ {N : ℕ} (φ : ℝ → ℝ → Phase → Phase) (t₀ β k : ℝ) (Z : Config N) (m m₀ : ℕ) (K Λ γ : ℝ) : Prop :=
  ∀ lists : ℕ → Finset VisitTest, ForestLists N β k m K Λ lists →
    ∀ (S R : Finset (Fin N)) (Aux : Finset Pos) (n : ℕ) (T : Fin n → Finset (Fin N)), IsBuilt φ t₀ Z m₀ m K lists S R Aux T →
      k / 2 ≤ S.card → (S.card : ℝ) ≤ k → γ * k < R.card + Aux.card

/-- The one-visit test for lists of at most `k` tests at a deterministic start (L2738-2750), no omission. -/
def OneListOK {N : ℕ} (φ : ℝ → ℝ → Phase → Phase) (t₀ k : ℝ) (Z : Config N) (m : ℕ) (K C : ℝ) : Prop :=
  ∀ Lst : Finset VisitTest, (Lst.card : ℝ) ≤ k → (∀ τ ∈ Lst, τ.Ok φ t₀ N m) →
    ((Finset.univ.filter fun j => ∃ τ ∈ Lst, ∃ u, τ.Hit φ t₀ K u (Z j)).card : ℝ) ≤ C * logScale N ^ 4 * (k + N * ∑ τ ∈ Lst, τ.mean)

end S3

end ChaosF
