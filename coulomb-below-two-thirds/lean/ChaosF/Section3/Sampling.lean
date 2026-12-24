module

public import ChaosF.Section3.SamplingDefs

/-! # Part F, Section 3: additional sampling on a block (L1494-1706; nodes F-G10 to F-G13)

In each statement about the sample the omitted set `O` has `O_a(p)` labels and the conclusion holds for all labels outside `O`; it is therefore kept when `O` is enlarged, in
particular to the union of the groups of its members (which have at most `m₀` labels outside the set omitted in `groups_tests`).
-/

@[expose] public section

namespace ChaosF

open MeasureTheory Set Classical
open scoped ENNReal

namespace S3

open VisitTest

/-- The one-mark bounds: one visit, and two visits separated by `D'` (`pc:two`), L1511-1541. -/
theorem visit_probability (T pad Cf cf K : ℝ) (hK : 0 < K) (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ f : ℝ → Phase → ℝ, ChaosData T pad Cf cf f → ∀ φ : ℝ → ℝ → Phase → Phase, ReferenceFlow T pad f φ →
      ∀ N : ℕ, N₀ ≤ N → ∀ t₀ ∈ Icc 0 T,
        (∀ τ : VisitTest, τ.Ok φ t₀ N m → markLaw f t₀ {z | ∃ u, τ.Hit φ t₀ K u z} ≤ ENNReal.ofReal (C * τ.mean)) ∧
        ∀ τ τ' : VisitTest, τ.Ok φ t₀ N m → τ'.Ok φ t₀ N m → ∀ D' : ℝ, 0 < D' →
          markLaw f t₀ {z | τ.Hit₂ φ t₀ K D' τ' z z} ≤ ENNReal.ofReal (C * τ.mean₂ D' τ') := by
  sorry

/-- The simultaneous counts for one test and for a pair of tests, after the omission of `O_a(p)` labels (L1542-1552). -/
theorem visit_counts (T pad Cf cf a K : ℝ) (ha : 0 < a) (hK : 0 < K) (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ f : ℝ → Phase → ℝ, ChaosData T pad Cf cf f → ∀ φ : ℝ → ℝ → Phase → Phase, ReferenceFlow T pad f φ →
      ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ t₀ ∈ Icc 0 T, ∃ G : Set (Config N), SampleGood a 1 (productLaw f t₀ N) G ∧ ∀ Z ∈ G,
        ∃ O : Finset (Fin N), (O.card : ℝ) ≤ C * likelihoodScale N ∧
          (∀ τ : VisitTest, τ.Ok φ t₀ N m → ((live O fun j => ∃ u, τ.Hit φ t₀ K u (Z j)).card : ℝ) ≤ C * logScale N ^ 4 * (1 + N * τ.mean)) ∧
          ∀ τ τ' : VisitTest, τ.Ok φ t₀ N m → τ'.Ok φ t₀ N m → ∀ D' : ℝ, (N : ℝ) ^ (-(m : ℝ)) ≤ D' →
            ((live O fun j => τ.Hit₂ φ t₀ K D' τ' (Z j) (Z j)).card : ℝ) ≤ C * logScale N ^ 4 * (1 + N * τ.mean₂ D' τ') := by
  sorry

/-- The two-visit bound for a bounded connected set with designated members, `H² ≪ D'` (L1554-1579): the expected number of tuples of `n` distinct labels, joined along a prescribed tree
of group edges, whose members `i₁`, `i₂` make the two visits, is at most `C N mean₂ N^{-c(n-1)}`; the same for one visit together with a launch velocity in a ball of radius `R`. -/
theorem group_visit_mean (T pad Cf cf K c₁ : ℝ) (hK : 0 < K) (hc₁ : 0 < c₁) (m m₀ : ℕ) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∃ N₀ : ℕ, ∀ f : ℝ → Phase → ℝ, ChaosData T pad Cf cf f → ∀ φ : ℝ → ℝ → Phase → Phase, ReferenceFlow T pad f φ →
      ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ t₀ ∈ Icc 0 T, ∀ n : ℕ, n < m₀ → ∀ parent : Fin n → Fin (n + 1), (∀ u, (parent u).val < u.val + 1) →
      ∀ i₁ i₂ : Fin (n + 1), ∀ τ τ' : VisitTest, τ.Ok φ t₀ N m → τ'.Ok φ t₀ N m →
        let μ := Measure.pi fun _ : Fin (n + 1) => markLaw f t₀
        let tree : Set (Fin (n + 1) → Phase) := {y | ∀ u : Fin n, Linked φ N t₀ (y (parent u)) (y u.succ)}
        (∀ D' : ℝ, sc (2 * eH) N * (N : ℝ) ^ c₁ ≤ D' →
          (N : ℝ≥0∞) ^ (n + 1) * μ (tree ∩ {y | τ.Hit₂ φ t₀ K D' τ' (y i₁) (y i₂)}) ≤ ENNReal.ofReal (C * N * τ.mean₂ D' τ' * (N : ℝ) ^ (-c * n))) ∧
        ∀ (v : Pos) (R : ℝ), 0 < R →
          (N : ℝ≥0∞) ^ (n + 1) * μ (tree ∩ {y | ‖(y i₁).2 - v‖ ≤ R ∧ ∃ u, τ.Hit φ t₀ K u (y i₂)}) ≤
            ENNReal.ofReal (C * N * (τ.len * τ.B ^ 2 * τ.U * R ^ 3) * (N : ℝ) ^ (-c * n)) := by
  sorry

/-- **Lists of test paths** (`pc:list`, L1580-1613): under `pc:list` with a gap `P^{-2κ}` in both conditions, fewer than `C p P^{-κ}` labels outside `O` visit both lists at times separated by
`D'`, simultaneously for all lists (which may depend on the marks); for `H² ≪ D'` also the number of disjoint connected sets of at most `m₀` labels with two designated members making the visits. -/
theorem list_counts (T pad Cf cf a K κ c₁ : ℝ) (ha : 0 < a) (hK : 0 < K) (hκ : 0 < κ) (hκ' : κ ≤ 1) (hc₁ : 0 < c₁) (m m₀ : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ f : ℝ → Phase → ℝ, ChaosData T pad Cf cf f → ∀ φ : ℝ → ℝ → Phase → Phase, ReferenceFlow T pad f φ →
      ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ t₀ ∈ Icc 0 T, ∃ G : Set (Config N), SampleGood a 1 (productLaw f t₀ N) G ∧ ∀ Z ∈ G,
        ∃ O : Finset (Fin N), (O.card : ℝ) ≤ C * likelihoodScale N ∧ ∀ (L₁ L₂ : Finset VisitTest) (D' : ℝ),
          (∀ τ ∈ L₁ ∪ L₂, τ.Ok φ t₀ N m) → (N : ℝ) ^ (-(m : ℝ)) ≤ D' →
          (L₁.card : ℝ) ≤ likelihoodScale N * sc (-(2 * κ) * eP) N → (L₂.card : ℝ) ≤ likelihoodScale N * sc (-(2 * κ) * eP) N →
          (∀ τ ∈ L₁, ∀ τ' ∈ L₂, (N : ℝ) * L₁.card * L₂.card * τ.mean₂ D' τ' ≤ likelihoodScale N * sc (-(2 * κ) * eP) N) →
            ((live O fun j => ∃ τ ∈ L₁, ∃ τ' ∈ L₂, τ.Hit₂ φ t₀ K D' τ' (Z j) (Z j)).card : ℝ) ≤ C * likelihoodScale N * sc (-κ * eP) N ∧
            (sc (2 * eH) N * (N : ℝ) ^ c₁ ≤ D' → ∀ 𝒯 : Finset (Finset (Fin N)), (∀ T ∈ 𝒯, ∀ T' ∈ 𝒯, T ≠ T' → Disjoint T T') →
              (∀ T ∈ 𝒯, Disjoint T O ∧ IsTreeSet φ t₀ Z m₀ T ∧ ∃ j ∈ T, ∃ j' ∈ T, ∃ τ ∈ L₁, ∃ τ' ∈ L₂, τ.Hit₂ φ t₀ K D' τ' (Z j) (Z j')) →
              (𝒯.card : ℝ) ≤ C * likelihoodScale N * sc (-κ * eP) N) := by
  sorry

/-- `forest:rate` (L1645-1656): `N P₀ ≤ P^{2c_* - g - κ}` for the one-mark bound `P₀ = m_{*,2} (θ₂/max(1,U₂)) (θ₂W/J₂)² U₂ R³` of the forest lists. -/
theorem forest_rate :
    ∃ κ : ℝ, 0 < κ ∧ ∀ β : ℝ, BetaRange β → ∀ N : ℕ, 1 ≤ N → ∀ g ∈ Icc cStar EStar, ∀ U₂ k : ℝ, 0 < U₂ → 0 ≤ k →
      N * (forestListSize β N k g U₂ 1 * (theta2 N g / max 1 U₂ * (theta2 N g * sc eW N / J2 N g) ^ 2 * U₂ * sc (-(v1 g) * eP) N ^ 3)) ≤
        k / likelihoodScale N * sc ((2 * cStar - g - κ) * eP) N := by
  sorry

/-- **The two forest estimates** (L1657-1706).  First, at most `C k P^{(2c_*-g)_+}` disjoint connected bounded sets qualify, relative to any `2k` velocities.  Second, at `g = E_*`, a set of
`n ∈ [k/2, k]` labels cannot be built from at most `γ k` ordinary and auxiliary roots; here one list for each dyadic second speed is allowed. -/
theorem forest_counts (T pad Cf cf a K C₁ Λ₀ : ℝ) (ha : 0 < a) (hK : 0 < K) (hC₁ : 1 ≤ C₁) (hΛ₀ : 0 < Λ₀) (m m₀ : ℕ) :
    ∃ C γ : ℝ, 0 < C ∧ 0 < γ ∧ ∃ N₀ : ℕ, ∀ β : ℝ, BetaRange β → ∀ f : ℝ → Phase → ℝ, ChaosData T pad Cf cf f →
      ∀ φ : ℝ → ℝ → Phase → Phase, ReferenceFlow T pad f φ → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ t₀ ∈ Icc 0 T,
      ∀ k : ℝ, likelihoodScale N ≤ k → k ≤ C₁ * likelihoodScale N →
        ∃ G : Set (Config N), SampleGood a 1 (productLaw f t₀ N) G ∧ ∀ Z ∈ G,
          (∀ g, IsLevel N g → cStar ≤ g → ∀ l : ℕ, let U₂ := 2 ^ l * (sc (-(v2 g) * eP) N / 2)
            U₂ ≤ (N : ℝ) ^ m → ∀ Lst : Finset VisitTest, (∀ τ ∈ Lst, ForestTube N g K U₂ m τ) →
              (Lst.card : ℝ) ≤ forestListSize β N k g U₂ (Λ₀ * logScale N ^ m) →
              ∀ Vs : Finset Pos, (Vs.card : ℝ) ≤ 2 * k → (∀ v ∈ Vs, ‖v‖ ≤ (N : ℝ) ^ m) →
              ∀ 𝒯 : Finset (Finset (Fin N)), (∀ T ∈ 𝒯, ∀ T' ∈ 𝒯, T ≠ T' → Disjoint T T') →
                (∀ T ∈ 𝒯, IsTreeSet φ t₀ Z m₀ T ∧ ∃ v ∈ Vs, Qualifies φ t₀ Z g K Lst T v) →
                (𝒯.card : ℝ) ≤ C * k * sc (max (2 * cStar - g) 0 * eP) N) ∧
          ∀ lists : ℕ → Finset VisitTest, (∀ l, let U₂ := 2 ^ l * (sc (-(v2 EStar) * eP) N / 2)
              (∀ τ ∈ lists l, ForestTube N EStar K U₂ m τ) ∧ ((N : ℝ) ^ m < U₂ → lists l = ∅) ∧
              ((lists l).card : ℝ) ≤ forestListSize β N k EStar U₂ (Λ₀ * logScale N ^ m)) →
            ∀ (S R : Finset (Fin N)) (Aux : Finset Pos) (n : ℕ) (T' : Fin n → Finset (Fin N)), IsBuilt φ t₀ Z m₀ m K lists S R Aux T' →
              k / 2 ≤ S.card → (S.card : ℝ) ≤ k → γ * k < R.card + Aux.card := by
  sorry

end S3

end ChaosF
