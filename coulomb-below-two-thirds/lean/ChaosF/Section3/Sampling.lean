module

public import ChaosF.Section3.Proofs.ForestTwo
public import ChaosF.Section3.Proofs.ListCounts
public import ChaosF.Section3.Proofs.OneList
public import ChaosF.Section3.Proofs.GroupVisitFinal
public import ChaosF.Section3.Proofs.VisitCounts
public import ChaosF.Section3.Proofs.VisitTwo
public import ChaosF.Section3.Proofs.ForestRate
import ChaosF.Section3.SamplingDefs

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
          markLaw f t₀ {z | τ.Hit₂ φ t₀ K D' τ' z z} ≤ ENNReal.ofReal (C * τ.mean₂ D' τ') :=
  ChaosF.Proofs.visit_probability_proof T pad Cf cf K hK m

/-- The simultaneous counts for one test and for a pair of tests, after the omission of `O_a(p)` labels (L1542-1552). -/
theorem visit_counts (T pad Cf cf a : ℝ) (ha : 0 < a) :
    ∃ Ca : ℝ, 0 < Ca ∧ ∀ K : ℝ, 0 < K → ∀ m : ℕ, ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ f : ℝ → Phase → ℝ, ChaosData T pad Cf cf f → ∀ φ : ℝ → ℝ → Phase → Phase, ReferenceFlow T pad f φ →
      ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ t₀ ∈ Icc 0 T, ∃ G : Set (Config N), SampleGood a 1 (productLaw f t₀ N) G ∧ ∀ Z ∈ G,
        ∃ O : Finset (Fin N), (O.card : ℝ) ≤ Ca * likelihoodScale N ∧ VisitOK φ t₀ Z O m K C :=
  ChaosF.Proofs.visit_counts_proof T pad Cf cf a ha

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
            ENNReal.ofReal (C * N * (τ.len * τ.B ^ 2 * τ.U * R ^ 3) * (N : ℝ) ^ (-c * n)) :=
  ChaosF.Proofs.group_visit_mean_proof T pad Cf cf K c₁ hK hc₁ m m₀

/-- **Lists of test paths** (`pc:list`, L1580-1613), simultaneously for all lists (which may depend on the marks). -/
theorem list_counts (T pad Cf cf a : ℝ) (ha : 0 < a) :
    ∃ Ca : ℝ, 0 < Ca ∧ ∀ K κ c₁ : ℝ, 0 < K → 0 < κ → κ ≤ 1 → 0 < c₁ → ∀ m m₀ : ℕ, ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ f : ℝ → Phase → ℝ, ChaosData T pad Cf cf f → ∀ φ : ℝ → ℝ → Phase → Phase, ReferenceFlow T pad f φ →
      ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ t₀ ∈ Icc 0 T, ∃ G : Set (Config N), SampleGood a 1 (productLaw f t₀ N) G ∧ ∀ Z ∈ G,
        ∃ O : Finset (Fin N), (O.card : ℝ) ≤ Ca * likelihoodScale N ∧ ListOK φ t₀ Z O m m₀ K κ c₁ C :=
  ChaosF.Proofs.list_counts_proof T pad Cf cf a ha

/-- The one-visit test for lists of at most `k` tests, without omission: a binomial tail with a factor `L⁴` beats the `exp(O(k L))` lists on polynomial grids (L2738-2750). -/
theorem one_list_counts (T pad Cf cf a K C₁ : ℝ) (ha : 0 < a) (hK : 0 < K) (hC₁ : 1 ≤ C₁) (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ f : ℝ → Phase → ℝ, ChaosData T pad Cf cf f → ∀ φ : ℝ → ℝ → Phase → Phase, ReferenceFlow T pad f φ →
      ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ t₀ ∈ Icc 0 T, ∀ k : ℝ, likelihoodScale N ≤ k → k ≤ C₁ * likelihoodScale N →
        ∃ G : Set (Config N), SampleGood a 1 (productLaw f t₀ N) G ∧ ∀ Z ∈ G, OneListOK φ t₀ k Z m K C :=
  ChaosF.Proofs.one_list_counts_proof T pad Cf cf a K C₁ ha hK hC₁ m

/-- `forest:rate` (L1645-1656): `N P₀ ≤ P^{2c_* - g - κ}` for the one-mark bound `P₀ = m_{*,2} (θ₂/max(1,U₂)) (θ₂W/J₂)² U₂ R³` of the forest lists. -/
theorem forest_rate :
    ∃ κ : ℝ, 0 < κ ∧ ∀ β : ℝ, BetaRange β → ∀ N : ℕ, 1 ≤ N → ∀ g ∈ Icc cStar EStar, ∀ U₂ k : ℝ, 0 < U₂ → 0 ≤ k →
      N * (forestListSize β N k g U₂ 1 * (theta2 N g / max 1 U₂ * (theta2 N g * sc eW N / J2 N g) ^ 2 * U₂ * sc (-(v1 g) * eP) N ^ 3)) ≤
        k / likelihoodScale N * sc ((2 * cStar - g - κ) * eP) N :=
  ChaosF.Proofs.forest_rate_proof

/-- **The two forest estimates** (L1657-1706).  First, at most `C k P^{(2c_*-g)_+}` disjoint connected bounded sets qualify, relative to any `2k` velocities.  Second, at `g = E_*`, a set of
`n ∈ [k/2, k]` labels cannot be built from at most `γ k` ordinary and auxiliary roots.  The constant `γ` depends only on the exponents, not on the
constants of the lists or on the constant `C₁` in `k ≤ C₁ p`; this is used in the choice of `C_*`. -/
theorem forest_counts (T pad Cf cf : ℝ) (m m₀ : ℕ) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ a K C₁ Λ₀ : ℝ, 0 < a → 0 < K → 1 ≤ C₁ → 0 < Λ₀ → ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ β : ℝ, BetaRange β → ∀ f : ℝ → Phase → ℝ, ChaosData T pad Cf cf f →
      ∀ φ : ℝ → ℝ → Phase → Phase, ReferenceFlow T pad f φ → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ t₀ ∈ Icc 0 T,
      ∀ k : ℝ, likelihoodScale N ≤ k → k ≤ C₁ * likelihoodScale N →
        ∃ G : Set (Config N), SampleGood a 1 (productLaw f t₀ N) G ∧ ∀ Z ∈ G,
          ForestOK₁ φ t₀ β k Z m m₀ K (Λ₀ * logScale N ^ m) C ∧ ForestOK₂ φ t₀ β k Z m m₀ K (Λ₀ * logScale N ^ m) γ :=
  ChaosF.Proofs.forest_counts_proof T pad Cf cf m m₀

end S3

end ChaosF
