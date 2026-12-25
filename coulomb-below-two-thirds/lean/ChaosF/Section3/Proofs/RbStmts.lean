module

public import ChaosF.Section3.MixedDefs

/-! # Part F, Section 3: the open inputs of `reach_bound` (prefix `rch_`)

The three open theorems used by `reach_bound` are recorded as explicit propositions, with the bodies
of `mixed_impulse`, `velocity_centres` and `weighted_tubes` of Mixed.lean (L28-75).  The quantifiers
over `ζ`, `T`, `pad`, `Cf`, `cf`, `m₀`, `m₁` are fixed; all others are inside.
-/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF S3 MeasureTheory Set Classical Filter Topology
open Entries VisitTest

/-- The body of `mixed_impulse` (Mixed.lean, L28-38), with `K CR c₁` quantified. -/
def rch_MixedStmt (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (T pad Cf cf : ℝ) (m₀ m₁ : ℕ) : Prop :=
  ∀ (K CR c₁ : ℝ), RegK T pad Cf cf K → 1 ≤ CR → 0 < c₁ →
    ∃ C : ℝ, 0 < C ∧ ∃ m N₀ : ℕ, ∀ (f : ℝ → Phase → ℝ) (N : ℕ), N₀ ≤ N → 2 ≤ N → ∀ D : Block N, D.ζ = ζ → D.Ready T pad Cf cf m₀ m₁ K CR f →
      ∀ H : Entries N, H.IsHistory D → ∀ n t, H.Prefix D n t →
        let M := fun α : ℝ => C * logScale N ^ m * (D.k * sc eH N * (charge N / D.ε) * sc (α * eP) N / sc eh0 N)
        H.mixed D .medium (H.entry D) (fun _ _ _ => True) t ≤ M aStar ∧ H.mixed D .secondary (H.entry D) (fun _ _ _ => True) t ≤ M aStar ∧
        ∀ (g : ℝ) (stop : Fin N → ℝ), IsLevel N g → cStar ≤ g → (∀ j, 0 ≤ stop j ∧ stop j ≤ H.entry D j) →
          (∀ j, D.kind j = .primary → ∀ u ∈ Icc 0 (min t (stop j)), ‖(D.γ u j).1 - (D.bar u j).1‖ ≤ (N : ℝ) ^ (-c₁) * sc (eB g) N) →
          (g = cStar → H.mixed D .primary stop (fun _ _ _ => True) t ≤ M (2 * cStar)) ∧
          H.mixed D .primary stop (fun u i j => ‖(D.γ u i).2 - (D.bar u j).2‖ ≤ Uc N false g) t ≤ M (2 * cStar)

/-- The body of `velocity_centres` (Mixed.lean, L40-48), with `K CR c₁` quantified. -/
def rch_VelStmt (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (T pad Cf cf : ℝ) (m₀ m₁ : ℕ) : Prop :=
  ∀ (K CR c₁ : ℝ), RegK T pad Cf cf K → 1 ≤ CR → 0 < c₁ →
    ∃ c : ℝ, 0 < c ∧ ∃ m N₀ : ℕ, ∀ (f : ℝ → Phase → ℝ) (N : ℕ), N₀ ≤ N → 2 ≤ N → ∀ D : Block N, D.ζ = ζ → D.Ready T pad Cf cf m₀ m₁ K CR f →
      ∀ H : Entries N, H.IsHistory D → ∀ n t, H.Prefix D n t → ∀ R : ℝ, (N : ℝ) ^ c₁ * sc eW N ≤ R → R ≤ (N : ℝ) ^ (-c₁) →
        ∃ Q : Finset Pos, (Q.card : ℝ) ≤ (N : ℝ) ^ (-c) * D.k ∧ (∀ q ∈ Q, ‖q‖ ≤ (N : ℝ) ^ m) ∧
          ∀ u ∈ Icc 0 t, ∀ i ∈ H.before D n, H.entry D i ≤ u →
            (∃ q ∈ Q, ‖(D.γ u i).2 - q‖ ≤ 100 * R) ∨ ∃ l ∈ H.before D n, H.entry D l ≤ u ∧ ‖(D.γ u i).2 - (D.γ 0 l).2‖ ≤ 100 * R

/-- The body of `weighted_tubes` (Mixed.lean, L64-74), after its colon. -/
def rch_WeightedStmt (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (T pad Cf cf : ℝ) (m₀ m₁ : ℕ) : Prop :=
  ∃ m : ℕ, ∀ K CR : ℝ, RegK T pad Cf cf K → 1 ≤ CR → ∃ C K' : ℝ, 0 < C ∧ 0 < K' ∧ ∃ N₀ : ℕ, ∀ (f : ℝ → Phase → ℝ) (N : ℕ), N₀ ≤ N → 2 ≤ N → ∀ D : Block N, D.ζ = ζ → D.Ready T pad Cf cf m₀ m₁ K CR f →
      ∀ H : Entries N, H.IsHistory D → ∀ n t, H.Prefix D n t → ∀ (r : Bool) (g : ℝ), IsLevel N g → cStar ≤ g → ∀ l : ℕ, let U := 2 ^ l * (Uc N r g / 2)
        U ≤ (N : ℝ) ^ 5 → ∃ (n' : ℕ) (τ : Fin n' → VisitTest) (ω : Fin n' → ℝ),
          (∀ e, 0 ≤ ω e ∧ (∃ z : Phase, ‖z‖ ≤ (N : ℝ) ^ m ∧ (τ e).path = fun u => (z.1 + u • z.2, z.2)) ∧ 0 ≤ (τ e).start ∧ (τ e).start + (τ e).len ≤ 3 * sc eH N ∧
            (τ e).len = thetaR N r g / max 1 U ∧ (τ e).B = K' * (thetaR N r g * sc eW N / Jr N r g) ∧ (τ e).U = U) ∧
          ∑ e, ω e ≤ C * logScale N ^ m * (D.k * (charge N / D.ε) * sc (Tr r g * eP) N / min 1 U) ∧
          ∀ j, D.kind j = .primary → ∀ t₁ ∈ Icc 0 t, ∀ t₂ ∈ Icc t₁ t, t₂ ≤ H.entry D j →
            H.shellImpulse D U t₁ t₂ j ≤ ∑ e ∈ Finset.univ.filter (fun e => ∃ u ∈ Icc t₁ t₂, (τ e).Hit D.φ D.t₀ K' u (D.γ 0 j)), ω e

/-- The body of `reach_bound` (Mixed.lean, L76-83), with `ζ hζ T pad Cf cf m₀ m₁` fixed. -/
def rch_ReachBody (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (T pad Cf cf : ℝ) (m₀ m₁ : ℕ) : Prop :=
  ∃ m : ℕ, ∀ K CR : ℝ, RegK T pad Cf cf K → 1 ≤ CR → ∃ Ks c₁ Λ₀ : ℝ, 0 < Ks ∧ 0 < c₁ ∧ 0 < Λ₀ ∧ ∃ 𝒦 : Finset ℝ, (∀ x ∈ 𝒦, 0 < x ∧ x ≤ 1) ∧ ∀ Cs γ : ℝ, 0 < Cs → 0 < γ → ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∃ m' N₀ : ℕ,
      ∀ (f : ℝ → Phase → ℝ) (N : ℕ), N₀ ≤ N → 2 ≤ N → ∀ D : Block N, D.ζ = ζ → D.Ready T pad Cf cf m₀ m₁ K CR f → SampleTests D m m₀ Ks c₁ (Λ₀ * logScale N ^ m) Cs γ 𝒦 ∅ →
      ∀ H : Entries N, H.IsHistory D → ∀ n t, H.Prefix D n t →
        (∀ g, IsLevel N g → ((H.reach D t g).card : ℝ) ≤ C * logScale N ^ m' * D.k * sc (max (2 * cStar - g) 0 * eP) N) ∧
        H.Y D t ≤ C * logScale N ^ m' * D.k * sc (eD EStar) N ∧ H.Y D t ≤ (N : ℝ) ^ (-c) * D.k * min (sc eH N) (sc eds N)

end ChaosF.Proofs
