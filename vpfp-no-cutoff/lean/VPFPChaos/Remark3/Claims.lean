module

public import VPFPChaos.Remark3.Main
public import VPFPChaos.Remark3.Range
public import VPFPChaos.Endgame.Final

/-! # The claims about Remark 3 and the forward equation, as propositions, and their proofs

`Remark3Claim` and `Remark3ForwardClaim` are the statements of `remark3` and `remark3_forward`; `ForwardRangeClaim` is the
forward equation in the range `k = o(N^{1/3})` of the companion note. `all_claims` is the theorem of `Challenge.lean`. -/

@[expose] public section

namespace VPFPChaos.Remark3

open CoulombCutoff MeasureTheory Set Filter Topology Asymptotics
open VPFPChaos
open scoped NNReal ENNReal

/-- **Remark 3** (L295-323). There are `T₁ > 0` and `C_E`, depending only on `(I, α, M_α, Λ)`, such that every prescribed smooth
probability solution `h` with an initial density of the class satisfies, up to `T₁`: `h ≤ ‖f_in‖_∞`, a bound for the tenth moment in
`v`, and a bounded field; and `h` is the probability solution `f` of Theorem 1(a) on every `[0,T']`, `T' < T`, `T' ≤ T₁`. -/
def Remark3Claim : Prop :=
  ∀ (I : Interaction) (α Mα Λ : ℝ), 0 < α →
    ∃ (T₁ : ℝ≥0) (CE : ℝ), 0 < T₁ ∧ 0 ≤ CE ∧ ∀ fIn : Phase → ℝ, IsInitialDensity I.geom α Mα Λ fIn →
      ∀ (T : ℝ≥0) (h : ℝ → Phase → ℝ), IsSmoothProbSolution I T fIn h →
        (∀ t ∈ Ioo (0 : ℝ) T, t ≤ T₁ → (∀ Λ' : ℝ, 0 < Λ' → Λ' ≤ Λ → (∀ z, fIn z ≤ Λ') → ∀ z, h t z ≤ Λ') ∧
          ∫⁻ z in I.geom.domain, ENNReal.ofReal (‖z.2‖ ^ 10 * h t z) ≤ ENNReal.ofReal CE ∧
          ∀ x, ‖fieldOf I h t x‖ ≤ CE) ∧
        ∀ T' : ℝ≥0, (T' : ℝ) < T → T' ≤ T₁ → ∀ (f : ℝ → Measure Phase) (E : ℝ → Pos → Pos),
          IsProbSolution I T' fIn f E → ∀ t ∈ Ioc (0 : ℝ) T', f t = hDens I.geom h t

/-- **The comparison with a prescribed smooth solution** (L172-176, L295-323): every solution of the forward equation with
symmetric initial laws of bounded entropy converges to `h` in total variation, for `k = o(N^{8/25})` particles, uniformly on `[0,T']`. -/
def Remark3ForwardClaim : Prop :=
  ∀ (I : Interaction) (α Mα Λ : ℝ), 0 < α →
    ∃ T₁ : ℝ≥0, 0 < T₁ ∧ ∀ fIn : Phase → ℝ, IsInitialDensity I.geom α Mα Λ fIn →
      ∀ (T : ℝ≥0) (h : ℝ → Phase → ℝ), IsSmoothProbSolution I T fIn h →
        ∀ T' : ℝ≥0, (T' : ℝ) < T → T' ≤ T₁ →
          ∀ μ : ∀ N : ℕ, Measure (Config N), (∀ N, IsProbabilityMeasure (μ N)) → (∀ N, IsSymmetric (μ N)) →
            HasBoundedEntropy fIn μ → ∀ ν : ∀ N : ℕ, ℝ → Measure (Config N),
              (∀ N, IsForwardSol I T' (μ N) (ν N)) →
              ∀ (k : ℕ → ℕ) (hk : ∀ N, k N ≤ N),
                (fun N : ℕ => (k N : ℝ)) =o[atTop] (fun N : ℕ => (N : ℝ) ^ (8 / 25 : ℝ)) →
                ∀ ε > 0, ∀ᶠ N in atTop, ∀ t ∈ Icc (0 : ℝ) T',
                  tvDist (firstMarginal (hk N) (ν N t)) (Measure.pi fun _ : Fin (k N) => hFam I fIn h t) ≤ ε

/-- **The forward equation in the range `k = o(N^{1/3})`** (`VPFP-occupation.tex`). -/
def ForwardRangeClaim : Prop :=
  ∀ (I : Interaction) (α Mα Λ : ℝ), 0 < α → ForwardRangeStatement I α Mα Λ

theorem remark3_claim : Remark3Claim := remark3

theorem remark3_forward_claim : Remark3ForwardClaim := remark3_forward

theorem forward_range_claim : ForwardRangeClaim := forward_range_part

/-- **All the claims of Part C** (the theorem of `Challenge.lean`). -/
theorem all_claims :
    (VPFPMainStatement ∧ RepulsionNoExplosionPart ∧ RepulsiveIIDBoundClaim ∧ OccupationClaim) ∧
      Remark3Claim ∧ Remark3ForwardClaim ∧ ForwardRangeClaim :=
  ⟨Endgame.all_frozen, remark3_claim, remark3_forward_claim, forward_range_claim⟩

end VPFPChaos.Remark3
