module

public import RieszChaos.ProofsB.SoftReverse.Sdme8Fwd

/-! # Statements of the three analytic inputs of the forward clause (prefix `sdwr_`, writer R)

Family form: the data are `fd N`, `Φ N`, operators `O N` with the constant `C₁`, and the flow `S N`,
exactly as in `sdme_nostop`. The constants `C`, `C₁` are universally quantified; the horizon is
`T ≤ T₁` with `T₁` depending only on `σ, χ, C, C₁`.

* `SdwrRemStmt` (R1): the remainder `Λ_t - B_t(-O.P 0 t) - m(A_t)` tends to `0` in probability on `[0,T]`.
* `SdwrFourthStmt` (R2): the fourth-moment modulus of the pair statistics `(-O.P 0 t)` in `t`.
* `SdwrMeanStmt` (R3): `t ↦ m(A_t)` is continuous on `[0,T]` and vanishes at `t = 0`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace RieszChaos.ProofsB

open RieszChaos

/-- R1 `sdwr_remainder` (family form): remainder of the likelihood, in probability, on `[0,T]`. -/
def SdwrRemStmt : Prop :=
  ∀ (σ : ℝ), 0 < σ → σ < 1 / 3 → ∀ (χ : ℝ → ℝ) (C C₁ : ℝ), 0 ≤ C₁ →
    ∃ T₁ : ℝ, 0 < T₁ ∧ ∀ T : ℝ, 0 < T → T ≤ T₁ →
      ∀ (fd : ℕ → ℝ → Phase → ℝ) (Φ : ℕ → ℝ → ℝ → Phase → Phase)
        (S : (N : ℕ) → ℝ → Config N → Config N)
        (O : ∀ N : ℕ, SdyOps C₁ (softCutoffScale σ N) T (vlasovMeasure (fd N) 0)
          (sdyW χ (softCutoffScale σ N) (fd N) (Φ N))),
        (∀ N, 2 ≤ N → SdyData C (softCutoffScale σ N) T χ (fd N) (Φ N)) →
        (∀ N, IsRegularisedParticleFlow χ (softCutoffScale σ N) (S N)) →
        (∀ N, ∀ Z : Config N, ContinuousOn (fun t => pathLogRatio (S N) (fd N) (fd N 0) t Z)
          (softTimeInterval T)) →
        ∀ ε : ℝ, 0 < ε →
        Tendsto (fun N : ℕ => initialProductLaw (fd N 0) N
          {Z : Config N | ∃ t ∈ softTimeInterval T,
            ε < |pathLogRatio (S N) (fd N) (fd N 0) t Z
              - pairKernelAverage (fun z w => -(O N).P 0 t z w) Z
              - RieszChaos.m (A_t_R (O N).U t)|})
          atTop (𝓝 0)

/-- R2 `sdwr_fourth` (family form): fourth-moment modulus of `t ↦ B_t(-O.P 0 t)`, `N ≥ N₀`. -/
def SdwrFourthStmt : Prop :=
  ∀ (σ : ℝ), 0 < σ → σ < 1 / 3 → ∀ (χ : ℝ → ℝ) (C C₁ : ℝ), 0 ≤ C₁ →
    ∃ C' : ℝ, 0 ≤ C' ∧ ∃ N₀ : ℕ, ∀ (T : ℝ) (fd : ℕ → ℝ → Phase → ℝ) (Φ : ℕ → ℝ → ℝ → Phase → Phase)
      (O : ∀ N : ℕ, SdyOps C₁ (softCutoffScale σ N) T (vlasovMeasure (fd N) 0)
          (sdyW χ (softCutoffScale σ N) (fd N) (Φ N))),
      (∀ N, 2 ≤ N → SdyData C (softCutoffScale σ N) T χ (fd N) (Φ N)) →
      ∀ N : ℕ, N₀ ≤ N → ∀ s ∈ softTimeInterval T, ∀ t ∈ softTimeInterval T,
        ∫ Z : Config N,
            (pairKernelAverage (fun z w => -(O N).P 0 t z w) Z
              - pairKernelAverage (fun z w => -(O N).P 0 s z w) Z) ^ 4
              ∂(initialProductLaw (fd N 0) N)
          ≤ C' * (softLogScale σ N * |t - s|) ^ 2

/-- R3 `sdwr_mean_cont` (family form): `t ↦ m(A_t)` is continuous on `[0,T]` and `m(A_0) = 0`. -/
def SdwrMeanStmt : Prop :=
  ∀ (σ : ℝ), 0 < σ → σ < 1 / 3 → ∀ (χ : ℝ → ℝ) (C C₁ : ℝ), 0 ≤ C₁ →
    ∀ (T : ℝ) (fd : ℕ → ℝ → Phase → ℝ) (Φ : ℕ → ℝ → ℝ → Phase → Phase)
      (O : ∀ N : ℕ, SdyOps C₁ (softCutoffScale σ N) T (vlasovMeasure (fd N) 0)
          (sdyW χ (softCutoffScale σ N) (fd N) (Φ N))),
      (∀ N, 2 ≤ N → SdyData C (softCutoffScale σ N) T χ (fd N) (Φ N)) →
      ∀ N : ℕ, 2 ≤ N →
        ContinuousOn (fun t => RieszChaos.m (A_t_R (O N).U t)) (softTimeInterval T) ∧
        RieszChaos.m (A_t_R (O N).U 0) = 0

end RieszChaos.ProofsB
