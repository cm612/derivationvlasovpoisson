# prop:fixed — statement adopted after the lean-expert REVIEW (Phase 2)

Replaces the 𝔇_N P formulation (findings F22, F28). Needs `Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic`. Typechecked by the expert in scratch.

```lean
def FixedTimeBad (ψ : ℝ → Phase → Pos) (ω : ℝ) (f : ℝ → Phase → ℝ) {N : ℕ} (P Q : ℝ → Config N → ℝ)
    (C A δ t : ℝ) : Set (Config N) :=
  {Z | δ * pScale N < |P t Z| ∨ C * A * pScale N < |Rcal ψ ω f N t Z - Q t Z|}

def FixedTimeEstimate : Prop :=
  ∀ ω ∈ ({1, -1} : Set ℝ), ∀ T > 0, ∀ c > 0, ∀ M B Ψ : ℝ, ∃ C κ : ℝ, ∃ N₁ : ℕ, ∀ A : ℝ, 1 ≤ A → ∀ δ : ℝ, 0 < δ →
  ∃ N₀ : ℕ, ∀ fin : Phase → ℝ, IsShortDatum c M B fin → ∀ f : ℝ → Phase → ℝ, IsClassicalVPSolution ω f → f 0 = fin →
  ∀ ψ : ℝ → Phase → Pos, IsBoundedC1Family T Ψ ψ → ∃ P Q : (N : ℕ) → ℝ → Config N → ℝ,
   (∀ N ≥ N₁, ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ Z : Config N, (∀ i, ‖(Z i).2‖ ≤ (N : ℝ) ^ 2) → |Q N t Z| ≤ (N : ℝ) ^ κ) ∧
   (∀ N ≥ N₁, ∀ Φ : ℝ → Config N → Config N, IsParticleFlow (maxCutoffKernel ω (shortCutoff N)) Φ →
     ∀ᵐ Z₀ ∂(volume : Measure (Config N)), ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ t ∈ Set.Icc s T,
       IntervalIntegrable (fun r => Q N r (Φ r Z₀)) volume s t ∧ P N t (Φ t Z₀) - P N s (Φ s Z₀) = ∫ r in s..t, Q N r (Φ r Z₀)) ∧
   ∀ N ≥ N₀, ∃ G : Set (ℝ × Config N), MeasurableSet G ∧ ∀ t ∈ Set.Icc (0 : ℝ) T,
     FixedTimeBad ψ ω f (P N) (Q N) C A δ t ⊆ Prod.mk t ⁻¹' G ∧
     Measure.pi (fun _ : Fin N => vlasovMeasure f t) (Prod.mk t ⁻¹' G) ≤ ENNReal.ofReal (Real.exp (-(A * pScale N)))
```

§4 instantiates Q = Σ_{i<j} [w_i w_j D^τ_ij + (1 − w_i w_j) D^m_ij + 𝔇_N(w_i w_j)(P^τ_ij − P^m_ij)], D^l_ij = −U_ij/N + B^l_ij + g^l_ij·ΔF_i + g^l_ji·ΔF_j; G = ([0,T] × univ) ∩ bad set (P continuous, Q measurable, 𝓡 continuous). Inside §4 use N ≥ N₁ with τ ≤ 1/2 and τ log² N ≤ 1/2, t ∈ (−1/2, T + 1/2). The identity along a.e. Z₀: DN_primitive_eq (true at fixed t for a.e. Z), Liouville and Fubini, then `LipschitzOnWith.absolutelyContinuousOnInterval` and `AbsolutelyContinuousOnInterval.integral_deriv_eq_sub`.
§2 uses: off G, |λ̇ − Q| ≤ C₁ + CAp; on G, |λ̇| + |Q| ≤ N^κ; slices {r | (r, Φ_r Z₀) ∈ G} measurable; λ(t) − λ(s) − (P(t) − P(s)) = ∫_s^t (λ̇ − Q).
P may depend on A and δ (∃ P after ∀ A δ): weaker than the paper, enough for the deduction (one A per bootstrap step).
