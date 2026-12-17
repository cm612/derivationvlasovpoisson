module

public import CoulombCutoff.Short.S4Average.AssemblyPoly
public import CoulombCutoff.Short.S4Average.AssemblyFlow
public import CoulombCutoff.Short.S4Average.AssemblyBad

/-!
# Assembly: proof of Proposition 3

Realises the last paragraph of §4 (rev4 L739-746; node A.S4.23; R4.4.18): "Combining `eq:pairs`,
`eq:translation` and `eq:weights` gives `eq:fixed`.  The derivatives are understood almost
everywhere.  The core is Lipschitz, and translation of the integrals along characteristics gives
local Lipschitz continuity also in time.  The same formulas give polynomial bounds on `𝔇_N P` for
velocities bounded by `N²`.  The flow preserves volume, so these identities hold along almost every
trajectory for almost every time."
Lean form: `averaging_core` is the three clauses of `FixedTimeEstimate` (S2Log/FixedTime.lean) for
the explicit `P = AvgCtx.Pfixed` of `eq:weights` and `Q = AvgCtx.Qfixed` (its derivative along the
flow, built from `AvgCtx.Dpair` and `DNop`; REVIEW_FINDINGS F31), for a context `c` fitting the data bounds
`(c', C)` of `eq:bounds`; the constant `C₂₃` (the `C` of `eq:fixed`) and the exponent `κ` depend on
`χ, ω, T, c', C, Ψ` only.  `fixed_time_of_averaging` is `FixedTimeEstimate` (Proposition 3): it
instantiates `averaging_core` with `vp_bounds_holds` (A.S2.1: `c', C` from `ω, T, c, M, B`),
`exists_vlasovCharacteristic` (A.I4.1) and `exists_cutoffProfile`.
The proof of `averaging_core` combines `pairs_bound`, `DN_primitive_eq`, `time_change_rows`,
`DN_weight_le` with `DN_weight_eq_zero` and `long_sum_le` (product `N^{0.474} N^{-0.485} → 0`, only
`O(p)` labels contribute: `goodSet_exists`), `restrict_good_cost`, `last_sum_le`, `force_sq_sum_le`
(`m (pM)² = o(1)`), the splitting `K_ε = K^τ + (K_ε - K^τ)` (`UQ_add`), and A.I2.4, A.I2.2
(volume preservation) for the a.e. identities.
Differs from the paper: (i) the clause "derivative of `P` exists and `|𝓡 - 𝔇_N P| ≤ C A p`" is
replaced by the explicit `Q` and the integral identity along a.e. trajectory (clause 2), the
bad set being `FixedTimeBad` with `Q`, covered by a measurable `G ⊆ ℝ × Config N` (clause 3);
(ii) NAME: the theorem is `fixed_time_of_averaging`; the placeholder `fixed_time_holds` of
`S2Log/FixedTime.lean` has been deleted (REVIEW_FINDINGS F17).

The definitions `AvgCtx.Dpair`, `DNop`, `AvgCtx.Qfixed` are in `AssemblyDefs.lean`; the three
clauses are `Qfixed_poly_bound` (`AssemblyPoly`), `Pfixed_flow_identity` (`AssemblyFlow`) and
`fixed_bad_set` (`AssemblyBad`).

Main declarations: `averaging_core`, `fixed_time_of_averaging`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory

/-- **The three clauses of Proposition 3 for `P = Pfixed`, `Q = Qfixed`** (A.S4.23; R4.4.18;
REVIEW_FINDINGS F22, F31): same clauses as `FixedTimeEstimate`, for a context fitting the data.
The `N₀` of the third clause is chosen before the context (DEVLOG 2026-12-17: the earlier form
chose it after, too weak for `fixed_time_of_averaging`). -/
theorem averaging_core :
    ∀ χ : ℝ → ℝ, IsCutoffProfile χ → ∀ ω ∈ ({1, -1} : Set ℝ), ∀ T > 0, ∀ c' > 0, ∀ C Ψ : ℝ,
    ∃ C₂₃ κ : ℝ, ∃ N₁ : ℕ,
      (∀ c : AvgCtx, c.Fits χ ω T c' C Ψ →
        (∀ N : ℕ, N₁ ≤ N → ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ Z : Config N,
          (∀ i, ‖(Z i).2‖ ≤ (N : ℝ) ^ 2) → |c.Qfixed N t Z| ≤ (N : ℝ) ^ κ) ∧
        (∀ N : ℕ, N₁ ≤ N → ∀ Φ : ℝ → Config N → Config N,
          IsParticleFlow (maxCutoffKernel ω (shortCutoff N)) Φ →
          ∀ᵐ Z₀ ∂(volume : Measure (Config N)),
            ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ t ∈ Set.Icc s T,
              IntervalIntegrable (fun r => c.Qfixed N r (Φ r Z₀)) volume s t ∧
              c.Pfixed N t (Φ t Z₀) - c.Pfixed N s (Φ s Z₀) =
                ∫ r in s..t, c.Qfixed N r (Φ r Z₀))) ∧
      ∀ A : ℝ, 1 ≤ A → ∀ δ : ℝ, 0 < δ → ∃ N₀ : ℕ, ∀ c : AvgCtx, c.Fits χ ω T c' C Ψ →
        ∀ N : ℕ, N₀ ≤ N →
        ∃ G : Set (ℝ × Config N), MeasurableSet G ∧ ∀ t ∈ Set.Icc (0 : ℝ) T,
          FixedTimeBad c.ψ ω c.f (c.Pfixed N) (c.Qfixed N) C₂₃ A δ t ⊆ Prod.mk t ⁻¹' G ∧
          Measure.pi (fun _ : Fin N => vlasovMeasure c.f t) (Prod.mk t ⁻¹' G) ≤
            ENNReal.ofReal (Real.exp (-(A * pScale N))) := by
  intro χ hχ ω hω T hT c' hc' C Ψ
  obtain ⟨κ, N₁, h1⟩ := Qfixed_poly_bound χ hχ ω hω T hT c' hc' C Ψ
  obtain ⟨N₂, h2⟩ := Pfixed_flow_identity χ hχ ω hω T hT c' hc' C Ψ
  obtain ⟨C₂₃, h3⟩ := fixed_bad_set χ hχ ω hω T hT c' hc' C Ψ
  refine ⟨C₂₃, κ, max N₁ N₂, fun c hc => ⟨fun N hN => h1 c hc N ((le_max_left _ _).trans hN),
    fun N hN => h2 c hc N ((le_max_right _ _).trans hN)⟩, h3⟩

/-- **Proposition 3 from the averaging** (`prop:fixed`, `eq:fixed`; A.S4.23; A.S2.8):
`FixedTimeEstimate`, assembled from `eq:pairs`, `eq:translation`, `eq:weights`, `eq:last`. -/
theorem fixed_time_of_averaging : FixedTimeEstimate := by
  intro ω hω T hT c hc M B Ψ
  obtain ⟨c', hc', C, hVP⟩ := vp_bounds_holds ω hω T hT c hc M B
  obtain ⟨χ, hχ⟩ := exists_cutoffProfile
  obtain ⟨C₂₃, κ, N₁, h12, h3⟩ := averaging_core χ hχ ω hω T hT c' hc' C Ψ
  refine ⟨C₂₃, κ, N₁, fun A hA δ hδ => ?_⟩
  obtain ⟨N₀, hN₀⟩ := h3 A hA δ hδ
  refine ⟨N₀, fun fin hfin f hf hf0 ψ hψ => ?_⟩
  have hω' : ω = 1 ∨ ω = -1 := by simpa using hω
  obtain ⟨φ, hφ⟩ := exists_vlasovCharacteristic hω' hf
  have hfits : AvgCtx.Fits ⟨ω, χ, ψ, f, φ⟩ χ ω T c' C Ψ :=
    ⟨rfl, rfl, ⟨hf, hφ, fun t ht => hVP fin hfin f hf hf0 t ht, hψ⟩⟩
  obtain ⟨hQ, hP⟩ := h12 _ hfits
  exact ⟨fun N => AvgCtx.Pfixed ⟨ω, χ, ψ, f, φ⟩ N, fun N => AvgCtx.Qfixed ⟨ω, χ, ψ, f, φ⟩ N,
    hQ, hP, fun N hN => hN₀ _ hfits N hN⟩

end CoulombCutoff
