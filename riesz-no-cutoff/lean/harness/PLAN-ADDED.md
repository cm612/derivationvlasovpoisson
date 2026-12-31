# Part B: statements added after the audit of 31 December (00:58 UTC)

An audit of all frozen statements for clauses without content, junk values and omissions found the following. The first three concern the text of theorems and remarks, the others are consequences stated after the theorems. The drafts below compile; they go into the library together with their proofs.

| Item | TeX | State |
|---|---|---|
| `eq:maxwell` and convergence for γ > ω/3 (`Variants/MaxwellLayer.lean`) | 2154–2233 | planned in PLAN.md §4, never stated; Team E |
| concentration criterion and weak chaos (`Variants/Concentration.lean`) | 2234–2272 | planned in PLAN.md §4, never stated; chief's writer |
| `lemma_micro_symbol`: locality without content; `BaseProfile` too strong (polynomial growth of ∇ log f must be allowed, also for the first derivative) | 408–417 | Team C, after the present targets |
| random perturbation in `cor:dense`: a Dirac mass at a point of the dense set satisfies the frozen clause; new form: law independent of u | 2804–2807 | chief's writer |
| existence of the family of data X in `cor:dense` (smooth short-time solutions on O_(A+1)) | 2793–2807 | free |
| path maximum and TV: necessary condition t_N log N → 0 | 2316–2319 | chief's writer |
| TV → 1 in `eq:fixed` | 2511 | chief's writer |
| full law close to the product iff tℓ → 0; transition at N/√(log N) | 3043–3046 | chief's writer |

## Draft for `eq:maxwell`
```lean
/-- The assumptions of Section `sec:maxwell` (TeX 2157-2161), with the convention that
`f_0` is a probability density. -/
structure MaxwellProfile (β : ℝ) (ρ₀ : Pos → ℝ) (T : ℝ) (f : ℝ → Phase → ℝ) : Prop where
  hT : 0 < T
  hβ : 0 < β
  density_pos : ∀ x, 0 < ρ₀ x
  /-- The positive order derivatives of `log ρ₀` have polynomial growth. -/
  log_density : ∀ n : ℕ, 0 < n → ∃ (k : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ x : Pos,
    ‖iteratedFDeriv ℝ n (fun y => Real.log (ρ₀ y)) x‖ ≤ C * (1 + ‖x‖) ^ k
  initial : ∀ x v : Pos, f 0 (x, v) =
    ρ₀ x * (β / (2 * Real.pi)) ^ (3 / 2 : ℝ) * Real.exp (-β * ‖v‖ ^ 2 / 2)
  classical : IsClassicalVlasovOnInterval 2 T f
  schwartz : UniformSchwartz T f
  initial_mass_one : (∫ z : Phase, f 0 z) = 1

/-- `eq:maxwell`, TeX 2162-2166. -/
theorem maxwell_layer {β T : ℝ} {ρ₀ : Pos → ℝ} {f : ℝ → Phase → ℝ}
    (hf : MaxwellProfile β ρ₀ T f) :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧
      ∀ (N : ℕ) (S : ℝ → Config N → Config N), IsRieszParticleFlow 2 S →
        ∀ t ∈ Icc (0 : ℝ) T,
          tvDistPaper (particleLaw S (f 0) t) (productLaw f t N) ≤
            C * (N : ℝ) ^ ε * ((N : ℝ) ^ (-coulombOmega) + Real.sqrt t +
              t ^ 3 * (N : ℝ) ^ coulombOmega) := by
  sorry

/-- Convergence up to time `N^{-γ}` for any `γ > ω/3`, TeX 2167-2168. -/
theorem maxwell_layer_convergence {β T : ℝ} {ρ₀ : Pos → ℝ} {f : ℝ → Phase → ℝ}
    (hf : MaxwellProfile β ρ₀ T f) (S : (N : ℕ) → ℝ → Config N → Config N)
    (hS : ∀ N, IsRieszParticleFlow 2 (S N)) {γ : ℝ} (hγ : coulombOmega / 3 < γ) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, ∀ t ∈ Icc (0 : ℝ) (min T ((N : ℝ) ^ (-γ))),
      tvDistPaper (particleLaw (S N) (f 0) t) (productLaw f t N) ≤ ε := by
  sorry

end RieszChaos
```
