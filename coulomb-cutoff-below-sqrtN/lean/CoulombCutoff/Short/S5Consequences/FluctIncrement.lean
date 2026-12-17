module

public import CoulombCutoff.Short.S5Consequences.FluctIdentity
public import CoulombCutoff.Short.S5Consequences.Transfer
public import CoulombCutoff.Short.S2Log.Bootstrap
public import CoulombCutoff.Short.S2Log.ExceptionalTimes
public import CoulombCutoff.Short.S2Log.Velocities
public import CoulombCutoff.Infra.Flow.Group
public import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Remark 7, step (4): `⟨𝒵_N(t), φ⟩ = ⟨𝒵_N(0), b_0⟩ + O_ℙ(p/√N)`

Realises the sentence "Proposition 3 and `eq:transfer` therefore give
`⟨𝒵_N(t), φ⟩ = ⟨𝒵_N(0), b_0⟩ + O_ℙ(p/√N)`" of rev4 Remark 7 (L823-826; part of node A.S5.11,
helper file of the DECOMPOSE step, harness/notes/A.S5.9-11.md).

Lean form (`fluct_increment_tendsto`): for an adjoint solution `b` (`C²_b`) and `t ∈ [0, T]`,
`N^{-1/2} |∑_i (b_t(z_i(t)) - ∫ b_t dμ_t) - ∑_i (b_0(z_i(0)) - ∫ b_0 dμ_0)| → 0` in probability
under `initialLaw`.
Route, as in the bootstrap step of Theorem 1 (`bootstrap_event_le`): `g(u) = -∑_i(...)(u)` has
derivative `𝓡 + O(1)` (A.S5.10, `hasDerivAt_fluctSum_flow`); Proposition 3
(`fixed_time_of_averaging`) for the family `ψ = ∇_v b`, clamped in time to
`[-1/2, T + 1/2]` so that it is jointly continuous on `[-1, T+1]` (`clampedVGrad`), gives `P, Q`;
`increment_bound_of_exceptional_times` integrates on a trajectory, and the bad events (large
initial velocity, bad endpoints, long exceptional times) are small by `initial_velocities_le`,
`transfer_fixed_time_estimates` (with `A = C + 2`) and `exceptional_times_small`.
Differs from the paper: the constant `A` is fixed (no doubling), since `eq:log` is already
available; the bound is in probability with a polynomial rate, not `1 - C_D N^{-D}`.

Main declarations: `adjointClamp`, `clampedVGrad`, `fluct_increment_measure_le`,
`fluct_increment_tendsto`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory Filter Topology

/-- The clamp `s ↦ max (-1/2) (min s (T + 1/2))` of times into `[-1/2, T + 1/2]` (A.S5.11
helper). -/
noncomputable def adjointClamp (T s : ℝ) : ℝ := max (-(1 / 2 : ℝ)) (min s (T + 1 / 2))

/-- The clamp is the identity on `[0, T]`. -/
lemma adjointClamp_of_mem {T s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T) : adjointClamp T s = s := by
  unfold adjointClamp
  rw [min_eq_left (by linarith [hs.2]), max_eq_right (by linarith [hs.1])]

/-- The family `ψ_s = ∇_v b_{clamp s}` used in Proposition 3 for Remark 7 (A.S5.11 helper). -/
noncomputable def clampedVGrad (T : ℝ) (b : ℝ → Phase → ℝ) (s : ℝ) : Phase → Pos :=
  vGrad b (adjointClamp T s)

/-- A.S5.11 piece: `clampedVGrad T b` is an admissible family for Proposition 3, with bound `Λ`.
Joint continuity: `∇_v b` is jointly continuous on the open window (`b` jointly `C¹` there,
partial derivative via `gradient_slice_eq`/`velGrad`), composed with the continuous clamp into
`[-1/2, T+1/2]`; `C¹` and bounds from `AdjointC2b` (`norm_velGrad_le`,
`norm_iteratedFDeriv_one`, `norm_iteratedFDeriv_fderiv`), as in `score_boundedC1_family`. -/
theorem isBoundedC1Family_clampedVGrad {ω T Λ : ℝ} {f b : ℝ → Phase → ℝ} (hT : 0 < T)
    (hbe : IsAdjointEquation ω f T b) (hbC : AdjointC2b T Λ b) :
    IsBoundedC1Family T Λ (clampedVGrad T b) := by
  sorry

/-- On `[0, T]` the clamped family gives the same `𝓡`. -/
lemma Rcal_clampedVGrad {T : ℝ} {b : ℝ → Phase → ℝ} {ω : ℝ} {f : ℝ → Phase → ℝ} {N : ℕ} {s : ℝ}
    (hs : s ∈ Set.Icc (0 : ℝ) T) (Z : Config N) :
    Rcal (clampedVGrad T b) ω f N s Z = Rcal (vGrad b) ω f N s Z := by
  simp only [Rcal, clampedVGrad, adjointClamp_of_mem hs]

/-- A.S5.11 piece (deterministic size of `𝓡`): for `‖ψ_s‖ ≤ Ψ` and `μ_s` a probability measure,
`|𝓡(s, Z)| ≤ 8 Ψ N³` (`|K_ε| ≤ ε^{-2} = N^{51/50}`, `|U| ≤ 4 sup |h|`, `≤ N²` pairs). -/
theorem abs_Rcal_le_of_norm_le {ω : ℝ} (hω : ω ∈ ({1, -1} : Set ℝ)) {f : ℝ → Phase → ℝ}
    {s Ψ : ℝ} {ψ : ℝ → Phase → Pos} (hμ : IsProbabilityMeasure (vlasovMeasure f s))
    (hψ : ∀ z, ‖ψ s z‖ ≤ Ψ) {N : ℕ} (hN : 1 ≤ N) (Z : Config N) :
    |Rcal ψ ω f N s Z| ≤ 8 * Ψ * (N : ℝ) ^ 3 := by
  sorry

/-- A.S5.11 piece (A.S5.10 along a trajectory): `u ↦ ∑_i(b_u(z_i(u)) - ∫ b_u dμ_u)` is
differentiable on `[0, T]` and its derivative is `-𝓡 + O(1 + N ε²)`. From
`fluct_derivative_identity` at `(u, Φ_u Z₀)` and the group property
`Φ_r ∘ Φ_u = Φ_{r+u}` (`flow_add`, the cutoff field being Lipschitz). -/
theorem hasDerivAt_fluctSum_flow :
    ∀ ω ∈ ({1, -1} : Set ℝ), ∀ T > 0, ∀ c > 0, ∀ M B Λ : ℝ, ∃ C : ℝ,
      ∀ fin : Phase → ℝ, IsShortDatum c M B fin → ∀ f : ℝ → Phase → ℝ,
        IsClassicalVPSolution ω f → f 0 = fin →
        ∀ b : ℝ → Phase → ℝ, IsAdjointEquation ω f T b → AdjointC2b T Λ b →
        ∀ N : ℕ, 2 ≤ N → ∀ Φ : ℝ → Config N → Config N,
          IsParticleFlow (maxCutoffKernel ω (shortCutoff N)) Φ →
          ∀ Z₀ : Config N, ∀ u ∈ Set.Icc (0 : ℝ) T,
            HasDerivAt (fun u' => fluctSum f b u' (Φ u' Z₀))
              (deriv (fun u' => fluctSum f b u' (Φ u' Z₀)) u) u ∧
            |deriv (fun u' => fluctSum f b u' (Φ u' Z₀)) u +
                Rcal (vGrad b) ω f N u (Φ u Z₀)| ≤ C * (1 + (N : ℝ) * shortCutoff N ^ 2) := by
  sorry

/-- A.S5.11 piece (Proposition 3 + transfer, integrated on `[0, t]`): there are `C₂, C₃, N₀`
with `ℙ(|∑_i(...)(t) - ∑_i(...)(0)| > C₂ p) ≤ C₃ N^{-1/2}` for `N ≥ N₀`. Proof: Proposition 3
(`fixed_time_of_averaging`, family `clampedVGrad`, `A = C + 2` with `C` of
`transfer_fixed_time_estimates`, `δ = 1`); off (i) `∃ i, |v_i(0)| > N` (`initial_velocities_le`,
then `velocities_le_of_initial`), (ii) `Z₀ ∈ G_0` or `Φ_t Z₀ ∈ G_t` (transfer), (iii) the
exceptional times having length `> q_N` (`exceptional_times_small`, slices bounded by transfer),
(iv) the null set of clause 2 (`initialLaw_absolutelyContinuous`),
`increment_bound_of_exceptional_times` with `g = -fluctSum`, `q = P`,
`a = C₁ + C A p`, `L = 8ΛN³ + C₁` (`abs_Rcal_le_of_norm_le`), `Lq = N^κ` gives
`|Δ| ≤ (C₁ + CAp) T + (L + N^κ) q_N + 2p ≤ C₂ p`; choose `D` in transfer with
`(L + N^κ) q_N → 0`. -/
theorem fluct_increment_measure_le :
    ∀ ω ∈ ({1, -1} : Set ℝ), ∀ T > 0, ∀ c > 0, ∀ M B Λ : ℝ,
      ∀ fin : Phase → ℝ, IsShortDatum c M B fin → ∀ f : ℝ → Phase → ℝ,
        IsClassicalVPSolution ω f → f 0 = fin →
        ∀ b : ℝ → Phase → ℝ, IsAdjointEquation ω f T b → AdjointC2b T Λ b →
        ∀ t ∈ Set.Icc (0 : ℝ) T, ∃ C₂ C₃ : ℝ, ∃ N₀ : ℕ, ∀ N ≥ N₀,
          ∀ Φ : ℝ → Config N → Config N, IsParticleFlow (maxCutoffKernel ω (shortCutoff N)) Φ →
            initialLaw fin N
                {Z₀ | C₂ * pScale N < |fluctSum f b t (Φ t Z₀) - fluctSum f b 0 Z₀|} ≤
              ENNReal.ofReal (C₃ * (N : ℝ) ^ (-(1 / 2 : ℝ))) := by
  sorry

/-- A.S5.11 piece (arithmetic): a bound `C₃ N^{-1/2}` on `{|Δ_N| > C₂ p}` gives
`N^{-1/2} |Δ_N| → 0` in probability, since `δ N^{1/2} > C₂ N^{7/50}` eventually
(`p/√N = N^{-9/25} → 0`). -/
theorem tendsto_measure_of_increment_le {m : (N : ℕ) → Measure (Config N)}
    {Δ : (N : ℕ) → Config N → ℝ} {C₂ C₃ δ : ℝ} {N₀ : ℕ} (hδ : 0 < δ)
    (h : ∀ N ≥ N₀, m N {Z | C₂ * pScale N < |Δ N Z|} ≤
      ENNReal.ofReal (C₃ * (N : ℝ) ^ (-(1 / 2 : ℝ)))) :
    Tendsto (fun N : ℕ => m N {Z | δ < (N : ℝ) ^ (-(1 / 2 : ℝ)) * |Δ N Z|}) atTop (𝓝 0) := by
  sorry

/-- **Remark 7, step (4)** (rev4 L823-826; A.S5.11): for an adjoint solution `b` in `C²_b` and
`t ∈ [0, T]`, `⟨𝒵_N(t), b_t⟩ - ⟨𝒵_N(0), b_0⟩ → 0` in probability. -/
theorem fluct_increment_tendsto :
    ∀ ω ∈ ({1, -1} : Set ℝ), ∀ T > 0, ∀ c > 0, ∀ M B Λ : ℝ,
      ∀ fin : Phase → ℝ, IsShortDatum c M B fin → ∀ f : ℝ → Phase → ℝ,
        IsClassicalVPSolution ω f → f 0 = fin →
        ∀ b : ℝ → Phase → ℝ, IsAdjointEquation ω f T b → AdjointC2b T Λ b →
        ∀ Φ : (N : ℕ) → ℝ → Config N → Config N,
          (∀ N : ℕ, 2 ≤ N → IsParticleFlow (maxCutoffKernel ω (shortCutoff N)) (Φ N)) →
          ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ δ : ℝ, 0 < δ →
            Tendsto (fun N : ℕ => initialLaw fin N {Z₀ | δ < (N : ℝ) ^ (-(1 / 2 : ℝ)) *
              |fluctSum f b t (Φ N t Z₀) - fluctSum f b 0 Z₀|}) atTop (𝓝 0) := by
  intro ω hω T hT c hc M B Λ fin hfin f hf h0 b hbe hbC Φ hΦ t ht δ hδ
  obtain ⟨C₂, C₃, N₀, h⟩ :=
    fluct_increment_measure_le ω hω T hT c hc M B Λ fin hfin f hf h0 b hbe hbC t ht
  exact tendsto_measure_of_increment_le (m := fun N => initialLaw fin N)
    (Δ := fun N Z₀ => fluctSum f b t (Φ N t Z₀) - fluctSum f b 0 Z₀) (N₀ := max N₀ 2) hδ
    (fun N hN => h N (le_of_max_le_left hN) (Φ N) (hΦ N (le_of_max_le_right hN)))

end CoulombCutoff
