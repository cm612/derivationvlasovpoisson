module

public import CoulombCutoff.Short.S2Log.Defs

/-!
# Velocity bounds (Theorem 1, step 4)

Realises step 4 of the proof of rev4 Theorem 1 (node A.S2.11): "with probability
`1 - O_D(N^{-D})` all initial velocities are bounded by `N`, hence all velocities by `N²` for
large `N` since the accelerations are `O(ε⁻²)`".

Lean form: three statements.  (i) `norm_particleForce_le`: `|F_i| ≤ ε⁻²` (since `|K_ε| ≤ ε⁻²`,
`(N-1)/N ≤ 1`).  (ii) `velocities_le_of_initial`: deterministic propagation `N → N²` on `[0,T]`
for `N ≥ N₀(T)`.  (iii) `initial_velocities_le`: Markov with the exponential moment of `f_in`,
`P(∃ i, |V_i(0)| > N) ≤ N M e^{-cN} ≤ C_D N^{-D}`.  The paper asserts all three without argument.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory

/-- rev4 §2.2 (A.S2.11): the particle force is at most `ε⁻² = N^{51/50}` for `K_ε`,
`ε = N^{-51/100}`. -/
theorem norm_particleForce_le {ω : ℝ} (hω : ω ∈ ({1, -1} : Set ℝ)) {N : ℕ} (hN : 1 ≤ N)
    (Z : Config N) (i : Fin N) :
    ‖particleForce (maxCutoffKernel ω (shortCutoff N)) Z i‖ ≤ (shortCutoff N ^ 2)⁻¹ := by
  sorry

/-- rev4 Theorem 1, step 4 (A.S2.11): if all initial velocities are `≤ N` then all velocities
on `[0, T]` are `≤ N²`, for `N` large depending only on `T`. -/
theorem velocities_le_of_initial :
    ∀ T : ℝ, 0 < T → ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ ω ∈ ({1, -1} : Set ℝ),
      ∀ Φ : ℝ → Config N → Config N, IsParticleFlow (maxCutoffKernel ω (shortCutoff N)) Φ →
      ∀ Z₀ : Config N, (∀ i, ‖(Z₀ i).2‖ ≤ (N : ℝ)) →
      ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ i, ‖(Φ t Z₀ i).2‖ ≤ (N : ℝ) ^ 2 := by
  sorry

/-- rev4 Theorem 1, step 4 (A.S2.11): with probability `1 - O_D(N^{-D})` all initial velocities
are `≤ N` (union bound and Markov with the exponential moment `∫ e^{c|v|} f_in ≤ M`). -/
theorem initial_velocities_le :
    ∀ c > 0, ∀ M : ℝ, ∀ D : ℝ, 0 < D → ∃ C_D : ℝ, ∀ B : ℝ, ∀ fin : Phase → ℝ,
      IsShortDatum c M B fin → ∀ N : ℕ, 2 ≤ N →
      initialLaw fin N {Z₀ | ∃ i, (N : ℝ) < ‖(Z₀ i).2‖} ≤
        ENNReal.ofReal (C_D * (N : ℝ) ^ (-D)) := by
  sorry

end CoulombCutoff
