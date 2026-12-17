module

public import CoulombCutoff.Long.S4Pair.ShortAverage

/-!
# rev3 §4.7: almost-everywhere differentiability, `P` locally Lipschitz (node B.4.15)

Realises L1509-1517: "All derivatives above can be taken almost everywhere.  The core is Lipschitz
and the reference flows preserve volume, so Fubini gives the kernel derivatives.  The implicit
change is locally Lipschitz by contraction and has a Lipschitz inverse on the good image.  Along
paths, translation of the time integrals, the variation equation and the uniform contraction give
polynomial bounds even outside the good sets.  In particular no bound on the individual
velocities is needed."  Together with Proposition 5's requirement "`P` locally Lipschitz,
`|𝔇_N P| + R` bounded by a power of `N`".

Lean form: after the datum and the constant `Cb > 0` of `B`, the cutoff constants of `eq:inverse`
range over `c₁ ∈ (0, c₁⁰]`, `cc ∈ (0, θ c₁]` (the regime of `velocityChange_exists`, B.3.7; the
thresholds are chosen first, so the same constants serve B.4.14); then `k` and `N₀`, chosen before
`f, φ, N, K_ε`.  For the change of variables `tl` (`IsShiftMap`: the §3 map `Z ↦ Z̃`, cutoff at the
original variables, unique by B.3.7), on `[0, T] × Config N` (relative neighbourhoods):
(0) `tl` is locally Lipschitz in `(t, Z)` ("the implicit change is locally Lipschitz by
contraction"); (1) `P = Pfull` is locally Lipschitz in `(t, Z)`; (2) `P` is differentiable almost
everywhere (Rademacher; Q18); (3) along the actual path `Z̃(t) = tl(t, Φ_t Z₀)` of every particle
trajectory, at every `t ∈ (0, T)` where `s ↦ P(s, Φ_s Z₀)` has a derivative `q` and `Z̃` is
differentiable, `|q| + R(t, Z̃(t)) ≤ N^k`, `R = Rlong` with `e_i = \dot ṽ_i - E_t(x_i)` along that
path (`eVelPath`) and any set `𝒢` (G20: not for arbitrary solutions of the implicit system
`eq:res`, which may be singular off the good set).
Differs from the paper: the constant `k` is chosen before `f, N, K_ε` (uniformity needed by
Proposition 5), and `N ≥ N₀`; (3) is stated at the differentiability points in `(0, T)` (the
paper: almost everywhere).

Main declarations: `ADiffStatement`, `P_locally_lipschitz`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory

/-- **Regularity of `P` and polynomial bounds** (rev3 L1509-1517; B.4.15). -/
def ADiffStatement : Prop :=
  ∀ ω T β c C₀ κ : ℝ, ∀ χ : ℝ → ℝ, ∀ W : Phase → ℝ, ∀ n : ℝ, ∀ fin : Phase → ℝ,
  ∀ ϕ : Phase → ℝ, ∀ Cg : ℝ, PairDatum ω T β c C₀ κ χ W n fin ϕ Cg →
  ∀ Cb : ℝ, 0 < Cb → ∃ c₁₀ θ : ℝ, 0 < c₁₀ ∧ 0 < θ ∧
  ∀ c₁ : ℝ, 0 < c₁ → c₁ ≤ c₁₀ → ∀ cc : ℝ, 0 < cc → cc ≤ θ * c₁ →
  ∃ k : ℝ, ∃ N₀ : ℕ, ∀ f : ℝ → Phase → ℝ, ∀ φ : ℝ → ℝ → Phase → Phase, ∀ N : ℕ,
    ∀ Kε : Pos → Pos, PairSol ω T β c C₀ fin f φ N Kε → N₀ ≤ N →
    ∀ tl : ℝ → Config N → Config N,
      (⟨ω, β, κ, χ, f, referenceDensity ϕ Cg W fin φ N, φ, Kε⟩ : PairEnv).IsShiftMap Cb cc c₁ T N
        tl →
      LocallyLipschitzOn (Set.Icc (0 : ℝ) T ×ˢ (Set.univ : Set (Config N)))
          (fun q : ℝ × Config N => tl q.1 q.2) ∧
      LocallyLipschitzOn (Set.Icc (0 : ℝ) T ×ˢ (Set.univ : Set (Config N)))
          (fun q : ℝ × Config N =>
            (⟨ω, β, κ, χ, f, referenceDensity ϕ Cg W fin φ N, φ, Kε⟩ : PairEnv).Pfull N tl q.1 q.2) ∧
      (∀ᵐ p ∂(volume.restrict (Set.Icc (0 : ℝ) T ×ˢ (Set.univ : Set (Config N)))),
        DifferentiableAt ℝ (fun q : ℝ × Config N =>
          (⟨ω, β, κ, χ, f, referenceDensity ϕ Cg W fin φ N, φ, Kε⟩ : PairEnv).Pfull N tl q.1 q.2) p) ∧
      (∀ Φ : ℝ → Config N → Config N, IsParticleFlow Kε Φ → ∀ Z₀ : Config N,
        ∀ 𝒢 : Finset (Fin N), ∀ t ∈ Set.Ioo (0 : ℝ) T, ∀ q : ℝ,
          HasDerivAt (fun s =>
            (⟨ω, β, κ, χ, f, referenceDensity ϕ Cg W fin φ N, φ, Kε⟩ : PairEnv).Pfull N tl s
              (Φ s Z₀)) q t →
          DifferentiableAt ℝ (fun s => tl s (Φ s Z₀)) t →
            |q| + (⟨ω, β, κ, χ, f, referenceDensity ϕ Cg W fin φ N, φ, Kε⟩ : PairEnv).Rlong Cb N t
                (tl t (Φ t Z₀))
                (fun i => (⟨ω, β, κ, χ, f, referenceDensity ϕ Cg W fin φ N, φ, Kε⟩ :
                  PairEnv).eVelPath (fun s => tl s (Φ s Z₀)) t i) 𝒢 ≤ (N : ℝ) ^ k)

/-- rev3 L1509-1517 (B.4.15, Q18). Route: contraction with Lipschitz inverse (B.3.7), Fubini,
translation of the time integrals, the variation equation. -/
theorem P_locally_lipschitz : ADiffStatement := by
  sorry

end CoulombCutoff
