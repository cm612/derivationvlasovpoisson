module

public import CoulombCutoff.Long.S4Pair.ShortAverage
public import CoulombCutoff.Long.S4Pair.ADiffAux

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
    ∀ Kε : Pos → Pos, ∀ ob : PairObs, PairSolObs ω T β c C₀ fin f φ N Kε ob → N₀ ≤ N →
    ∀ tl : ℝ → Config N → Config N,
      (⟨ω, β, κ, χ, f, referenceDensity ϕ Cg W fin φ N, φ, Kε, ob⟩ : PairEnv).IsShiftMap Cb cc c₁ T N
        tl →
      LocallyLipschitzOn (Set.Icc (0 : ℝ) T ×ˢ (Set.univ : Set (Config N)))
          (fun q : ℝ × Config N => tl q.1 q.2) ∧
      LocallyLipschitzOn (Set.Icc (0 : ℝ) T ×ˢ (Set.univ : Set (Config N)))
          (fun q : ℝ × Config N =>
            (⟨ω, β, κ, χ, f, referenceDensity ϕ Cg W fin φ N, φ, Kε, ob⟩ : PairEnv).Pfull N tl q.1 q.2) ∧
      (∀ᵐ p ∂(volume.restrict (Set.Icc (0 : ℝ) T ×ˢ (Set.univ : Set (Config N)))),
        DifferentiableAt ℝ (fun q : ℝ × Config N =>
          (⟨ω, β, κ, χ, f, referenceDensity ϕ Cg W fin φ N, φ, Kε, ob⟩ : PairEnv).Pfull N tl q.1 q.2) p) ∧
      (∀ Φ : ℝ → Config N → Config N, IsParticleFlow Kε Φ → ∀ Z₀ : Config N,
        ∀ 𝒢 : Finset (Fin N), ∀ t ∈ Set.Ioo (0 : ℝ) T, ∀ q : ℝ,
          HasDerivAt (fun s =>
            (⟨ω, β, κ, χ, f, referenceDensity ϕ Cg W fin φ N, φ, Kε, ob⟩ : PairEnv).Pfull N tl s
              (Φ s Z₀)) q t →
          DifferentiableAt ℝ (fun s => tl s (Φ s Z₀)) t →
            |q| + (⟨ω, β, κ, χ, f, referenceDensity ϕ Cg W fin φ N, φ, Kε, ob⟩ : PairEnv).Rlong Cb N t
                (tl t (Φ t Z₀))
                (fun i => (⟨ω, β, κ, χ, f, referenceDensity ϕ Cg W fin φ N, φ, Kε, ob⟩ :
                  PairEnv).eVelPath (fun s => tl s (Φ s Z₀)) t i) 𝒢 ≤ (N : ℝ) ^ k)

/-- rev3 L1509-1517 (B.4.15, Q18). Route: contraction with Lipschitz inverse (B.3.7), Fubini,
translation of the time integrals, the variation equation. -/
theorem P_locally_lipschitz : ADiffStatement := by
  have hTl := adiff_tl_lipschitz
  have hP := adiff_P_lipschitz
  have hB := adiff_path_bound
  intro ω T β c C₀ κ χ W n fin ϕ Cg hD Cb hCb
  obtain ⟨c₁A, θA, hc₁A, hθA, HA⟩ := hTl ω T β c C₀ κ χ W n fin ϕ Cg hD Cb hCb
  obtain ⟨c₁B, θB, hc₁B, hθB, HB⟩ := hP ω T β c C₀ κ χ W n fin ϕ Cg hD Cb hCb
  obtain ⟨c₁C, θC, hc₁C, hθC, HC⟩ := hB ω T β c C₀ κ χ W n fin ϕ Cg hD Cb hCb
  refine ⟨min c₁A (min c₁B c₁C), min θA (min θB θC), lt_min hc₁A (lt_min hc₁B hc₁C),
    lt_min hθA (lt_min hθB hθC), fun c₁ hc₁ hc₁le cc hcc hccle => ?_⟩
  have h1 : c₁ ≤ c₁A := hc₁le.trans (min_le_left _ _)
  have h2 : c₁ ≤ c₁B := hc₁le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have h3 : c₁ ≤ c₁C := hc₁le.trans ((min_le_right _ _).trans (min_le_right _ _))
  have g1 : cc ≤ θA * c₁ := hccle.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hc₁.le)
  have g2 : cc ≤ θB * c₁ := hccle.trans (mul_le_mul_of_nonneg_right
    ((min_le_right _ _).trans (min_le_left _ _)) hc₁.le)
  have g3 : cc ≤ θC * c₁ := hccle.trans (mul_le_mul_of_nonneg_right
    ((min_le_right _ _).trans (min_le_right _ _)) hc₁.le)
  obtain ⟨N₁, HA'⟩ := HA c₁ hc₁ h1 cc hcc g1
  obtain ⟨N₂, HB'⟩ := HB c₁ hc₁ h2 cc hcc g2
  obtain ⟨k, N₃, HC'⟩ := HC c₁ hc₁ h3 cc hcc g3
  refine ⟨k, max N₁ (max N₂ N₃), fun f φ N Kε ob hS hN tl htl => ?_⟩
  have hN1 : N₁ ≤ N := (le_max_left _ _).trans hN
  have hN2 : N₂ ≤ N := ((le_max_left _ _).trans (le_max_right _ _)).trans hN
  have hN3 : N₃ ≤ N := ((le_max_right _ _).trans (le_max_right _ _)).trans hN
  have hLP := HB' f φ N Kε ob hS hN2 tl htl
  refine ⟨HA' f φ N Kε ob hS hN1 tl htl, hLP, ?_, ?_⟩
  · exact adiff_ae_differentiable hLP
  · intro Φ hΦ Z₀ 𝒢 t ht q hq hdiff
    exact HC' f φ N Kε ob hS hN3 tl htl Φ hΦ Z₀ 𝒢 t ht q hq hdiff

end CoulombCutoff
