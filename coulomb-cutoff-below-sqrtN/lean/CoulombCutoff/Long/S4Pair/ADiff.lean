module

public import CoulombCutoff.Long.S4Pair.ShortAverage

/-!
# rev3 §4.7: almost-everywhere differentiability, `P` locally Lipschitz (node B.4.15)

Realises L1509-1517: "All derivatives above can be taken almost everywhere.  The core is Lipschitz
and the reference flows preserve volume, so Fubini gives the kernel derivatives.  The implicit
change is locally Lipschitz by contraction and has a Lipschitz inverse on the good image.  Along
paths ... the variation equation and the uniform contraction give polynomial bounds even outside
the good sets.  In particular no bound on the individual velocities is needed."  Together with
Proposition 5's requirement "`P` locally Lipschitz, `|𝔇_N P| + R` bounded by a power of `N`".

Lean form (the printed prose made into three claims, for every change of variables `sh`
satisfying `PairShift.Spec`, whose `tilde` is locally Lipschitz): (1) `P = Pfull` is locally
Lipschitz on `[0,T] × Config N` in `(t, Z)` (original variables); (2) `P` is differentiable almost
everywhere there (Rademacher; Q18); (3) there is `k` such that for every `ev` solving `eq:res`, every
set `𝒢` and every `(t, Z̃)`: `|𝔇_N (P_0 - T_1)| + R ≤ N^k` (no row or occupation hypothesis).
Differs from the paper: the constant `k` is uniform in `N ≥ 2`, `t ∈ [0,T]` and the data; claim (3)
is for `P` in the new variables (`R` and `𝔇_N` are defined there).

Main declarations: `ADiffStatement`, `P_locally_lipschitz`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory

/-- **Regularity of `P` and polynomial bounds** (rev3 L1509-1517; B.4.15). -/
def ADiffStatement : Prop :=
  ∀ ω T β c C₀ κ : ℝ, ∀ χ : ℝ → ℝ, ∀ W : Phase → ℝ, ∀ n : ℝ, ∀ fin : Phase → ℝ,
  ∀ ϕ : Phase → ℝ, ∀ Cg : ℝ, PairDatum ω T β c C₀ κ χ W n fin ϕ Cg →
  ∃ k : ℝ, ∀ f : ℝ → Phase → ℝ, ∀ φ : ℝ → ℝ → Phase → Phase, ∀ N : ℕ, ∀ Kε : Pos → Pos,
    PairSol ω T β c C₀ fin f φ N Kε →
    ∀ sh : PairShift N, sh.Spec ⟨ω, β, κ, χ, f, referenceDensity ϕ Cg W fin φ N, φ, Kε⟩ →
      (∀ p ∈ Set.Icc (0 : ℝ) T ×ˢ (Set.univ : Set (Config N)), ∃ U ∈ nhds p, ∃ K : NNReal,
        LipschitzOnWith K (fun q : ℝ × Config N =>
          (⟨ω, β, κ, χ, f, referenceDensity ϕ Cg W fin φ N, φ, Kε⟩ : PairEnv).Pfull sh q.1 q.2) U) ∧
      (∀ᵐ p ∂(volume.restrict (Set.Icc (0 : ℝ) T ×ˢ (Set.univ : Set (Config N)))),
        DifferentiableAt ℝ (fun q : ℝ × Config N =>
          (⟨ω, β, κ, χ, f, referenceDensity ϕ Cg W fin φ N, φ, Kε⟩ : PairEnv).Pfull sh q.1 q.2) p) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) T, ∀ Zn : Config N, ∀ ev : Fin N → Pos,
        (⟨ω, β, κ, χ, f, referenceDensity ϕ Cg W fin φ N, φ, Kε⟩ : PairEnv).ResidualEq N sh t Zn
          ev → ∀ 𝒢 : Finset (Fin N),
          |(⟨ω, β, κ, χ, f, referenceDensity ϕ Cg W fin φ N, φ, Kε⟩ : PairEnv).DNew sh
              (fun s Y => (⟨ω, β, κ, χ, f, referenceDensity ϕ Cg W fin φ N, φ, Kε⟩ :
                PairEnv).P0 N s Y -
                (⟨ω, β, κ, χ, f, referenceDensity ϕ Cg W fin φ N, φ, Kε⟩ : PairEnv).T1 sh s Y)
              t Zn ev| +
            (⟨ω, β, κ, χ, f, referenceDensity ϕ Cg W fin φ N, φ, Kε⟩ : PairEnv).Rlong sh t Zn
              ev 𝒢 ≤ (N : ℝ) ^ k)

/-- rev3 L1509-1517 (B.4.15, Q18). Route: contraction with Lipschitz inverse, Fubini. -/
theorem P_locally_lipschitz : ADiffStatement := by
  sorry

end CoulombCutoff
