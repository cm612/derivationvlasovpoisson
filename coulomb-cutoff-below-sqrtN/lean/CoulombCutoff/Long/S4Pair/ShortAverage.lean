module

public import CoulombCutoff.Long.S4Pair.SecondMoment
public import CoulombCutoff.Long.S4Pair.ShortAverageTransfer
public import CoulombCutoff.Long.S4Pair.ShortAverageDeterministic
public import CoulombCutoff.Long.S4Pair.ShortAverageShell
public import CoulombCutoff.Long.S4Pair.ShortAveragePairCost
public import CoulombCutoff.Long.S4Pair.ShortAverageFar
public import CoulombCutoff.Long.S4Pair.ShortAverageVerySlow
public import CoulombCutoff.Long.S4Pair.ShortAverageAssemblyAux
public import CoulombCutoff.Long.S4Pair.ShortAverageStoppedTimes
public import CoulombCutoff.Long.S4Pair.ShortAverageMeasurable

/-!
# rev3 §4.7: the short average in time, `∫ R ≪ p` (node B.4.14)

Realises L1448-1507 and the last clause of Proposition 5 (L679-681): up to any time `t_*` on which
`λ ≤ Bp` and `max_i d(Z_i, Z̄_i) ≤ C_* η` throughout, `∫_0^{t_*} R(t, Z(t)) dt ≪ p` except with
probability `O_D(N^{-D})`, for fixed `B, C_*, D > 0`; `R` is `eq:R` for the maximal set `𝒢`.
Route: one-body terms `≼ p τ`; per shell `L^{o(1)}/(N m r)(⟨u⟩⁻¹ + m² M_1/r)`; absolute row
Bernstein for `r ≥ L^{-20}` or `|u| ≥ L^{1.1}`; `O(log N)` neighbours for `r < L^{-20}`,
`|u| ≤ L^{-5}`; time cut into intervals of length `h = L^{-13}`, `O(p)` exceptional vertices per
interval (Lemma `delete`, `eq:transfer`), `O(p²)` remaining pairs, integrated bound `≼ 1/(N r)`;
summing costs `≼ p²/(N h ε) ≪ p` since `a + 13 + 21 + y < 42` (asserted).

Lean form: same shape as the last conjunct of `LogCorrectionStatement`, with the §3 change of
variables: after the datum and the constant `Cb > 0` of `B`, the cutoff constants of
`eq:inverse` range over `c₁ ∈ (0, c₁⁰]`, `cc ∈ (0, θ c₁]` (the regime of `velocityChange_exists`,
B.3.7, in which the map `Z ↦ Z̃` exists and is unique; thresholds `c₁⁰, θ` chosen first); then the
subpower `σ` of the `H_D` condition in `𝒢`; the functions `cR, CR` of `(B, C_*, D)` and `N₀` are
chosen before `f`, `N`, `K_ε`.  `Z̃(t) = tl(t, Φ_t Z₀)` for the map `tl` of `IsShiftMap` (the cutoff
evaluated at the original variables), `e_i(t) = eVelPath`, `𝒢(t) = 𝒢fun t Z̃(t)` for any function
`𝒢fun` returning maximal row-good sets with measurable membership sets (as `goodSet_maximal`,
B.4.10, provides).  The time integral is the lower Lebesgue integral of `R ≥ 0` over `[0, t_*]`,
so no junk value can make the bound vacuous (G25).  The statement only integrates up to `t_*`. The proof uses the Vlasov continuation after `t_*`
(L1453) for the short inner windows that begin just before the stopping time.
Differs from the paper: D3 (outer measure), D6 (`N ≥ 2`), D19; `N ≥ N₀` (for smaller `N` Proposition 5 is
satisfied with `R = 0`); the integral is a lower Lebesgue integral (equal to the Bochner integral
when `R` is integrable along the path, B.4.15).

Main declarations: `ShortAverageStatement`, `int_R_small`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory

/-- **`∫ R ≪ p`** (rev3 L679-681, L1448-1507; B.4.14); see the module docstring. -/
def ShortAverageStatement : Prop :=
  ∀ ω T β c C₀ κ : ℝ, ∀ χ : ℝ → ℝ, ∀ W : Phase → ℝ, ∀ n : ℝ, ∀ fin : Phase → ℝ,
  ∀ ϕ : Phase → ℝ, ∀ Cg : ℝ, PairDatum ω T β c C₀ κ χ W n fin ϕ Cg →
  ∀ Cb : ℝ, 0 < Cb → ∃ c₁₀ θ : ℝ, 0 < c₁₀ ∧ 0 < θ ∧
  ∀ c₁ : ℝ, 0 < c₁ → c₁ ≤ c₁₀ → ∀ cc : ℝ, 0 < cc → cc ≤ θ * c₁ →
  ∀ σ : ℝ, 0 < σ → ∃ cR CR : ℝ → ℝ → ℝ → ℝ, (∀ B Cs D : ℝ, 0 < cR B Cs D) ∧ ∃ N₀ : ℕ,
    ∀ f : ℝ → Phase → ℝ, ∀ φ : ℝ → ℝ → Phase → Phase, ∀ N : ℕ, ∀ Kε : Pos → Pos, ∀ ob : PairObs,
    PairSolObs ω T β c C₀ fin f φ N Kε ob → N₀ ≤ N →
    ∀ tl : ℝ → Config N → Config N,
      (⟨ω, β, κ, χ, f, referenceDensity ϕ Cg W fin φ N, φ, Kε, ob⟩ : PairEnv).IsShiftMap Cb cc c₁ T N
        tl →
    ∀ 𝒢fun : ℝ → Config N → Finset (Fin N),
      (∀ t ∈ Set.Icc (0 : ℝ) T, ∀ Z, IsMaximalRowGood ⟨ω, β, κ, χ, f, referenceDensity ϕ Cg W fin φ N, φ, Kε, ob⟩ N t Z σ
        (𝒢fun t Z)) →
      (∀ i, MeasurableSet {q : ℝ × Config N | i ∈ 𝒢fun q.1 q.2}) →
    ∀ B Cs D : ℝ, 0 < B → 0 < Cs → 0 < D →
    ∀ Φ : ℝ → Config N → Config N, IsParticleFlow Kε Φ →
      initialLaw fin N {Z₀ | ∃ ts ∈ Set.Icc (0 : ℝ) T,
          (∀ t ∈ Set.Icc (0 : ℝ) ts,
            logRatio Φ (referenceDensity ϕ Cg W fin φ N) fin t Z₀ ≤ B * pLong β κ N ∧
            ∀ i, phaseDist (Φ t Z₀ i) (φ t 0 (Z₀ i)) ≤ Cs * etaScale β N) ∧
          ENNReal.ofReal (CR B Cs D * lScale N ^ (-cR B Cs D) * pLong β κ N) <
            ∫⁻ t in Set.Icc (0 : ℝ) ts, ENNReal.ofReal
              ((⟨ω, β, κ, χ, f, referenceDensity ϕ Cg W fin φ N, φ, Kε, ob⟩ : PairEnv).Rlong Cb N t
                (tl t (Φ t Z₀))
                (fun i => (⟨ω, β, κ, χ, f, referenceDensity ϕ Cg W fin φ N, φ, Kε, ob⟩ :
                  PairEnv).eVelPath (fun s => tl s (Φ s Z₀)) t i)
                (𝒢fun t (tl t (Φ t Z₀))))} ≤
        ENNReal.ofReal (CR B Cs D * (N : ℝ) ^ (-D))

/-- rev3 L1448-1507 (B.4.14). Route: shells, interval partition `h = L^{-13}`,
Lemma `delete`, `eq:transfer` (B.2.13). -/
theorem int_R_small : ShortAverageStatement := by
  sorry

end CoulombCutoff
