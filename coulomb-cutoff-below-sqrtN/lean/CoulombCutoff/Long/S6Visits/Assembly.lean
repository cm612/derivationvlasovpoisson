module

public import CoulombCutoff.Long.S1Intro.Visits
public import CoulombCutoff.MainTheoremLong
public import CoulombCutoff.Long.S2Law.Deduction
public import CoulombCutoff.Long.S6Visits.Concentration
public import CoulombCutoff.Long.S6Visits.Grid
public import CoulombCutoff.Long.S6Visits.Flux

/-!
# Theorem 3 from the pieces of §6.1 (rev3 L2026-2133)

Realises the assembly of the proof of Theorem 3 ("Close encounters", `theo:visits`, L267-279;
proof §6.1, L2026-2133; node B.6.8, G41): the comparison with the cylinder tests, the sums of
their probabilities, the concentration of the counts, the deterministic grid and the choice of the
parameters.

Lean form:
* `visit_law_dStar`: for the parameters of §2.2 fixed (`LongData`: `κ`, a mollifier `ϕ`, an
  admissible `C_g`), with probability `≥ 1 - C N^{-D}`, on all closed `I ⊆ [0, T]` of length
  `≤ h₀`, `|C_I/(N² ε²) - 𝒜(I)| ≤ C d_*`. `h₀` depends only on the bound `G` of `‖∇E‖_∞` (it is
  the `h₀` of `cylinder_tests`), `C` on the data and `D`. Route: `eq:max` from Theorem 1 (the
  hypothesis `LongMainStatement`, with `D + 2` to pay for the union over the `O(d_*^{-2})` grid
  intervals) with constant `C_*`; `cylinder_tests` (B.6.3) with `C_*` gives `C₁, C₂, C₃, N₀`;
  `sum_cylinder_prob`, `endpoint_prob_le`, `slow_prob_le` (B.6.4); `pair_count_sum` (both signs)
  and `extra_count_sum` (B.6.5); `visit_grid`, `visit_grid_monotone` (B.6.6) with `h = h₀/2`,
  `d = d_*`, `α(t) = (π/2) ∫∫ |v - v'| f_t f_t'`, integrable by `collisionIntegrand_integrable`
  (B.6.1); the arithmetic `ε, η, η⁴/d_*, p d_*², 𝒜/N ≲ d_*` from `visit_parameters` and
  `pair_count_exponents` (B.6.2, B.6.5); `N < N₀` is absorbed in `C`.
* `visits_of_pieces`: Theorem 3 (`VisitsStatement`) from `visit_law_dStar`, choosing inside
  `κ := min(1/200000, ν)` (so `10κ/126 ≤ ν`, L2133 and `dStar_eq_rpow`), a mollifier
  (`exists_isMollifier`) and `C_g` (`exists_mollifierConstant`). This step is proved.

Differs from the paper: the paper's "with `C` as in that theorem" is the hypothesis
`LongMainStatement` (Theorem 1 is used only through `eq:max`); D3 (outer measure), D6 (`N ≥ 2`).

Main declarations: `visit_law_dStar`, `visits_of_pieces`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory

/-- **`eq:visitlaw` with error `C d_*`** (rev3 L2026-2133, R3.6.3-R3.6.6; B.6.8, G41): the
assembly of §6.1 for fixed parameters of §2.2; see the module docstring for the route. -/
theorem visit_law_dStar (hmain : LongMainStatement) :
    ∀ G : ℝ, ∃ h₀ : ℝ, 0 < h₀ ∧
    ∀ ω T β c κ : ℝ, ∀ W : Phase → ℝ, ∀ n : ℝ, ∀ fin : Phase → ℝ, ∀ ϕ : Phase → ℝ, ∀ Cg : ℝ,
    LongData ω T β c κ W n fin ϕ Cg → ∀ C₀ D : ℝ, 0 < D → ∃ C : ℝ,
    ∀ f : ℝ → Phase → ℝ, IsClassicalVPSolution ω f → f 0 = fin →
      (β ≤ 67 / 120 ∨ DispersionHyp ω f T c) →
      (∀ t ∈ Set.Icc (0 : ℝ) T, ∀ x : Pos, ‖fderiv ℝ (selfField ω f t) x‖ ≤ G) →
      ∀ N : ℕ, 2 ≤ N → ∀ Kε : Pos → Pos, IsCutoffKernel ω (cutoffScale β N) C₀ Kε →
      ∀ Φ : ℝ → Config N → Config N, IsParticleFlow Kε Φ →
        initialLaw fin N {Z₀ | ∃ a b : ℝ, 0 ≤ a ∧ a ≤ b ∧ b ≤ T ∧ b - a ≤ h₀ ∧
            C * dStar β κ N <
              |(pairEncounterCount Φ (cutoffScale β N) (Set.Icc a b) Z₀ : ℝ) /
                  ((N : ℝ) ^ 2 * cutoffScale β N ^ 2) - collisionRate f (Set.Icc a b)|} ≤
          ENNReal.ofReal (C * (N : ℝ) ^ (-D)) := by
  sorry

/-- **Theorem 3 from the pieces of §6.1** (rev3 L2026-2133; B.1.4, B.6.8, G41): `κ`, `ϕ`, `C_g`
are chosen inside, with `10κ/126 ≤ ν`, and `d_* = N^{-δ_β + 10κ/126} ≤ N^{-δ_β + ν}`. -/
theorem visits_of_pieces (hmain : LongMainStatement) : VisitsStatement := by
  intro G
  obtain ⟨h₀, hh₀, hlaw⟩ := visit_law_dStar hmain G
  refine ⟨h₀, hh₀, ?_⟩
  intro ω hω T hT β hβ c hc C₀ D ν hD hν W n fin hfin
  set κ : ℝ := min (1 / 200000) ν with hκ
  have hκpos : 0 < κ := lt_min (by norm_num) hν
  have hκlt : κ < 1 / 100000 := (min_le_left _ _).trans_lt (by norm_num)
  have hκν : κ ≤ ν := min_le_right _ _
  obtain ⟨ϕ, hϕ⟩ := exists_isMollifier
  obtain ⟨Cg, hCg⟩ := exists_mollifierConstant hfin hϕ
  have hdata : LongData ω T β c κ W n fin ϕ Cg :=
    ⟨hω, hT, hβ, hc, ⟨hκpos, hκlt⟩, hfin, hϕ, hCg⟩
  obtain ⟨C, hC⟩ := hlaw ω T β c κ W n fin ϕ Cg hdata C₀ D hD
  refine ⟨max C 0, ?_⟩
  intro f hf hf0 hdisp hG N hN Kε hK Φ hΦ
  have hN1 : 1 ≤ N := by omega
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have hd : dStar β κ N ≤ (N : ℝ) ^ (-deltaBeta β + ν) := by
    rw [dStar_eq_rpow β κ hN1]
    exact Real.rpow_le_rpow_of_exponent_le hNr (by linarith)
  have hd0 : 0 ≤ dStar β κ N := by
    rw [dStar_eq_rpow β κ hN1]
    positivity
  calc initialLaw fin N {Z₀ | ∃ a b : ℝ, 0 ≤ a ∧ a ≤ b ∧ b ≤ T ∧ b - a ≤ h₀ ∧
          max C 0 * (N : ℝ) ^ (-deltaBeta β + ν) <
            |(pairEncounterCount Φ (cutoffScale β N) (Set.Icc a b) Z₀ : ℝ) /
                ((N : ℝ) ^ 2 * cutoffScale β N ^ 2) - collisionRate f (Set.Icc a b)|}
      ≤ initialLaw fin N {Z₀ | ∃ a b : ℝ, 0 ≤ a ∧ a ≤ b ∧ b ≤ T ∧ b - a ≤ h₀ ∧
          C * dStar β κ N <
            |(pairEncounterCount Φ (cutoffScale β N) (Set.Icc a b) Z₀ : ℝ) /
                ((N : ℝ) ^ 2 * cutoffScale β N ^ 2) - collisionRate f (Set.Icc a b)|} := by
        refine measure_mono fun Z₀ hZ => ?_
        obtain ⟨a, b, ha, hab, hb, hl, hlt⟩ := hZ
        refine ⟨a, b, ha, hab, hb, hl, lt_of_le_of_lt ?_ hlt⟩
        calc C * dStar β κ N ≤ max C 0 * dStar β κ N :=
              mul_le_mul_of_nonneg_right (le_max_left _ _) hd0
          _ ≤ max C 0 * (N : ℝ) ^ (-deltaBeta β + ν) :=
              mul_le_mul_of_nonneg_left hd (le_max_right _ _)
    _ ≤ ENNReal.ofReal (C * (N : ℝ) ^ (-D)) := hC f hf hf0 hdisp hG N hN Kε hK Φ hΦ
    _ ≤ ENNReal.ofReal (max C 0 * (N : ℝ) ^ (-D)) :=
        ENNReal.ofReal_le_ofReal
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))

end CoulombCutoff
