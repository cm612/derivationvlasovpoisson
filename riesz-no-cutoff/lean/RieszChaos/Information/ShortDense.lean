module

public import RieszChaos.Information.ShortDenseDefs
public import RieszChaos.ProofsB.InfoGram.ShortCorollaryClosure
public import RieszChaos.ProofsB.Dense.DenseCorollaryProof

/-! # Headline statements of `Information/ShortDense`

The definitions and elementary lemmas are in `RieszChaos.Information.ShortDenseDefs`. -/

set_option linter.style.haveILetI false
set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Topology
open scoped Topology BigOperators ENNReal

namespace RieszChaos

/-- **Analytic node (`cor:short`, TeX 2767–2773).**

Let `t_N ↓ 0`.  If `‖F_{t_N} − Q_{t_N}‖_TV → 0` for all data of the
finite regularity class in `theo:fixed` with fixed `M ≥ 6`, then
`t_N log N → 0`.  If `t_N log N` is unbounded, there is a fixed smooth
datum in that theorem for which this distance tends to one along a
subsequence (simultaneously for both choices of `Q_t`).

The proof is the one of TeX 2775–2785: `eq:average` with `m ≍ N ^ ε`
along a subsequence with `t_N log N ≥ δ > 0` contradicts
`1 − 𝒜 ≤ ‖·‖_TV` and dominated convergence; in the unbounded case choose
`t_{N_j} log N_j ≥ j^3` and increasing dyadic scales
`m_j ≍ N_j ^ (ε / (D + j))`, `a_{m_j} := m_j ^ (−D − j)`, for which the
affinities are summable by `eq:average`, giving total-variation distance
tending to `1` along `(N_j)`. -/
theorem corollary_short (M : ℕ) (hM : 6 ≤ M) (t : ℕ → ℝ)
    (ht : IsShortTimeNullSequence t) :
    (ShortTVLimitZero M t → Tendsto (shortScale t) atTop (𝓝 0)) ∧
    (ShortScaleUnbounded t →
      ∃ (T : ℝ) (x : FixedDatumRaw) (s : ℕ → ℕ),
        0 < T ∧ IsSmoothFixedDatum T x ∧ StrictMono s ∧
          ∀ choice : FixedQChoice, ShortTVLimitOneAlong t s choice x) := by
  exact ProofsB.corollary_short_proof M hM t ht

/-- **Analytic node — B17 headline** (`cor:dense`, TeX 2793–2807,
proof TeX 2809–2888).

For every `A > 0` there is `T_A > 0` such that, for every sequence
`k_N` with `k_N ≤ N` and `k_N/N → 1`, every sequence `r_N` with
`1 ≤ r_N` eventually and `r_N = o(R_N)` where
`R_N = log(N / max(1, N - k_N))`, every countable set `D` dense in
`(0, T_A]`, and every family `X` of smooth data of Theorem 14 whose
initial density at the profile `u ∈ O_{A+1}` is
`f₀^u = Z_u⁻¹ exp(-⟨z⟩ + u(z))` and which is smooth on
`O_{A+1}`:

* there is a dense `G_δ` set `G ⊆ O_A` such that every `u ∈ G` has a
  subsequence `φ` along which `Λ_t^{(k_{φ(j)})}/r_{φ(j)} → +∞` in
  `F_t^{(k_{φ(j)})}`-probability, simultaneously for both reference
  laws `Q_t` (`FixedQChoice`), for every `t ∈ D` and for
  Lebesgue-almost every `t ∈ (0, T_A]`;
* for every `u ∈ O_A` and every prescribed neighbourhood `V₀` of zero
  there is a probability distribution of a random perturbation,
  supported in an arbitrarily small open `V ⊆ V₀` keeping `u + V`
  inside `O_{A+1}`, such that almost surely the perturbed profile
  `u + v` has the subsequence property (TeX 2804–2807).

The paper's datum at each `u` is the classical Vlasov solution together
with its Newton flows.  As in `theorem_fixed` (B14) and the standing
universal-quantification convention, the Lean statement quantifies
universally over every compatible family `X` rather than choosing one.
The existence of such a family `X` on `O_{A+1}` is the uniform
short-time Vlasov/flow existence used in the proof (open at the level of
Phase 3, not assumed as a hypothesis of the paper).
-/
theorem corollary_dense :
    ∀ A : ℝ, 0 < A →
      ∃ T_A : ℝ, 0 < T_A ∧
        ∀ (k : ℕ → ℕ) (r : ℕ → ℝ),
          (∀ N : ℕ, k N ≤ N) →
          Tendsto (fun N : ℕ => (k N : ℝ) / (N : ℝ)) atTop (𝓝 1) →
          (∀ᶠ N : ℕ in atTop, 1 ≤ r N) →
          Tendsto (fun N : ℕ => r N / denseRN k N) atTop (𝓝 0) →
          ∀ (D : Set ℝ),
            IsDenseSubset D (Set.Ioc (0 : ℝ) T_A) →
            D.Countable →
            ∀ (X : CbSmoothProfile → FixedDatumRaw),
              (∀ u ∈ profileOA (A + 1),
                fixedDatumInitial (X u) = normalizedExpDensity u) →
              (∀ u ∈ profileOA (A + 1), IsSmoothFixedDatum T_A (X u)) →
                CorDenseDenseGdelta T_A k r D X A ∧
                CorDenseRandomPerturbation T_A k r D X A := by
  exact ProofsB.dense_corollary_proof

end RieszChaos
