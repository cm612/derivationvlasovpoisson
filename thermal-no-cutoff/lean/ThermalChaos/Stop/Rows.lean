module
public import ThermalChaos.Partition.Split

/-! Gate E2b, block A.  A2: row estimate (TeX L484-504, `eq:row`). -/

@[expose] public section
namespace ThermalChaos
open MeasureTheory Set
open scoped ENNReal

/-- The three estimates of `eq:row` (TeX L485-504) for a given `a`, written as a predicate so that
every later statement can take "a fixed as in the paper" as a hypothesis `RowEstimate g β Cρ a`
and so that all constants stay uniform in `ρ`: constants may depend on `(g, β, Cρ, a, k)`, never on
`ρ`, `N` (beyond the threshold), the prescribed positions or the parameter `λ`.
 (1) prescribed first `k` positions, `|λ| ≤ 8β`: `∫ 1_{R ≤ 100} e^{λ D} ≤ C_k` uniformly in the marks
     (arbitrary marks, `h` is bounded so coinciding marks are harmless);
 (2) `μ^{⊗N}(R > 50) ≤ C N^{-30}`;
 (3) `E exp(c|L|) ≤ C`.
All integrals in `ℝ≥0∞`. -/
def RowEstimate (g : Geometry) (β Cρ a : ℝ) : Prop :=
  0 < a ∧ a < 1/16 ∧
  (∀ k : ℕ, ∃ Ck : ℝ, 0 < Ck ∧ ∃ N₀ : ℕ, ∀ ρ : Position g → ℝ,
      probabilityDensity g Cρ ρ → ∀ N : ℕ, N₀ ≤ N → k ≤ N →
      ∀ x : Fin N → Position g, ∀ lam : ℝ, |lam| ≤ 8 * β →
        ∫⁻ X, (if Rval g a X ≤ 100 then ENNReal.ofReal (Real.exp (lam * Dval g a ρ X)) else 0)
          ∂markedLaw g ρ k x ≤ ENNReal.ofReal Ck) ∧
  (∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ ρ : Position g → ℝ, probabilityDensity g Cρ ρ →
      ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
        (Measure.pi fun _ : Fin N => mu g ρ) {X | 50 < Rval g a X} ≤
          ENNReal.ofReal (C * (N:ℝ)^(-30 : ℝ))) ∧
  (∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ N₀ : ℕ, ∀ ρ : Position g → ℝ, probabilityDensity g Cρ ρ →
      ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
        ∫⁻ X, ENNReal.ofReal (Real.exp (c * |Lval g a ρ X|)) ∂(Measure.pi fun _ : Fin N => mu g ρ)
          ≤ ENNReal.ofReal C)

/-- A2 (TeX L484-504): `a` can be fixed, depending only on `(g, β, Cρ)`, such that `eq:row` holds;
in fact for every `a ≤ a₀` (the proof only uses `b ≤ C a²`, `v ≤ C a`).
Proof route: (1) delete the first `k` positions: on `{R ≤ 100}` this changes `D` by at most `C k`
(each deleted row sum is `≤ 100` and `qh ≤ 1`, so `|ΔD| ≤ 2·100 k + 2k` after centring; `centered_facts`
gives `≥ -2b`), the remaining row sums only decrease (`h ≥ 0`); on the remaining positions
`|z_m(X_m)| ≤ 16β(100+3b)`; apply `one_sided_exponential` (P4) with threshold
`Λ = 1+1616β` to `hKernel_data` (`b ≤ C a²`) and `a` small so that `8β·C a² ≤ c_Λ`; for the
negative `λ` the restriction is void (`negative_restriction`).  (2) condition on `X_i`; the row
terms `Y_j = q h` are independent in `[0,1]` with `Σ E Y_j ≤ 1`, `Σ E Y_j² ≤ C a/N`;
`N^{Y_j} ≤ 1 + Y_j log N + N Y_j²` gives `E N^{ΣY_j} ≤ C N`, then Markov and a union bound over `i`.
(3) `one_sided_exponential` for `smoothGreen` shifted by a constant (`green_split`: `|smoothGreen| ≤ C/a`)
with both signs of a small parameter (`negative_restriction`).
Difference from the paper: the paper fixes `a` once; here `a₀` plays that role and the
statement holds for all smaller `a` (so later statements may take any `a` with `RowEstimate`). -/
theorem row_estimate (g : Geometry) (hg : ValidGeometry g) (β Cρ : ℝ) (hβ : 0 < β)
    (hCρ : 0 < Cρ) :
    ∃ a₀ : ℝ, 0 < a₀ ∧ a₀ < 1/16 ∧ ∀ a : ℝ, 0 < a → a ≤ a₀ → RowEstimate g β Cρ a := by
  sorry

end ThermalChaos
