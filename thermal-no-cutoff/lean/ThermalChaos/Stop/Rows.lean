module
public import ThermalChaos.Stop.RowEst.Assembly
public import ThermalChaos.Partition.Split
public import ThermalChaos.Stop.Defs

/-! Gate E2b, block A.  A2: row estimate (TeX L484-504, `eq:row`). -/

@[expose] public section
namespace ThermalChaos
open MeasureTheory Set
open scoped ENNReal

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
    ∃ a₀ : ℝ, 0 < a₀ ∧ a₀ < 1/16 ∧ ∀ a : ℝ, 0 < a → a ≤ a₀ → RowEstimate g β Cρ a :=
  StopProofs.row_estimate_proof g hg β Cρ hβ hCρ

end ThermalChaos
