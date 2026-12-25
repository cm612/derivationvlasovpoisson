module

public import ChaosF.Setting.Law
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! # Part F, `main_core_work` (`corework:bound`): the definitions (prefix `crw`).

Verbatim copies of the definitions of `Final/Extras.lean` (L99-L146) with primed names, so that the file does not import
`Final/Extras` (which carries the other sorried headline statements):
* `crwPairForce` = `F_ij = q |K_eps(x_ij)|`, `crwPairWeight` = `omega_ij = min(1, r_ij + |w_ij|)`, `crwPairNormal` = `n_ij`;
* `crwCoreSum` = the sum over the pairs `i < j` with `r_ij <= eps`;
* `crwCoreWorkGood` is `CoreWorkGood` (the good event of `corework:bound`), split into the two displays
  `CrwFirst` (the work bound, up to the time `te`) and `CrwSecond` (the test bound, for all `t <= T`).

Paths are `Z : ℝ → Config N`; the trajectory of the initial datum `Z₀` is `fun t => particleFlow ζ β t Z₀`.
-/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory Set
open scoped ENNReal

/-- `F_ij = q |K_eps(x_ij)|` (copy of `pairForce`, with `q = 1/N`). -/
noncomputable def crwPairForce (ζ : ℝ → ℝ) (β : ℝ) {N : ℕ} (Z : Config N) (i j : Fin N) : ℝ :=
  (N : ℝ)⁻¹ * ‖coreForce ζ (coreRadius β N) ((Z i).1 - (Z j).1)‖

/-- `omega_ij = min(1, r_ij + |w_ij|)` (copy of `pairWeight`). -/
noncomputable def crwPairWeight {N : ℕ} (Z : Config N) (i j : Fin N) : ℝ :=
  min 1 (‖(Z i).1 - (Z j).1‖ + ‖(Z i).2 - (Z j).2‖)

/-- `n_ij = x_ij / r_ij` (copy of `pairNormal`). -/
noncomputable def crwPairNormal {N : ℕ} (Z : Config N) (i j : Fin N) : Pos :=
  ‖(Z i).1 - (Z j).1‖⁻¹ • ((Z i).1 - (Z j).1)

/-- The sum of a summand `s i j` over the pairs `i < j` with `r_ij <= eps` (copy of `coreSum`). -/
noncomputable def crwCoreSum {N : ℕ} (β : ℝ) (Z : Config N) (s : Fin N → Fin N → ℝ) : ℝ := by
  classical
  exact ∑ ij ∈ Finset.univ.filter (fun ij : Fin N × Fin N =>
      ij.1 < ij.2 ∧ ‖(Z ij.1).1 - (Z ij.2).1‖ ≤ coreRadius β N), s ij.1 ij.2

/-- The work integrand of a path: `∑_{i<j, r_ij <= eps} F_ij omega_ij` at time `u`. -/
noncomputable def crwWork (ζ : ℝ → ℝ) (β : ℝ) {N : ℕ} (Z : ℝ → Config N) (u : ℝ) : ℝ :=
  crwCoreSum β (Z u) (fun i j => crwPairForce ζ β (Z u) i j * crwPairWeight (Z u) i j)

/-- First display of `corework:bound` on the path `Z` up to the time `te`:
`q ∫_0^te ∑_{i<j, r_ij<=eps} F_ij omega_ij du <= C eps` (the first conjunct of `CoreWorkGood`, for `T = te`). -/
def CrwFirst (ζ : ℝ → ℝ) (β : ℝ) (C te : ℝ) {N : ℕ} (Z : ℝ → Config N) : Prop :=
  ENNReal.ofReal ((N : ℝ)⁻¹) * ∫⁻ t in Icc 0 te, ENNReal.ofReal (crwWork ζ β Z t) ≤
    ENNReal.ofReal (C * coreRadius β N)

/-- Second display of `corework:bound` on the path `Z`: for every measurable vector test `A` with
`‖A_t‖_∞ + Lip(A_t) <= 1`, the part `q ∫_0^t ∑_{i<j, r_ij<=eps} F_ij n_ij·(A_u(Z_i) - A_u(Z_j)) du` is `<= C eps`,
uniformly in `t ∈ [0, te]`. -/
def CrwSecond (ζ : ℝ → ℝ) (β : ℝ) (C te : ℝ) {N : ℕ} (Z : ℝ → Config N) : Prop :=
  ∀ A : ℝ → Phase → Pos, Measurable (fun p : ℝ × Phase => A p.1 p.2) →
    (∀ t, ∃ a L : ℝ, 0 ≤ a ∧ 0 ≤ L ∧ a + L ≤ 1 ∧ (∀ z, ‖A t z‖ ≤ a) ∧ ∀ z z', ‖A t z - A t z'‖ ≤ L * dist z z') →
    ∀ t ∈ Icc 0 te,
      |(N : ℝ)⁻¹ * ∫ u in (0 : ℝ)..t, crwCoreSum β (Z u) (fun i j =>
          crwPairForce ζ β (Z u) i j *
            inner ℝ (crwPairNormal (Z u) i j) (A u (Z u i) - A u (Z u j)))| ≤ C * coreRadius β N

/-- The good event of `corework:bound` (copy of `CoreWorkGood`) for the trajectory of `Z₀`, with the two displays. -/
def CrwGood {N : ℕ} (ζ : ℝ → ℝ) (β T C : ℝ) (Z₀ : Config N) : Prop :=
  CrwFirst ζ β C T (fun t => particleFlow ζ β t Z₀) ∧ CrwSecond ζ β C T (fun t => particleFlow ζ β t Z₀)

/-- The observable of the transfer `trt_transfer`: the first display up to the time `te`, for the path `Z`. -/
def crwQ (ζ : ℝ → ℝ) (β C : ℝ) {N : ℕ} : (ℝ → Config N) → ℝ → Prop :=
  fun Z te => CrwFirst ζ β C te Z

end ChaosF.Proofs
