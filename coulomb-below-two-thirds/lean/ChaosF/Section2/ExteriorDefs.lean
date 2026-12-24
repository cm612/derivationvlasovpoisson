module

public import ChaosF.Section2.LikelihoodDefs
public import RepulsiveChaos.Likelihood.Average

/-! # Part F, Section 2: definitions for `Section2/Exterior.lean` -/

@[expose] public section

namespace ChaosF

open MeasureTheory Set Classical
open scoped ENNReal

export RepulsiveChaos (RadialCutoff radialForce)

/-- `K^out = K_ε - K^{d/4}`, `K^r = χ(|·|/r) K_ε`. -/
noncomputable def outForce (χ ζ : ℝ → ℝ) (ε d : ℝ) (x : Pos) : Pos :=
  coreForce ζ ε x - radialForce χ (coreForce ζ ε) (d / 4) x

/-- `Y^out_{i,S}(u)`, as a function of the configuration at the time `u`. -/
noncomputable def outRow {N : ℕ} (Kout : Pos → Pos) (f : ℝ → Phase → ℝ) (u : ℝ) (Z : Config N) (S : Finset (Fin N)) (i : Fin N) : Pos :=
  ∑ k ∈ S.erase i, (charge N • Kout ((Z i).1 - (Z k).1) - ((N : ℝ) - 1)⁻¹ • E f u (Z i).1)

/-- The same row restricted to the sources with `|X_i(b) - X_k(b)| > ℓ`, minus the actual conditional mean given the mark of `i`.  The arguments are the marks
at the time `a`; `φ` is the Vlasov characteristic flow. -/
noncomputable def outRowTerminal {N : ℕ} (Kout : Pos → Pos) (f : ℝ → Phase → ℝ) (φ : ℝ → ℝ → Phase → Phase) (a b ℓ u : ℝ)
    (Z : Config N) (S : Finset (Fin N)) (i : Fin N) : Pos :=
  let U : Phase → Phase → Pos := fun z z' =>
    if ℓ < ‖(φ b a z).1 - (φ b a z').1‖ then charge N • Kout ((φ u a z).1 - (φ u a z').1) else 0
  ∑ k ∈ S.erase i, (U (Z i) (Z k) - ∫ z', U (Z i) z' ∂(markLaw f a))

/-- `∫_a^t ((t-u)/h, 1) Y(u) du`: the position part (normalised by `h`) and the velocity part. -/
noncomputable def impulseVec (h a t : ℝ) (Y : ℝ → Pos) : Phase :=
  (∫ u in a..t, ((t - u) / h) • Y u, ∫ u in a..t, Y u)

/-- The strict inequalities between the exponents of `p = N^θ`, `d = N^(-δd)`, `h = N^(-δh)` used in the proof: `N d³ ≤ 1`, `N h d² ≤ 1`, `pq/d² ≪ 1`, `p d ≪ 1`,
`p h ≪ 1`, `p² q ≪ 1`, `p³ q² d^{-3} ≪ 1`, `p³ q² h ≪ d⁴`; and `d ≥ N^(-7/10) ≥ ε` with a gap. -/
structure ExteriorExponents (θ δd δh : ℝ) : Prop where
  theta_pos : 0 < θ
  d_le : 1 / 3 ≤ δd
  hd : 1 ≤ δh + 2 * δd
  h_pos : 0 < δh
  row : θ - 1 + 2 * δd < 0
  pd : θ < δd
  ph : θ < δh
  pp : 2 * θ < 1
  cap_inst : 3 * θ - 2 + 3 * δd < 0
  cap_int : 3 * θ - 2 - δh + 4 * δd < 0
  core : δd < 7 / 10

theorem exteriorExponents_inner : ExteriorExponents (100315 * eta) (370559 * eta) (260880 * eta) := by
  constructor <;> norm_num [eta]

theorem exteriorExponents_outer : ExteriorExponents (100315 * eta) (390269 * eta) (219583 * eta) := by
  constructor <;> norm_num [eta]

/-- The conclusions `ext:A` and `ext:max` for a family of rows `Y u i` on the step from `a` to `b` (`b < a` allowed). -/
def ExteriorImpulseBounds {N : ℕ} (Λ h d a b : ℝ) (Y : ℝ → Fin N → Pos) : Prop :=
  ∃ s : Fin N → ℝ, (∀ i, ∀ t ∈ uIcc a b, ‖impulseVec h a t (fun u => Y u i)‖ ≤ s i) ∧
    (∀ i, s i ≤ Λ * (likelihoodScale N * charge N * h / d ^ 2)) ∧
    (∑ i, s i ^ 2 ≤ Λ * h) ∧
    ∃ R : Finset (Fin N), (R.card : ℝ) ≤ Λ * likelihoodScale N ∧
      ∀ i, i ∉ R → s i ≤ Λ * (h * (scD N * likelihoodScale N ^ (1 / 3 : ℝ) + charge N / d ^ 2))

end ChaosF
