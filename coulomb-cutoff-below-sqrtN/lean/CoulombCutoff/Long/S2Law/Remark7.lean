module

public import CoulombCutoff.Long.S2Law.Deduction

/-!
# Remark 7 of rev3: entropy bound for data with moments of any order

Realises Remark 7 of rev3 (L766-775; node B.2.3): for positive data with moments of any order and
`|∇ log f_in(z)| ≲ ⟨z⟩^b`, `b ≥ 0`, the entropy bound holds relative to `f_t^{⊗N}` as well.

Reading (L766-775, Q: "the entropy bound"): the bound of Remark 2(ii) (L229-231),
`sup_{t ≤ T} Ent(F_N(t) | f_t^{⊗N}) ≲ N^{α_β + ν}`, with `Ent(P|Q) = klDiv P Q` (`+∞` when `P`
is not absolutely continuous, as printed). Hypotheses: the assumptions of Theorem 1 (datum of
`eq:data`, `f` a classical solution with `f 0 = f_in`, extended range), `f_in > 0`,
`∫ ⟨z⟩^q f_in < ∞` for every `q ≥ 0` (moments of any order, with `⟨z⟩ = 1 + |z|`), and
`|∇ log f_in(z)| ≤ C_b ⟨z⟩^b`. The constant depends on `ν` and the data (including `b`, `C_b`
and the moments, which are part of the datum `fin`).
Differs from the paper: the paper says "the entropy bound" without a statement; the reading above
follows Remark 2(ii) (Q: unspecified exponent); D3, D6, D17, D19.

Main declarations: `remark7_holds`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory

/-- **Remark 7 of rev3** (L766-775; B.2.3). -/
theorem remark7_holds :
    ∀ ω ∈ ({1, -1} : Set ℝ), ∀ T : ℝ, 0 < T → ∀ β ∈ Set.Icc (1 / 2 : ℝ) (14 / 25), ∀ c : ℝ,
    0 < c → ∀ C₀ ν : ℝ, 0 < ν → ∀ W : Phase → ℝ, ∀ n : ℝ, ∀ fin : Phase → ℝ,
    IsLongDatum W n fin → (∀ z, 0 < fin z) →
    (∀ q : ℝ, 0 ≤ q → Integrable (fun z : Phase => (1 + ‖z‖) ^ q * fin z)) →
    ∀ b Cb : ℝ, 0 ≤ b → (∀ z, ‖fderiv ℝ (fun z => Real.log (fin z)) z‖ ≤ Cb * (1 + ‖z‖) ^ b) →
    ∃ C : ℝ, ∀ f : ℝ → Phase → ℝ, IsClassicalVPSolution ω f → f 0 = fin →
      (β ≤ 67 / 120 ∨ DispersionHyp ω f T c) →
      ∀ N : ℕ, 2 ≤ N → ∀ Kε : Pos → Pos, IsCutoffKernel ω (cutoffScale β N) C₀ Kε →
      ∀ Φ : ℝ → Config N → Config N, IsParticleFlow Kε Φ →
      ∀ t ∈ Set.Icc (0 : ℝ) T,
        InformationTheory.klDiv ((initialLaw fin N).map (Φ t)) (productLaw f t N) ≤
          ENNReal.ofReal (C * (N : ℝ) ^ (alphaBeta β + ν)) := by
  sorry

end CoulombCutoff
