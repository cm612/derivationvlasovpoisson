module

public import ChaosF.Section3.WorkDefs
public import ChaosF.Gen.DensBasicC
public import ChaosF.Setting.CutoffBound

/-! # Part F: the statements of the uniform work estimates as propositions

`Work.FixedUnif`, `Work.SignedUnif`, `Work.ScoreBumpsUnif` are the statements of `Work.fixed_bounds_unif`, `Work.signed_scalar_unif` and
`Work.signed_score_bumps_unif` (Section3/WorkBounds.lean), with all variables quantified.  Proof files use them as explicit hypotheses; the nodes are then
closed with the theorems of `WorkBounds.lean`. -/

@[expose] public section

namespace ChaosF

open MeasureTheory Set Classical
open scoped ENNReal

namespace Work

/-- The statement of `Work.fixed_bounds_unif`. -/
def FixedUnif : Prop :=
  ∀ (Cz : ℝ) (Δ C₀ : ℝ) (hΔ : sigmaStar < Δ) (hC₀ : 0 < C₀) (D : ℕ),
    ∃ C : ℝ, 0 < C ∧ ∃ m N₀ : ℕ, ∀ ζ : ℝ → ℝ, Cutoff ζ → CutoffBound Cz ζ → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ (P : Pars) (A : Finset (Fin N)) (entry : Fin N → ℝ) (γ : ℝ → Config N) (tf : ℝ),
      Data ζ P Δ C₀ D A entry γ tf → FixedBounds ζ P A γ tf (C * logScale N ^ m)

/-- The statement of `Work.signed_scalar_unif`. -/
def SignedUnif : Prop :=
  ∀ (Cz : ℝ) (Δ C₀ δ' : ℝ) (hΔ : sigmaStar < Δ) (hC₀ : 0 < C₀) (hδ : sigmaStar / 2 < δ') (D : ℕ),
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ ζ : ℝ → ℝ, Cutoff ζ → CutoffBound Cz ζ → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ (P : Pars) (A : Finset (Fin N)) (entry : Fin N → ℝ) (γ : ℝ → Config N) (tf : ℝ),
      Data ζ P Δ C₀ D A entry γ tf → ∀ (g : ℝ → Phase → ℝ) (J : Finset ℝ) (Cg : ℝ), Test tf g J →
        (∀ u ∈ Icc 0 tf, ∀ x v, Box N (2 * D) x v → ‖Hg g u x v‖ + P.U * ‖iteratedFDeriv ℝ 3 (fun v => g u (x, v)) v‖ ≤ Cg) →
        |Zv ζ P A entry γ tf g| ≤ (N : ℝ) ^ δ' * Cg * gain P N +
          C * (pairs (Sparse.members A entry) tf (fun u i l =>
              s P N ^ 2 * Sparse.mu (‖(γ u i).1 - (γ u l).1‖ / P.ε) * ‖DHg g u (γ u l).1 (γ u l).2‖) +
            ∑ t ∈ J, ∑ i ∈ Sparse.members A entry t, ∑ l ∈ (Sparse.members A entry t).filter (fun l => i < l),
              s P N ^ 2 * Sparse.mu (‖(γ t i).1 - (γ t l).1‖ / P.ε) * ‖jump g t (γ t l).1 (γ t l).2‖)

/-- The statement of `Work.signed_score_bumps_unif`. -/
def ScoreBumpsUnif : Prop :=
  ∀ (Cz : ℝ) (T pad Cf cf Δ C₀ δ' : ℝ) (hΔ : sigmaStar < Δ) (hC₀ : 0 < C₀) (hδ : sigmaStar / 2 < δ') (D : ℕ)
    (ψ : Pos → ℝ) (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hψ1 : ∀ x, ‖x‖ ≤ 5 → ψ x = 1) (hψ0 : ∀ x, 10 ≤ ‖x‖ → ψ x = 0) (hψr : ∀ x, 0 ≤ ψ x ∧ ψ x ≤ 1),
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ ζ : ℝ → ℝ, Cutoff ζ → CutoffBound Cz ζ → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ (P : Pars) (A : Finset (Fin N)) (entry : Fin N → ℝ) (γ : ℝ → Config N) (tf : ℝ),
      Data ζ P Δ C₀ D A entry γ tf → P.U ≤ 1 → P.Th * (P.ε / P.U) ≤ 1 →
        (∀ f : ℝ → Phase → ℝ, BaseData T pad Cf cf f → ∀ t₀ ∈ Icc 0 T, t₀ + tf < T + pad →
          |ZB ζ P A entry γ tf (fun u z => score f (t₀ + u) z)| ≤ C * (N : ℝ) ^ δ' * gain P N) ∧
        ∀ (n : ℕ) (c : Fin n → Phase) (t : Fin n → ℝ), (n : ℝ) ≤ P.k → (∀ α, t α ∈ Icc 0 tf) →
          ((∀ α α', α ≠ α' → 100 ≤ max (‖(c α).1 - (c α').1‖ / (P.Th * P.ε)) (‖(c α).2 - (c α').2‖ / P.U)) →
            |ZB ζ P A entry γ tf (fun u z => gradient (fun v => bumps ψ (P.Th * P.ε / 2) P.U c t True u (z.1, v)) z.2)| ≤ C * (N : ℝ) ^ δ' * gain P N / P.U ^ 2) ∧
          ∀ U', P.U ≤ U' → U' ≤ 1 → (∀ α α', α ≠ α' → 100 * U' ≤ ‖(c α).2 - (c α').2‖) →
            |ZB ζ P A entry γ tf (fun u z => gradient (fun v => bumps ψ 1 U' c t False u (z.1, v)) z.2)| ≤ C * (N : ℝ) ^ δ' * gain P N / U' ^ 2

end Work

end ChaosF
