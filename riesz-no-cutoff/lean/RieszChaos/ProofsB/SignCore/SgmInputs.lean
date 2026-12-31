module

public import RieszChaos.ProofsB.SignCore.SgmDefs

@[expose] public section
namespace RieszChaos.ProofsB
open Set Filter MeasureTheory Metric
open scoped ENNReal

/-! ## Analytic inputs (I1–I4) for a trial `D` -/

/-- I1. The neighbourhood of the strict good set lies in the good set on which the
integrals over forests are known, and the contracted edges are small there. -/
def sgm_nbhd (D : CutTrial) : Prop :=
  ∀ r ≤ 64, ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ κ ∈ Ioc 0 κ₀, ∀ δ₁ : ℝ, 0 < δ₁ →
    ∃ δ₂ : ℝ, 0 < δ₂ ∧ ∀ δ ∈ Ioc 0 δ₂, ∃ N₀ : ℕ,
    ∀ (p : SgmPar D r N₀), ∀ x ∈ sgmU δ δ₁ p,
      sgmZ p x ∈ cut_tri_good_marks D p.s p.N δ₁ ∧
      SgwEdge (sgmW₀ κ p x) ((p.N : ℝ) ^ (-κ))

/-- I2. The endpoint map and the density. -/
def sgm_data (D : CutTrial) : Prop :=
  ∀ r ≤ 64, ∀ M : ℕ, ∀ᶠ n : ℕ in atTop, ∃ m₀ : ℕ, ∀ m ≥ m₀, ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ κ ∈ Ioc 0 κ₀,
    ∃ δ₁ : ℝ, 0 < δ₁ ∧ ∀ δ₀ ∈ Ioc 0 δ₁, ∃ δ₂ : ℝ, 0 < δ₂ ∧ ∀ δ ∈ Ioc 0 δ₂, ∃ N₀ : ℕ,
      (∀ p : SgmPar D r N₀, ContDiffOn ℝ (⊤ : ℕ∞) (sgmY n p) (sgmU δ δ₀ p)) ∧
      SgqData M (sgmU (D := D) (r := r) (N₀ := N₀) δ δ₀) (sgmW κ m) (sgmBeta κ) (sgmA n) sgmL

/-- I3. The symbol differences, divided by the margin. -/
def sgm_factor (D : CutTrial) : Prop :=
  ∀ r ≤ 64, ∀ M : ℕ, ∀ᶠ n : ℕ in atTop, ∃ m₀ : ℕ, ∀ m ≥ m₀, ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ κ ∈ Ioc 0 κ₀,
    ∃ δ₁ : ℝ, 0 < δ₁ ∧ ∀ δ₀ ∈ Ioc 0 δ₁, ∃ δ₂ : ℝ, 0 < δ₂ ∧ ∀ δ ∈ Ioc 0 δ₂, ∃ N₀ : ℕ,
      ∀ a : Fin r → Fin 3, SgqFactor M (sgmU (D := D) (r := r) (N₀ := N₀) δ δ₀) (sgmW κ m) (sgmBeta κ)
        (fun e p x => ((p.N : ℝ) ^ κ)⁻¹ * sgmSym n a e p x)

/-- I4. Outside the strict good set everything is negligible. -/
def sgm_bad (D : CutTrial) : Prop :=
  ∀ r ≤ 64, ∀ᶠ n : ℕ in atTop, ∀ δ₀ : ℝ, 0 < δ₀ → ∀ A : ℝ, 0 < A → ∃ N₀ : ℕ,
    ∀ p : SgmPar D r N₀, (∀ e, (p.blocks e).valid) →
      (∀ e z w, |(p.blocks e).multiplier z w| ≤ if (p.blocks e).isTriple
        then switchS D.row p.N z w else 1) →
      Integrable (fun Z => ∏ e, cut_block_value D n (p.blocks e) p.s (p.u e) Z)
        (productLaw (D.F p.N) p.s p.N) ∧
      (∫ Z in (sgmGood D p.N p.s δ₀)ᶜ, |∏ e, cut_block_value D n (p.blocks e) p.s (p.u e) Z|
        ∂productLaw (D.F p.N) p.s p.N) ≤ (p.N : ℝ) ^ (-A) ∧
      (productLaw (D.F p.N) p.s p.N) (sgmGood D p.N p.s δ₀)ᶜ ≤ ENNReal.ofReal ((p.N : ℝ) ^ (-A))

/-- The product envelope of the law. -/
def sgm_envelope (D : CutTrial) : Prop :=
  ∃ (ν : Measure Pos) (c : ℝ≥0∞), IsFiniteMeasure ν ∧ c ≠ ⊤ ∧ ν ≤ c • (volume : Measure Pos) ∧
    ∀ N : ℕ, 1 ≤ N → ∀ s ∈ Icc 0 D.T, vlasovMeasure (D.F N) s ≤ volume.prod ν

end RieszChaos.ProofsB
