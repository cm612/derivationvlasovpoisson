module

public import RieszChaos.ProofsB.SignCore.SgmCDefs

@[expose] public section
namespace RieszChaos.ProofsB
open Set Filter MeasureTheory Metric
open scoped ENNReal

/-- All the analytic inputs at fixed values of the constants. -/
structure SgmcPack (D : CutTrial) (r n m : ℕ) (κ δ δ₀ : ℝ) (N₀ : ℕ) : Prop where
  pos : 0 < κ ∧ 0 < δ ∧ 0 < δ₀
  near : ∀ p : SgmPar D r N₀, ∀ x ∈ sgmU δ δ₀ p, sgmZ p x ∈ cut_tri_good_marks D p.s p.N δ₀ ∧
    ∀ e, 0 ≤ sgmW₀ κ p x e ∧ sgmW₀ κ p x e ≤ 1
  weight : SgqWeight (sgmU (D := D) (r := r) (N₀ := N₀) δ δ₀) (sgmW κ m)
  le_one : ∀ p : SgmPar D r N₀, ∀ x ∈ sgmU δ δ₀ p, ∀ E, sgmW κ m p E x ≤ 1
  smooth : ∀ p : SgmPar D r N₀, ContDiffOn ℝ (⊤ : ℕ∞) (sgmY n p) (sgmU δ δ₀ p)
  data : SgqData (r + 2) (sgmU (D := D) (r := r) (N₀ := N₀) δ δ₀) (sgmW κ m) (sgmBeta κ)
    (sgmA n) sgmL
  factor : ∀ a : Fin r → Fin 3, SgqFactor (r + 2) (sgmU (D := D) (r := r) (N₀ := N₀) δ δ₀)
    (sgmW κ m) (sgmBeta κ) (fun e p x => ((p.N : ℝ) ^ κ)⁻¹ * sgmSym n a e p x)

/-- The open set on which the cut-off is one. -/
noncomputable def sgmO {D : CutTrial} {r N₀ : ℕ} (δ δ₀ : ℝ) (p : SgmPar D r N₀) : Set (SgmX r) :=
  thickening (δ / 4) (sgmGset δ₀ p)

end RieszChaos.ProofsB
