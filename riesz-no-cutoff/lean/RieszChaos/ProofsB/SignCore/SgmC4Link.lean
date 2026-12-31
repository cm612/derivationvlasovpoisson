module

public import RieszChaos.ProofsB.SignCore.SgmA1
public import RieszChaos.ProofsB.SignCore.SgmM5
public import RieszChaos.ProofsB.SignCore.SgmC3Final
public import RieszChaos.ProofsB.SignCore.SgmC2Final

@[expose] public section
namespace RieszChaos.ProofsB
open Set Filter MeasureTheory Metric
open scoped ENNReal

/-- C3 with the indicator of the good set. -/
theorem sgmc_forest_ind (D : CutTrial) (he : sgm_envelope D) {r : ℕ} (hr : r ≤ 64) {η : ℝ}
    (hη : 0 < η) : ∃ κ₂ : ℝ, 0 < κ₂ ∧ ∀ κ ∈ Ioc 0 κ₂, ∀ m : ℕ, ∃ δ₁ : ℝ, 0 < δ₁ ∧
    ∃ K : ℝ, 0 ≤ K ∧ ∀ δ₀ ∈ Ioc 0 δ₁, ∀ᶠ N : ℕ in atTop, ∀ s ∈ Icc 0 D.T, ∀ n : ℕ, 0 < n →
      ∀ blocks : Fin r → SignBlock N, SignBlocksDisjoint blocks → SgmcMult D blocks →
      ∀ u : Fin r → ℝ, (∀ e, u e ∈ Icc 0 (signH D.row N)) →
        (∫⁻ Z, (sgmcSet D κ δ₀ blocks s).indicator (fun Z => ENNReal.ofReal
            (sgmcT blocks Z * sgmcV D n blocks s u Z * sgmcP D κ m blocks s Z))
              Z ∂productLaw (D.F N) s N) ≤
          ENNReal.ofReal (K * (N : ℝ) ^ η * (signRstar D.row N ^ (2 + (D.row.d : ℝ)) *
            (signBPrime D.row N / signH D.row N)) ^ r * signM D.row N ^ signTripleCount blocks) := by
  obtain ⟨κ₂, hκ₂, H⟩ := sgmc_forest D he hr hη
  refine ⟨κ₂, hκ₂, fun κ hκ m => ?_⟩
  obtain ⟨δ₁, hδ₁, K, hK, H⟩ := H κ hκ m
  refine ⟨δ₁, hδ₁, K, hK, fun δ₀ hδ₀ => ?_⟩
  filter_upwards [H δ₀ hδ₀, eventually_ge_atTop 1] with N H hN
  intro s hs n hn blocks hd hm u hu
  rw [lintegral_indicator (sgmm_sgmcSet D hN n hs blocks κ δ₀)]
  exact H s hs n hn blocks hd hm u hu

end RieszChaos.ProofsB
