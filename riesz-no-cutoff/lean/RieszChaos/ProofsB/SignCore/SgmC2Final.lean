module

public import RieszChaos.ProofsB.SignCore.SgmC2Pack
public import RieszChaos.ProofsB.SignCore.SgmC2Dom

/-! C2: the integral in the varied marks, derived from C2.1 and C2.6. -/

@[expose] public section
namespace RieszChaos.ProofsB
open Set Filter MeasureTheory Metric
open scoped ENNReal

/-- C2. The integral in the varied marks, for fixed frozen marks. -/
theorem sgmc_local (D : CutTrial) (h1 : sgm_nbhd D) (h2 : sgm_data D) (h3 : sgm_factor D)
    {r : ℕ} (hr : r ≤ 64) : ∀ᶠ n : ℕ in atTop, ∃ m : ℕ, ∀ κ₁ : ℝ, 0 < κ₁ → ∃ κ ∈ Ioc 0 κ₁,
    ∀ δ₁ : ℝ, 0 < δ₁ → ∃ δ₀ ∈ Ioc 0 δ₁, ∃ C : ℝ, 0 ≤ C ∧ ∃ N₀ : ℕ, ∀ p : SgmPar D r N₀,
      SgmcMult D p.blocks →
      ‖∫ x, sgmcX D n p.blocks p.s p.u (sgmZ p x) * Real.exp (sgmL p x)‖ₑ ≤
        ∫⁻ x, (sgmcMain D κ δ₀ C m n p.blocks p.s p.u (sgmZ p x) +
            sgmcRest D δ₀ C n p.blocks p.s p.u (sgmZ p x)) *
          ENNReal.ofReal (Real.exp (sgmL p x)) := by
  filter_upwards [sgmc2_pack D h1 h2 h3 hr] with n hn
  obtain ⟨m, hm⟩ := hn
  refine ⟨m, fun κ₁ hκ₁ => ?_⟩
  obtain ⟨κ, hκ, hk⟩ := hm κ₁ hκ₁
  refine ⟨κ, hκ, fun δ₁ hδ₁ => ?_⟩
  obtain ⟨δ₀, hδ₀, δ, N₀, P⟩ := hk δ₁ hδ₁
  obtain ⟨C, hC0, hdom⟩ := sgmc2_dominate P
  exact ⟨δ₀, hδ₀, C, hC0, N₀, hdom⟩

end RieszChaos.ProofsB
