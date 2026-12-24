module

public import RepulsiveChaos.Restart.Shell.Taylor.ShellAssembly
public import RepulsiveChaos.Restart.Variation.VisitMeas
public import RepulsiveChaos.Likelihood.Outer.GradBounds

@[expose] public section
namespace RepulsiveChaos.VariationAssembly
open MeasureTheory Set
open scoped ENNReal

/-- (VB3) Joint measurability of the visit weight in the two marks (needed by VT1 (`omit_rows` wants `Measurable (uncurry U)`) and by VT6).
`shellVisit = const + r⁻¹ ∫_{Icc} (clamped integrand)(u, z, z')`; proof in `RepulsiveChaos.Restart.Variation.VisitMeas`. -/
theorem shell_visit_measurable (δ σ T pad Cdata cdata Csh : ℝ)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < δ/2) (hCsh : 0 < Csh) (ball : ℝ) :
    ∃ N₀ : ℕ, ∀ (N : ℕ) (f : ℝ → Phase → ℝ) (φ : ℝ → ℝ → Phase → Phase) (t : ℝ)
      (late : Bool) (sh : RestartShell), N₀ ≤ N →
      ShellSetting δ σ T pad Cdata cdata Csh N f φ t sh →
      Measurable (fun p : Phase × Phase => shellVisit δ N late sh.r ball φ t p.1 p.2) := by
  rcases le_or_gt pad 0 with hp | hp
  · exact ⟨0, fun N f φ t late sh _ hS => absurd hS.data.pad_pos (not_lt.2 hp)⟩
  obtain ⟨N₀, hN₀⟩ := outer_avgTau_eventually δ hδ' (pad / 2) (by linarith)
  refine ⟨N₀, fun N f φ t late sh hN hS => ?_⟩
  have hf := hS.data
  have hNpos : (1:ℝ) ≤ N := by exact_mod_cast (by have := hS.two_le; omega : 1 ≤ N)
  have hτN : avgTau δ N ≤ pad / 2 := hN₀ N hN
  have hRτ : radiusR δ N ≤ avgTau δ N := by
    unfold radiusR avgTau
    exact Real.rpow_le_rpow_of_exponent_le hNpos (by linarith)
  have hR0 : 0 ≤ radiusR δ N := by unfold radiusR; positivity
  have hS0 : 0 ≤ lagStart δ N late := by unfold lagStart; split_ifs <;> linarith
  have hLp : lagEnd δ N late ≤ pad / 2 := by
    unfold lagEnd; split_ifs
    · exact hτN
    · exact hRτ.trans hτN
  exact shellVisit_uncurry_measurable hS.flow.1 δ N late sh.r ball hf.T_pos hp
    hS.time.1 hS.time.2 hS0 hLp

end RepulsiveChaos.VariationAssembly
