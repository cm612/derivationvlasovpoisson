module

public import RepulsiveChaos.Restart.Shell.Taylor.MeanZero
public import RepulsiveChaos.Restart.Shell.Taylor.GradMeas
public import RepulsiveChaos.Restart.Shell.Taylor.GramBounds

/-! GG5: assembly of the shell gradient Gram bounds from GG1 (measurability), GG3 (mean zero)
and GG4 (sup, row and Gram bounds). -/

@[expose] public section
namespace RepulsiveChaos
open MeasureTheory Set Filter Topology

/-- (GG5) Assembly of `shell_gradient_gram` (GG1, GG3, GG4). -/
theorem shell_gradient_gram_assembly (δ σ T pad Cdata cdata Csh : ℝ)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < δ/2) (hCsh : 0 < Csh) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ,
    ∀ f : ℝ → Phase → ℝ, RepulsiveData T pad Cdata cdata f →
    ∀ φ : ℝ → ℝ → Phase → Phase, TransportsReference T pad f φ →
    ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ t ∈ Icc 0 T, ∀ late : Bool,
    ∀ sh : RestartShell, sh.Valid δ σ N Csh →
      let g := shellGradient δ N late sh f φ t
      let μ := markLaw f t
      Measurable (Function.uncurry g) ∧
      (∀ z, Integrable (g z) μ ∧ (∫ z', g z z' ∂μ) = 0) ∧
      (∀ z z', ‖g z z'‖ ≤ C*shellU δ N sh.r/shellEll δ N late sh.r) ∧
      (∀ z, Integrable (fun z' => ‖g z' z‖) μ ∧
        (N:ℝ)*((∫ z', ‖g z z'‖ ∂μ)+(∫ z', ‖g z' z‖ ∂μ)) ≤
          C*(lagEnd δ N late)^2) ∧
      (∀ z z', gradGram N μ g z z' ≤ C*coreM δ N*(lagEnd δ N late)^3) ∧
      ∀ z, Integrable (gradGram N μ g z) μ ∧
        (N:ℝ)*(∫ z', gradGram N μ g z z' ∂μ) ≤ C*(lagEnd δ N late)^4 := by
  rcases le_or_gt pad 0 with hp | hp
  · exact ⟨1, one_pos, 0, fun f hf => absurd hf.pad_pos (not_lt.2 hp)⟩
  obtain ⟨C, hC, N₀, hN₀⟩ := shell_gradient_gram_bounds δ σ T pad Cdata cdata Csh hδ hδ' hσ hσ' hCsh
  obtain ⟨N₁, hN₁⟩ := shellGradient_mean_zero δ σ T pad Cdata cdata Csh hδ hδ' hσ hσ' hCsh
  obtain ⟨N₃, hN₃⟩ := shellGradient_measurable δ σ T pad Cdata cdata Csh hδ hδ' hσ hσ' hCsh
  refine ⟨C, hC, max N₀ (max N₁ N₃), ?_⟩
  intro f hf φ hφ N hN h2 t ht late sh hsh
  have hS : ShellSetting δ σ T pad Cdata cdata Csh N f φ t sh := ⟨h2, hf, hφ, ht, hsh⟩
  have hN0 : N₀ ≤ N := le_trans (le_max_left _ _) hN
  have hN1 : N₁ ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN
  have hN3 : N₃ ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN
  intro g μ
  have hG := hN₀ N f φ t late sh hN0 hS
  exact ⟨hN₃ N f φ t late sh hN3 hS, fun z => hN₁ N f φ t late sh hN1 hS z,
    hG.1, fun z => ⟨(hG.2.1 z).2.1, (hG.2.1 z).2.2⟩, hG.2.2.1, hG.2.2.2⟩

end RepulsiveChaos
