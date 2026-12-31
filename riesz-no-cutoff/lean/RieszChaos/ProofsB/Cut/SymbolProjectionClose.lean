module

public import RieszChaos.ProofsB.Cut.SymbolWindowJet
public import RieszChaos.ProofsB.Cut.SymbolFlow

@[expose] public section
namespace RieszChaos.ProofsB

/-- No uniform logarithmic derivative assumption is required in the
one-mark correction to the triangular prediction. -/
theorem cut_symbol_window_estimate {α T : ℝ} {f : ℝ → Phase → ℝ} (hα : IsRieszExponent α)
    (hf : BaseProfile α T f) (hp : UniformPolynomialLogDerivativeBounds T f)
    {a : ℝ → Phase → Pos} (ha : UniformPolynomialSymbolBounds T a)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {Φ : ℝ → ℝ → Phase → Phase}
    (hΦ : IsVlasovFrame α T f Φ) :
    cut_symbol_window_jets α T χ f a Φ := by
  obtain ⟨hc,C,hC,H⟩ := cut_symbol_flow_jets hα hf hp hΦ
  exact cut_symbol_window_of_position hf ha hχ hΦ hc hC
    (fun s hs u hu k hk hkn x v => (H s hs u hu k hk hkn x v).2)

end RieszChaos.ProofsB
