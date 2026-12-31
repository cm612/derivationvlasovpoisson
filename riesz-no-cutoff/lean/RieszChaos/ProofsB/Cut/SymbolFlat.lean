module

public import RieszChaos.ProofsB.Cut.SymbolFlatBound
public import RieszChaos.Variants.ZeroDensityDefs

@[expose] public section
namespace RieszChaos.ProofsB

/-- The polynomial log assumption on the density suffices for the flat
characteristic estimates, independently of the observable. -/
theorem cut_symbol_flat {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hf : BaseProfile α T f) (hp : UniformPolynomialLogDerivativeBounds T f) :
    FlatProfile α T f := by
  refine ⟨hf.hT,fun t ht z => (hf.positive t ht z).le, hf.classical, hf.schwartz,
    hf.initial_mass_one, ?_⟩
  intro n _ l hl
  obtain ⟨A,hA,H⟩ := cut_symbol_fractional_jet hf hp n hl.1
  exact ⟨A,hA,H 0 ⟨le_rfl,by linarith [hf.hT]⟩⟩

end RieszChaos.ProofsB
