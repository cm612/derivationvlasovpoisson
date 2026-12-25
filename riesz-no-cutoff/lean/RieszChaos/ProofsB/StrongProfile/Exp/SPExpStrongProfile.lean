module

public import RieszChaos.ProofsB.StrongProfile.Exp.SPExpJetStep
public import RieszChaos.ProofsB.StrongProfile.Exp.SPExpAssembly

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology ENNReal NNReal InnerProductSpace ContDiff
open RepulsiveChaos.ExampleSplit

namespace RieszChaos.I1

open RieszChaos

/-- The non-Gaussian fixed field yields a strong profile for `1 < α < 2`. -/
theorem spExp_exists_strongProfile (α : ℝ) (hα1 : 1 < α) (hα2 : α < 2) :
    ∃ (T : ℝ) (f : ℝ → Phase → ℝ), 0 < T ∧ StrongProfile α T f := by
  obtain ⟨E, hb, hl, hc, hfix, hself, hjet⟩ :=
    spExp_fixedField_spFieldJetAll α hα1 hα2
  apply spExp_exists_strongProfile_of_existsFieldHyp α hα1 hα2
  refine ⟨spExpTau α hα1 hα2, E, ?_⟩
  obtain ⟨hM0, hL0, hτpos, hτ1, hMτ, -⟩ := spExpConsts_spec α hα1 hα2
  exact {
    hτ0 := hτpos
    hτ1 := hτ1
    hM := ⟨spExpM α hα1 hα2, hb, hMτ⟩
    hLip := ⟨spExpL α hα1 hα2, hL0, hl⟩
    hEjet := hjet
    hfixed := hself }

end RieszChaos.I1
