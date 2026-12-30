module

public import RieszChaos.ProofsB.M3.Advected
public import RieszChaos.ProofsB.M3.FlowShell

@[expose] public section
namespace RieszChaos.ProofsB
open Set

/-- The master velocity bound holds on the entire unit time window. -/
theorem mthree_velocity_bound_actual {α T : ℝ} {f : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} {χ : ℝ → ℝ}
    (hα : IsRieszExponent α) (hf : StrongProfile α T f)
    (hΦ : IsVlasovFrame α T f Φ) (hχ : SmoothCutoff χ) :
    ∃ C : ℝ, 0 ≤ C ∧ mthree_velocity_bound α T f Φ χ C := by
  obtain ⟨C,hC,h⟩ := mthree_flow_shell_jets hα hf hΦ hχ
  refine ⟨C,hC,?_⟩
  intro r hr s hs u hu x y
  have ht : s+u ∈ profileTimeInterval T := ⟨add_nonneg hs.1 hu.1, add_le_add hs.2 hu.2⟩
  simp only [mthree_advected, micClamp_of_mem ht]
  exact h r hr s hs u hu x y

end RieszChaos.ProofsB
