module

public import RieszChaos.ProofsB.MaxwellLayer.MxrC

/-! # The density of a Maxwell profile has rapid decay (`mxr_density`)

The density `f_t = f_0 ∘ φ_{0,t}` has the jets of `MxrC` with the bounded weight, and its rapid decay
is the Schwartz bound of the profile itself. -/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology InnerProductSpace ENNReal ContDiff

namespace RieszChaos

namespace ProofsB.Mxw

/-- The density of a Maxwell profile is smooth with rapidly decaying phase derivatives, jointly
continuous in time and phase (`mxr_density`). -/
theorem mxr_density : MxrDensity := by
  intro β T ρ₀ f h
  obtain ⟨φ, hφchar, hφflow, hJ⟩ := mxr_flow_jet h
  have hdens : ∀ t ∈ profileTimeInterval T, ∀ z : Phase, f t z = f 0 (φ 0 t z) :=
    fun t ht z => zfl_density_flow mxt_isRieszExponent_two (mxr_flat h) hφchar hφflow ht z
  have h0 : (0 : ℝ) ∈ profileTimeInterval T := ⟨le_rfl, by linarith [h.hT]⟩
  have hsm : ContDiff ℝ (⊤ : ℕ∞) (f 0) := h.schwartz.contDiff 0 h0
  have per : ∀ j : ℕ, ∃ (k : ℕ) (K : ℝ), 0 ≤ K ∧ ∀ z : Phase,
      ‖iteratedFDeriv ℝ j (f 0) z‖ ≤ K * japaneseBracket z ^ k := by
    intro j
    obtain ⟨C, hC, hB⟩ := h.schwartz.bound j 0
    exact ⟨0, C, hC, fun z => by simpa using hB 0 h0 z⟩
  obtain ⟨h1, h2, -⟩ := mxr_flow_fields h.hT
    (Ψ := fun (t : ↥(profileTimeInterval T)) (z : Phase) => φ 0 t.1 z) hJ hsm
    (mxr_all_orders per) (G := f) (fun t => funext fun z => hdens t.1 t.2 z)
  refine { smooth := h1, cont := h2, bound := fun n k => ?_ }
  obtain ⟨C, hC, hB⟩ := h.schwartz.bound n k
  exact ⟨C, hC, fun s hs z => by simpa using hB s hs z⟩

end ProofsB.Mxw

end RieszChaos
