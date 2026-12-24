module

public import ChaosF.Section6.PredDefs

@[expose] public section

namespace ChaosF.S6

open MeasureTheory Set

/-- Offsets inside a frozen class do not affect the reconstructed array,
apart from the distinguished pair. This uses the same choice functions on
both arrays and does not need injectivity of the matching. -/
theorem freeze_glue_congr {N n : ℕ} (M : Fin n → Fin N × Fin N) (ξ : Fin N → Pos)
    (C : Finset (Fin n)) (e : Fin n) (ω ω' : Fin n → Pos × Pos)
    (h : ∀ d, d = e ∨ d ∉ C → ω d = ω' d) :
    freeze M C e (glue M ξ ω) = freeze M C e (glue M ξ ω') := by
  classical
  funext l
  by_cases hf : ∃ d ∈ C.erase e, l = (M d).1 ∨ l = (M d).2
  · simp only [freeze,hf,ite_true]
  · simp only [freeze,hf,ite_false,glue]
    split_ifs with h₁ h₂
    · have hh : h₁.choose = e ∨ h₁.choose ∉ C := by
        by_contra! hh
        exact hf ⟨h₁.choose, Finset.mem_erase.mpr hh, Or.inl h₁.choose_spec⟩
      rw [h _ hh]
    · have hh : h₂.choose = e ∨ h₂.choose ∉ C := by
        by_contra! hh
        exact hf ⟨h₂.choose, Finset.mem_erase.mpr hh, Or.inr h₂.choose_spec⟩
      rw [h _ hh]
    · rfl

theorem measurable_clip : Measurable clip := by
  classical
  unfold clip
  exact measurable_id.piecewise (measurableSet_le continuous_norm.measurable measurable_const) measurable_const

theorem measurable_frozen_shift {N n : ℕ} (M : Fin n → Fin N × Fin N) (Z : Config N)
    (ξ : Fin N → Pos) (C : Finset (Fin n)) (e : Fin n) :
    Measurable (fun ω => shift Z (freeze M C e (glue M ξ ω))) := by
  classical
  apply Measurable.of_eval
  intro l
  have hg : Measurable (fun ω : Fin n → Pos × Pos => freeze M C e (glue M ξ ω) l) := by
    simp only [freeze,glue]
    split_ifs with hf h₁ h₂
    · exact measurable_const
    · exact measurable_clip.comp (measurable_fst.comp (measurable_pi_apply _))
    · exact measurable_clip.comp (measurable_snd.comp (measurable_pi_apply _))
    · exact measurable_const
  exact (measurable_const.sub ((measurable_const (a := scRf N)).smul hg)).prodMk measurable_const

end ChaosF.S6
