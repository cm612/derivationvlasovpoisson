module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import Mathlib.Topology.Order.IsLUB
public import Mathlib.Topology.Bases
public import Mathlib.Topology.Instances.ENNReal.Lemmas

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false

@[expose] public section

open MeasureTheory Set Filter Topology

namespace RieszChaos.ProofsB

/-! ## Task (4): measurability of terminal suprema over a compact time window

A supremum over `t ∈ [s, T]` of `|E x t|`, where each `t ↦ E x t` is continuous
on `[s, T]` and each slice `x ↦ E x t` is measurable, is measurable in `x`: the
supremum over the window equals the supremum over a fixed countable dense subset
of the window. -/

/-- The supremum over a compact time window of a continuous `ℝ≥0∞`-valued function
equals the supremum over any dense subset of the window. -/
lemma ecq_sSup_window_eq_dense (s T : ℝ) (F : ℝ → ENNReal)
    (hF : ContinuousOn F (Icc s T)) (S : Set (Icc s T)) (hS : Dense S) :
    sSup (range fun t : Icc s T => F t) = ⨆ d : S, F (d : ℝ) := by
  have hG : Continuous (fun t : Icc s T => F t) :=
    continuousOn_iff_continuous_domRestrict.1 hF
  exact (hS.ciSup' hG).symm

/-- Measurability in `x` of the window supremum `sup_{t ∈ [s,T]} ofReal |E x t|`
when `t ↦ E x t` is continuous on `[s,T]` and each slice is measurable. -/
theorem ecq_sSup_window_measurable {X : Type*} [MeasurableSpace X]
    (s T : ℝ) (E : X → ℝ → ℝ)
    (hcont : ∀ x, ContinuousOn (fun t => E x t) (Icc s T))
    (hmeas : ∀ t ∈ Icc s T, Measurable (fun x => E x t)) :
    Measurable (fun x => sSup (range fun t : Icc s T => ENNReal.ofReal |E x t|)) := by
  obtain ⟨S, hSc, hSd⟩ := TopologicalSpace.exists_countable_dense (Icc s T)
  have : Countable S := hSc.to_subtype
  have key : ∀ x, sSup (range fun t : Icc s T => ENNReal.ofReal |E x t|) =
      ⨆ d : S, ENNReal.ofReal |E x (d : ℝ)| := by
    intro x
    exact ecq_sSup_window_eq_dense s T (fun t => ENNReal.ofReal |E x t|)
      (ENNReal.continuous_ofReal.comp_continuousOn
        (continuous_abs.comp_continuousOn (hcont x))) S hSd
  have hm : ∀ d : S, Measurable (fun x => ENNReal.ofReal |E x (d : ℝ)|) := fun d =>
    ENNReal.continuous_ofReal.measurable.comp (continuous_abs.measurable.comp (hmeas (d.1 : ℝ) d.1.2))
  simp only [key]
  exact Measurable.iSup hm

end RieszChaos.ProofsB
