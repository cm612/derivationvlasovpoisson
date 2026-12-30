module

public import RieszChaos.ProofsB.Cut.TreeIncidentExpansion

@[expose] public section

namespace RieszChaos.ProofsB

open Finset MeasureTheory
open scoped ENNReal

/-- The positive incident expansion only requires measurable block
impulses. Each assignment is ready for a retained-forest lintegral bound. -/
theorem cut_tree_incident_lintegral {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} {ι : Type*}
    [Fintype ι] (μ : Measure Ω) (p : ι → Ω → ℝ) (B : ι → Finset (Fin N)) (r : ℕ)
    (hp : ∀ e, Measurable (p e)) :
    (∫⁻ x, ENNReal.ofReal (cut_J (fun e => p e x) B univ ^ r) ∂μ) =
      ∑ a : Fin r → (Fin N × ι × ι),
        ∫⁻ x, ∏ t, ENNReal.ofReal (cut_tree_incident_slot (fun e => p e x) B (a t)) ∂μ := by
  classical
  have hnn (x : Ω) (a : Fin N × ι × ι) :
      0 ≤ cut_tree_incident_slot (fun e => p e x) B a := by
    unfold cut_tree_incident_slot
    split <;> split <;> positivity
  have hm (a : Fin N × ι × ι) :
      Measurable (fun x => ENNReal.ofReal (cut_tree_incident_slot (fun e => p e x) B a)) := by
    unfold cut_tree_incident_slot
    split <;> split <;> first | exact (hp _).abs.mul (hp _).abs | fun_prop
  simp_rw [cut_tree_incident_expansion]
  have he (x : Ω) :
      ENNReal.ofReal (∑ a : Fin r → (Fin N × ι × ι),
          ∏ t, cut_tree_incident_slot (fun e => p e x) B (a t)) =
        ∑ a : Fin r → (Fin N × ι × ι),
          ∏ t, ENNReal.ofReal (cut_tree_incident_slot (fun e => p e x) B (a t)) := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun a _ => Finset.prod_nonneg fun t _ => hnn x (a t))]
    exact Finset.sum_congr rfl fun a _ => ENNReal.ofReal_prod_of_nonneg (fun t _ => hnn x (a t))
  simp_rw [he]
  exact lintegral_finsetSum _ fun a _ =>
    (Finset.measurable_fun_prod _ fun t _ => hm (a t))

end RieszChaos.ProofsB
