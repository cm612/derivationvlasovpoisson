module

public import RieszChaos.Setting.Measures
public import Mathlib.Probability.StrongLaw
public import Mathlib.Probability.Independence.InfinitePi

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology BigOperators ProbabilityTheory

namespace RieszChaos.ProofsB

/-- Empirical averages of an integrable centered observable converge to zero
in probability under the finite product laws. -/
theorem varSup_process_lln {μ : Measure Phase} [IsProbabilityMeasure μ]
    {a : Phase → ℝ} (ha : Measurable a) (hi : Integrable a μ)
    (hz : (∫ x, a x ∂μ) = 0) {ε : ℝ} (he : 0 < ε) :
    Tendsto (fun n : ℕ => productMeasure μ n
      {z : Config n | ε < |(n : ℝ)⁻¹ * ∑ i, a (z i)|}) atTop (𝓝 0) := by
  let P := Measure.infinitePi (fun _ : ℕ => μ)
  let _ : IsProbabilityMeasure P := inferInstanceAs
    (IsProbabilityMeasure (Measure.infinitePi (fun _ : ℕ => μ)))
  let X (i : ℕ) (z : ℕ → Phase) := a (z i)
  have heval (i : ℕ) : MeasurePreserving (fun z : ℕ → Phase => z i) P μ :=
    measurePreserving_eval_infinitePi _ i
  have hm (i : ℕ) : Measurable (X i) := ha.comp (measurable_pi_apply i)
  have hmap (i : ℕ) : P.map (X i) = μ.map a := by
    change P.map (a ∘ (fun z : ℕ → Phase => z i)) = _
    rw [← Measure.map_map ha (heval i).measurable, (heval i).map_eq]
  have hident (i : ℕ) : IdentDistrib (X i) (X 0) P P :=
    ⟨(hm i).aemeasurable, (hm 0).aemeasurable, (hmap i).trans (hmap 0).symm⟩
  have hindep : iIndepFun X P := iIndepFun_infinitePi (fun _ => ha)
  have hmean : (∫ z, X 0 z ∂P) = 0 := by
    rw [← hz, ← (heval 0).map_eq, integral_map (heval 0).measurable.aemeasurable]
    exact ha.aestronglyMeasurable
  let V (n : ℕ) (z : ℕ → Phase) := (∑ i ∈ Finset.range n, X i z) / (n : ℝ)
  have hVm (n : ℕ) : Measurable (V n) :=
    (Finset.measurable_sum _ (fun i _ => hm i)).div measurable_const
  have hi₀ : Integrable a (P.map (fun z : ℕ → Phase => z 0)) := (heval 0).map_eq.symm ▸ hi
  have hLLN := strong_law_ae_real X (hi₀.comp_measurable (heval 0).measurable)
    (fun _ _ hij => hindep.indepFun hij) hident
  rw [hmean] at hLLN
  have hpr := tendstoInMeasure_of_tendsto_ae (fun n => (hVm n).aestronglyMeasurable) hLLN
  have htail : Tendsto (fun n => P {z | ε ≤ |V n z|}) atTop (𝓝 0) := by
    have hnorm := tendstoInMeasure_iff_norm.mp hpr ε he
    simpa only [sub_zero, Real.norm_eq_abs] using hnorm
  let U (n : ℕ) (z : Config n) := (n : ℝ)⁻¹ * ∑ i, a (z i)
  have hU (n : ℕ) : Measurable (U n) :=
    measurable_const.mul (Finset.measurable_sum _ fun i _ => ha.comp (measurable_pi_apply i))
  have hprefix (n : ℕ) : MeasurePreserving (fun z : ℕ → Phase => fun i : Fin n => z i) P
      (productMeasure μ n) := by
    let I := Finset.range n
    let e : Fin n ≃ I :=
      ⟨fun i => ⟨i, Finset.mem_range.mpr i.isLt⟩,
        fun i => ⟨i, Finset.mem_range.mp i.property⟩,
        fun _ => rfl, fun _ => rfl⟩
    have hr : MeasurePreserving I.restrict P (Measure.pi (fun _ : I => μ)) :=
      ⟨Finset.measurable_restrict I, Measure.infinitePi_map_restrict _⟩
    exact (measurePreserving_piCongrLeft (fun _ : Fin n => μ) e.symm).comp hr
  have hle (n : ℕ) : productMeasure μ n {z | ε < |U n z|} ≤ P {z | ε ≤ |V n z|} := by
    let A := {z | ε < |U n z|}
    have hA : MeasurableSet A := measurableSet_lt measurable_const (continuous_abs.measurable.comp (hU n))
    change productMeasure μ n A ≤ _
    rw [← (hprefix n).map_eq, Measure.map_apply (hprefix n).measurable hA]
    apply measure_mono
    intro z hz'
    have heq : U n (fun i : Fin n => z i) = V n z := by
      dsimp only [U, V, X]
      rw [div_eq_inv_mul]
      exact congrArg (fun w : ℝ => (n : ℝ)⁻¹ * w)
        (Fin.sum_univ_eq_sum_range (fun i : ℕ => a (z i)) n)
    change ε < |U n (fun i : Fin n => z i)| at hz'
    rw [heq] at hz'
    exact hz'.le
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htail
    (fun _ => bot_le) hle

end RieszChaos.ProofsB
