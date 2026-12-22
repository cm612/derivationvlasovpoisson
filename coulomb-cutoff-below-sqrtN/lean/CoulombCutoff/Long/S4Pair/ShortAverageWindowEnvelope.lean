module

public import CoulombCutoff.Long.S4Pair.ShortAverageStoppedTimes

/-! Measurable actual-tube envelopes for the retained block pairs. -/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory Set
open scoped ENNReal

/-- A contributing pair has a measurable moving-window majorant with the
integrated shell cost. It is the majorants, not the possibly nonmeasurable
costs, that are summed over fixed block pairs. -/
theorem shortAvg_medium_pair_envelope {c : AvgCtx} {X V : ℝ → Pos} (u : Pos)
    {a b J Cv r N m M A t₀ : ℝ} (hJ : 0 ≤ J) (hCv : 0 < Cv) (hr : 0 < r)
    (hN : 0 < N) (hm : 0 < m) (hm1 : m ≤ 1) (hu : 0 < ‖u‖) (hM : 0 ≤ M)
    (hMU : m*M ≤ ‖u‖) (hMR : m^2*M ≤ r) (hA : 0 ≤ A)
    (hX : ∀ s, HasDerivAt X (V s) s) (hv : ∀ s ∈ Icc 0 J, ‖V s-u‖ ≤ ‖u‖/2)
    (z z' : ℝ → Phase) (cost : ℝ → ℝ≥0∞)
    (hdom : ∀ t ∈ Icc a b, cost t ≤ ENNReal.ofReal A *
      ENNReal.ofReal (‖u‖/(N*m*r^2) + M/(N*r^2) + m*M/N*(1/r^2 + ‖u‖/r^3)) *
        ENNReal.ofReal (visitTimeR c (3*r) m (t₀+t) (z t) (z' t)))
    (htravel : ∀ t ∈ Icc a b, cost t ≠ 0 → ∀ s ∈ Ioc 0 m,
      ‖c.relPos (t₀+t) s (z t) (z' t)‖ ≤ 3*r → t+s ∈ Icc 0 J ∧ ‖X (t+s)‖ ≤ Cv*r) :
    ∃ major : ℝ → ℝ≥0∞, Measurable major ∧
      (∀ t ∈ Icc a b, cost t ≤ major t) ∧
      (∫⁻ t in Icc a b, major t) ≤ ENNReal.ofReal (A * (32*Cv/(N*r))) := by
  let E := {s : ℝ | s ∈ Icc 0 J ∧ ‖X s‖ ≤ Cv*r}
  let K := ‖u‖/(N*m*r^2) + M/(N*r^2) + m*M/N*(1/r^2 + ‖u‖/r^3)
  let window (t : ℝ) := ∫⁻ s in Icc 0 m, E.indicator (fun _ => (1 : ℝ≥0∞)) (t+s)
  have hc : Continuous X := continuous_iff_continuousAt.2 (fun t => (hX t).continuousAt)
  have hE : MeasurableSet E := measurableSet_Icc.inter (isClosed_le hc.norm continuous_const).measurableSet
  have hw : Measurable window := by
    apply Measurable.lintegral_prod_right
    exact (measurable_const.indicator hE).comp (measurable_fst.add measurable_snd)
  refine ⟨fun t => ENNReal.ofReal A * ENNReal.ofReal K * window t, measurable_const.mul hw, ?_, ?_⟩
  · intro t ht
    by_cases h : cost t = 0
    · rw [h]; exact zero_le
    · exact (hdom t ht).trans (mul_le_mul' le_rfl
        (shortAvg_visitTime_le_window hE (z t) (z' t) (htravel t ht h)))
  · simp only [window]
    rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top),
      mul_assoc, ENNReal.ofReal_mul hA]
    exact mul_le_mul' le_rfl (shortAvg_shell_lintegral_le u hJ hCv hr hN hm hm1 hu hM
      hMU hMR hX hv)

end CoulombCutoff

