module

public import RieszChaos.ProofsB.Cut.DiscardFastRows

@[expose] public section
namespace RieszChaos.ProofsB

open MeasureTheory Set
open scoped ENNReal

set_option maxHeartbeats 650000 in
/-- The two full spatial cutoff kernels have row first moments with the
expected radius power whenever the phase symbol is bounded. -/
theorem cut_discard_cutoff_first (D : CutTrial) (N : ℕ) (s : ℝ) (hN : 1 ≤ N)
    (hs : s ∈ Icc 0 D.T) {W : Pos → ℝ≥0∞} (hW : Measurable W)
    (hd : ∀ z, ENNReal.ofReal (D.F N s z) ≤ W (velocity z))
    {R M C : ℝ} (hR : 0 < R) (hR₁ : 2*R ≤ 1) (hM : 0 ≤ M) (hC : 0 ≤ C)
    (hWint : (∫⁻ v : Pos, W v) ≤ ENNReal.ofReal C)
    (ha : Measurable (D.a N s)) (hMa : ∀ z w, ‖D.a N s z - D.a N s w‖ ≤ M) :
    let μ := vlasovMeasure (D.F N) s
    let d := (D.row.d : ℝ)
    let P := fun z w : Phase =>
      D.χ (‖position z - position w‖ / R) * symbolKernel D.α (D.a N) s z w
    let B := (M * (4 * Real.pi * (2:ℝ)^(1+d) / (1+d)) * C) * R^(1+d)
    Measurable (Function.uncurry P) ∧ Integrable (Function.uncurry P) (μ.prod μ) ∧
    (∫ p : Phase × Phase, |P p.1 p.2| ∂(μ.prod μ)) ≤ B ∧
    ∀ z, Integrable (P z) μ ∧ (∫ w, |P z w| ∂μ) ≤ B := by
  intro μ d P B
  have hd₀ : 0 ≤ d := by
    dsimp [d]
    rcases D.hrow with h | h <;> norm_num [h, scalesRowSubcritical, scalesRowCoulomb]
  have hB : 0 ≤ B := by unfold B; positivity
  let _ : IsProbabilityMeasure μ := D.prob N hN s (profileTimeInterval_subset hs)
  have hP : Measurable (Function.uncurry P) := cut_discard_kernel_meas D N s ha hR
  have hrow (z : Phase) : (∫⁻ w, ENNReal.ofReal |P z w| ∂μ) ≤ ENNReal.ofReal B := by
    exact cut_discard_bounded_row D N s hN hs hW hd hR hM hC hWint
      (P := P) (fun z w => cut_discard_cutoff_radial D N s z w hR hR₁ (hMa z w)) z
  obtain ⟨hI,hfirst⟩ := cut_discard_pair_of_row_lintegral (μ := μ) hP hB hrow
  refine ⟨hP,hI,hfirst,fun z => ?_⟩
  have hz : Measurable (fun w : Phase => (z,w)) := measurable_const.prodMk measurable_id
  have hPz := hP.comp hz
  exact cut_discard_row_abs_integrable (μ := μ) (K := P z) hPz hB (hrow z)

end RieszChaos.ProofsB
