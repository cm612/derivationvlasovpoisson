module

public import VPFPChaos.Tracking.H1.PowPointwise

/-!
# H1: local integrability from an `L^q` bound

An elementary local integrability lemma used by the general-exponent mollified energy proof.
-/

@[expose] public section

open CoulombCutoff MeasureTheory Filter Topology Metric Set Function VPFPChaos.Dynkin
open scoped NNReal ENNReal

namespace VPFPChaos.Tracking.H1

open VPFPChaos.Hierarchy VPFPChaos.Tracking.Interface

variable {k : ℕ}

open VPFPChaos.Hierarchy VPFPChaos.Tracking.Interface

variable {k : ℕ}

/-- An `L^q` bound (`q ≥ 1`) gives local integrability. -/
theorem trkH1_locallyIntegrable_of_lint {q : ℕ} (hq : 1 ≤ q) {f : (Fin k → Phase) → Pos}
    (hf : Measurable f) {C : ℝ} (hC : 0 ≤ C)
    (h : ∫⁻ y, (‖f y‖₊ : ℝ≥0∞) ^ (q : ℝ) ≤ ENNReal.ofReal C) :
    LocallyIntegrable f volume := by
  obtain ⟨hint, -⟩ := trkH1_integrable_pow_of_lint (q := q) hf hC h
  intro x
  refine ⟨Metric.closedBall x 1, closedBall_mem_nhds x one_pos, ?_⟩
  have hb : IntegrableOn (fun y => 1 + ‖f y‖ ^ q) (Metric.closedBall x 1) volume :=
    (integrableOn_const (measure_closedBall_lt_top (μ := volume) (x := x) (r := 1)).ne).add
      hint.integrableOn
  refine Integrable.mono' hb hf.aestronglyMeasurable (ae_of_all _ fun y => ?_)
  exact trkH1_le_one_add_pow q hq ‖f y‖ (norm_nonneg _)


end VPFPChaos.Tracking.H1
