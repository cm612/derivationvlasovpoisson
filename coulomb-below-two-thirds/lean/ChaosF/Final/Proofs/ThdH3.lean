module

public import ChaosF.Final.Proofs.ThdG2
public import ChaosF.Final.Proofs.ThdH2

/-! # Part G, step H3: `thd_logLipX'` with the flow and the field discharged (`thd_logLipX_of`)

`thd_logLipX'` (ThdG2) takes three hypotheses: the reference flow (`hflow`), the Lipschitz bound of the field in the
position (`hEL`), and the Lipschitz bound of `dtPot` (`hD`).  Here `hflow` is `thd_fl_referenceFlow_thermal` (H2) and
`hEL` is `thd_fl_hEL` (H1), both for thermal data with the same constant `C`.  Only `hD` (`dtPot` Lipschitz in `x`,
the other writer's `thd_dtPot_lip`) remains a hypothesis. -/

@[expose] public section

namespace ChaosF.Thd

open MeasureTheory Set Filter Topology

/-- **(3)** The log-density of thermal data is `C1`-Lipschitz in the position, uniformly in `v` and `t` in `[0,T]`;
the reference flow and the field bound are proved, only `hD` is assumed. -/
theorem thd_logLipX_of (γ T pad C c K2 : ℝ) (hK2 : 0 ≤ K2)
    (hD : ∀ f : ℝ → Phase → ℝ, ThermalData γ T pad C c f →
      ∀ r ∈ paddedWindow T pad, ∀ x x' : Pos, |dtPot f r x - dtPot f r x'| ≤ K2 * ‖x - x'‖) :
    ∃ C1 : ℝ, 0 < C1 ∧ ∀ f : ℝ → Phase → ℝ, ThermalData γ T pad C c f → LogLipX T C1 f :=
  thd_logLipX' γ T pad C c K2 hK2 (fun _ hf => thd_fl_referenceFlow_thermal hf)
    (fun f hf => thd_fl_hEL (FlowData.of_thermal (f := f) hf)) hD

end ChaosF.Thd
