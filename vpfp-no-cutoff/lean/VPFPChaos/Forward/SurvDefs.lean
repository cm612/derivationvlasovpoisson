module

public import VPFPChaos.Forward.SmallOff

/-! The surviving one-time law and cell representative, as in ENDGAME E7. -/

@[expose] public section

namespace VPFPChaos

open CoulombCutoff MeasureTheory
open scoped NNReal ENNReal

/-- Wrapped configuration representative (the Endgame E7 definition). -/
noncomputable def wrapConfig (G : Geometry) {N : ℕ} (z : Config N) : Config N :=
  fun i => (G.wrap (z i).1,(z i).2)

/-- The surviving one-time law, exactly as in the E7 blueprint. -/
noncomputable def survLaw (I : Interaction) {N : ℕ} (μ : Measure (Config N))
    (W : Measure C(ℝ≥0, Pos)) (t : ℝ≥0) : Measure (Config N) :=
  ((μ.prod (Measure.pi fun _ : Fin N => W)).restrict
    {q | (t : ℝ≥0∞) < lifetime I q.2 q.1}).map
      (fun q => wrapConfig I.geom (solAt I q.2 q.1 t))

end VPFPChaos
