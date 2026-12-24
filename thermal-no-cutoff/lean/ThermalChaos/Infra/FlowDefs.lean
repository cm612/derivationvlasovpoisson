module
public import ThermalChaos.Infra.GreenDefs
public import CoulombCutoff.Infra.Flow.Liouville
public import CoulombCutoff.Infra.Flow.Density

@[expose] public section
namespace ThermalChaos
open MeasureTheory Set
open scoped ENNReal

def survivalDomain (g : Geometry) (s : Sign) (N : ℕ) (t : ℝ) : Set (Config g N) :=
  {Z | survives g s t Z}

noncomputable def survivalImage (g : Geometry) (s : Sign) (N : ℕ) (t : ℝ) : Set (Config g N) :=
  liveFlow g s t '' survivalDomain g s N t

noncomputable def inverseLive (g : Geometry) (s : Sign) (N : ℕ) (t : ℝ)
    (Y : Config g N) : Config g N := by
  classical
  exact if h : Y ∈ survivalImage g s N t then Classical.choose h else Y

end ThermalChaos
