module
public import ThermalChaos.Paths.Transfer.TimeIntegral
public import ThermalChaos.Stop.Maxwell
public import ThermalChaos.Stop.Moments

@[expose] public section
namespace ThermalChaos.PathsProofs
open ThermalChaos MeasureTheory Set
open scoped ENNReal

/-- Only the position-test part of the existing velocity_integration theorem. -/
theorem positionTransfer_of_velocity (g : Geometry) (hg : ValidGeometry g) (s : Sign)
    (β Cρ a : ℝ) (hβ : 0<β) (hCρ : 0<Cρ) (ha : 0<a) (ha' : a<1/16) :
    PositionTransfer g s β Cρ a := by
  obtain ⟨C,hC,hv⟩ := velocity_integration g hg s β Cρ hβ hCρ
  obtain ⟨N₀,hv'⟩ := hv a ha ha'
  exact ⟨C,hC,N₀,fun ρ hρ N hN0 hN M A hM hA t ht=>(hv' ρ hρ N hN0 hN M A hM hA t ht).1⟩

theorem forceTransferL2_of_l2_bound (g : Geometry) (hg : ValidGeometry g) (s : Sign)
    (β Cρ a : ℝ) (hβ : 0<β) (hCρ : 0<Cρ) (hrow : RowEstimate g β Cρ a) :
    ForceTransferL2 g s β Cρ a := l2_bound g hg s β Cρ a hβ hCρ hrow

end ThermalChaos.PathsProofs
