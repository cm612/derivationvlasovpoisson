module

public import RieszChaos.ProofsB.M3.MarkRows
public import RieszChaos.ProofsB.M3.MarkOuter
public import RieszChaos.ProofsB.M3.VelocityPrimitive
public import RieszChaos.ProofsB.M3.SpatialActual
public import RieszChaos.ProofsB.M3.SpatialLift
public import RieszChaos.ProofsB.M3.IntegralDrift
public import RieszChaos.ProofsB.M3.DriftLift

@[expose] public section
namespace RieszChaos.ProofsB
open Set

/-- All six M3 rows for the shell primitive of the given Vlasov frame. -/
theorem mthree_residual_data {K : Set ℝ} {sc : ℝ → MidScales} (hsc : ShellMidScaleData K sc)
    {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase} {χ : ℝ → ℝ}
    (hα : IsRieszExponent α) (hα2 : α ≤ 2) (hd : ∀ z ∈ K, (sc z).d ≤ 2 - α)
    (hf : StrongProfile α T f) (hΦ : IsVlasovFrame α T f Φ) (hχ : SmoothCutoff χ) :
    MidResidualM3Data (K := K) sc α T f Φ χ := by
  have hb := hf.toBaseProfile
  have hp := mthree_primitive_jets_actual hα hf hΦ hχ
  obtain ⟨C, hC, hv⟩ := mthree_velocity_bound_actual hα hf hΦ hχ
  exact {
    base := mthree_base_conditional hsc hb hα hα2 hd hχ hΦ hp
    spatial := mthree_spatial_m3_of_pointwise hsc hb hα hd hχ hΦ
      (mthree_spatial_actual hα hf hΦ hχ)
    drift := mthree_drift_m3_of_pointwise hsc hb hα hd hχ hΦ
      (mthree_drift_pointwise_of_velocity hb hα hΦ hχ hC hv)
    marked := mthree_marked_conditional hsc hb hα hα2 hd hχ hΦ hp
    inner := mthree_inner_conditional hsc hb hα hα2 hd hχ hΦ hp
    outer := mthree_outer_conditional hsc hb hα hα2 hd hχ hΦ hp }

end RieszChaos.ProofsB
