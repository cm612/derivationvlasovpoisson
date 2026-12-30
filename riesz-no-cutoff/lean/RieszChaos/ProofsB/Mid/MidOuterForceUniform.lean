module
public import RieszChaos.ProofsB.Mid.MidForceSplitMeas
@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos RieszChaos.Proofs MeasureTheory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 450000
/-- Crude fixed-cutoff outer force bound used only for legitimacy
of Bochner integrals. The quantitative N7 rows use the sharp L2
bound, never this supremum. -/
theorem mid_outer_force_uniform {μ : Measure Phase} [IsProbabilityMeasure μ]
    {α e : ℝ} (hα : 0≤α) (he : 0<e) (i m : Phase) :
    ‖midOuterForce α e μ i m‖≤2*Real.sqrt (e^(-(2*α))) := by
  let O (z : Phase) := ind_Kout α e (position i-position z)
  let B := Real.sqrt (e^(-(2*α)))
  have hB : 0≤B := Real.sqrt_nonneg _
  have hb (z : Phase) : ‖O z‖≤B := by
    have hle : ‖O z‖^2≤e^(-(2*α)) := by
      unfold O
      rw [indeb_kout_sq α e he]
      split_ifs with H
      · exact Real.rpow_le_rpow_of_nonpos he H.le (by linarith)
      · positivity
    exact (Real.sqrt_le_sqrt hle).trans' (by rw [Real.sqrt_sq (norm_nonneg _)])
  have hmean : ‖∫ z,O z ∂μ‖≤B := by
    exact (norm_integral_le_of_norm_le_const (ae_of_all _ hb)).trans_eq (by simp)
  change ‖O m-∫ z,O z ∂μ‖≤_
  exact (norm_sub_le _ _).trans (by linarith [hb m,hmean])
end RieszChaos.ProofsB
