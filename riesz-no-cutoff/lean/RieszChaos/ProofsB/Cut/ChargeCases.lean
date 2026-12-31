module

public import RieszChaos.ProofsB.Cut.ChargeAssembly
public import RieszChaos.ProofsB.Cut.TreeOrdinaryRow
public import RieszChaos.ProofsB.Cut.TreeChargeOrdinary
public import RieszChaos.ProofsB.Cut.RowCases

@[expose] public section
namespace RieszChaos.ProofsB

/-- In both ordinary regimes only the signed disjoint estimate remains as input. -/
theorem cut_charge_ordinary (D : CutTrial) (hD : cut_forest_ordinary D)
    (hs : cut_signed_at D) : cut_row_E7_at D := by
  have hi := cut_tree_incident_ordinary D hD
  exact cut_charge_assembly D (fun n _ hN => cut_primitive_ordinary D hD n hN)
    (cut_row_moment D hs (cut_row_moments_ordinary D hD) hi)
    (cut_charge_bound D (cut_charge_disjoint_ordinary D hD) hi)

theorem cut_charge_cases (hs : cut_signed_rows) (hreg : cut_forest_mixture cut_moving_regular_at)
    (hsingle : cut_forest_mixture cut_row_single_at)
    (hm : cut_forest_mixture cut_tree_incident_row_at)
    (hr : cut_forest_mixture cut_charge_disjoint_at) : cut_E7 := by
  refine cut_forest_cases (P := cut_row_E7_at) (fun D hD => cut_charge_ordinary D hD (hs D)) ?_
  intro D hF ha
  have hi := hm D hF ha
  exact cut_charge_assembly D (hreg D hF ha)
    (cut_row_moment D (hs D) (hsingle D hF ha) hi)
    (cut_charge_bound D (hr D hF ha) hi)

end RieszChaos.ProofsB
