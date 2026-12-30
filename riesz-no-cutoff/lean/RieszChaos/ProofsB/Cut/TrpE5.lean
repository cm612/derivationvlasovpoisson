module

public import RieszChaos.ProofsB.Cut.TrpIncidentAssembly
public import RieszChaos.ProofsB.Cut.TripleAssembly

@[expose] public section

namespace RieszChaos.ProofsB

/-- The triple estimate conditional on the signed rows, E1, E2, and the
two retained-edge forest moment hypotheses. -/
theorem cut_E5_of_forest (H : cut_signed_rows) (H1 : cut_E1) (H2 : cut_E2)
    (HF : cut_triple_distinct_forest) (HR : cut_triple_repeated_forest) :
    cut_E5 :=
  cut_triple_assembly (cut_triple_incident_of_forest H1 H2 HF HR)
    (fun D => cut_triple_six_time_of_E1 H H1 D)

end RieszChaos.ProofsB
