module

public import VPFPChaos.Stops.FirstApproach
public import VPFPChaos.Stops.FirstUnion
public import VPFPChaos.Stops.Angular
public import VPFPChaos.Stops.TotalStatement

/-! # The exit estimate for attraction, without hypotheses

`exit_R_attractive_all` combines the first approach of one pair (`first_approach_pair`), the union over the pairs
(`exit_R_attractive`) and the angular lemma (`angular_holds`). -/

@[expose] public section

open VPFPChaos VPFPChaos.Hierarchy

namespace VPFPChaos.Stops

/-- **Exit through a first close approach** (`eq:survive`): the exit mass is at most `C e^{4M²}/log N` for attraction. -/
theorem exit_R_attractive_all (I : Interaction) : ExitRAttractiveStatement I := fun hε l0 C0 CA T0 =>
  exit_R_attractive angular_holds hε l0 C0 CA T0 (fun hang hε l0 C0 CA T0 => first_approach_pair hang hε l0 C0 CA T0)

end VPFPChaos.Stops
