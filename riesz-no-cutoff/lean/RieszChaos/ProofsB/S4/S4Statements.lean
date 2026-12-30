module

public import RieszChaos.ProofsB.S4.S4Step
public import RieszChaos.ProofsB.S4.S4Row
public import RieszChaos.ProofsB.S4.S4Scales
public import RieszChaos.ProofsB.S4.S4Majorant
public import RieszChaos.ProofsB.S4.S4S1First
public import RieszChaos.ProofsB.S4.S4GoodLinks

/-!
# Umbrella module for job S4 (`eq:links`)

The exact definitions and statements of job S4 were first elaborated as
closed statements; the complete verified proof package is imported here:

* `S4GoodDefs`: `PredictionGood`, `M^l`, `H^l` (copied verbatim from the
  running S3 job);
* `S4Defs`: scaled coordinates `(X, hV)/b'`, scaled force, scaled update,
  derivative input structures and `predictionLinkConstant`;
* `S4Aux`: scale lower bounds, global majorant bound, global `Q̃` bound from
  the proved S1 plan bound;
* `S4Faa`: Faà di Bruno with exact `(b'/l)^{j-1}` scaling and the
  `scaledRelativePath` derivative bound;
* `S4Integral`: iterated derivatives of parameter interval integrals;
* `S4Velocity`: `prediction_eq_links_velocity` (velocity component);
* `S4VelocityGlobal`: crude global bounds for the velocity summand iterates;
* `S4Step`: `prediction_eq_links_step` (full phase update, position and
  velocity);
* `S4Row`: row controls from `PredictionGood` and omission lemmas;
* `S4Scales`: scale comparisons and exponent margins of `eq:close`;
* `S4Majorant`: persistence of `M^l` in a scaled neighbourhood;
* `S4S1First`: the S1 derivative input discharged for `j = 1`, yielding
  `prediction_eq_links_velocity_one` and `prediction_eq_links_step_one`;
* `S4GoodLinks`: `prediction_eq_links_step_of_scaled_close`, the `eq:links`
  bound with constant `K_M = 9` on the scaled neighbourhood of the
  independent relative path.
-/

@[expose] public section

namespace RieszChaos

end RieszChaos
