| P1 | `disjoint_tuple_test` | `Infra/Product/P1.lean` | PROVED (dot P), standard axioms |
| P2 `omit_rows` | simultaneous logarithmic row omission | `Infra/Product/P2.lean` | PROVED (dot P), checked, standard axioms |
| P3 `two_time_mass` | two-time conditional spatial mass, constants before `f` | `Infra/Product/P3.lean` | PROVED (dot P), checked, standard axioms |
| A01 `radialCutoff_exists`, B8 `entryBump_exists` | cut-off functions | `Likelihood/Average.lean`, `Blocks/Endgame.lean` | PROVED, checked, standard axioms |
| P5 | `conditional_signed_test`, `conditional_nonnegative_test`, `bad_colour_fraction` | `Infra/Product/P5.lean` | PROVED (dot P), checked, standard axioms; `Infra/Product` has no open statement |
| F2 (tube) | `collisionTube_bound` | `Infra/Flow/Tube.lean` | PROVED (dot W1), checked, standard axioms; to be connected with `Infra/Flow.lean` |
| B6 `radialLog_facts` | the radial logarithm and its derivatives | `Blocks/Impulse.lean` | PROVED, checked, standard axioms |
| F1, F2 | regular flow, collision tube, safe windows, a.e. good set (`safeWindow_agreement`, `safeWindow_aeeventually`, `goodInitial_characterize`, `particleFlow_eventually`) | `Infra/Flow/{Core,Regular,Tube,Good}.lean` | PROVED (dot W1), checked, standard axioms; to be connected with `Infra/Flow.lean` |
| F1–F3 `Infra/Flow.lean` | flow of the particles: a.e. good set, group, Borel, preservation of volume, density of the law | `Infra/Flow/{Defs,Core,Regular,Tube,Good,Density}.lean` | PROVED (dot W1), checked, standard axioms; open in this file: `referenceFlow_exists` |
| V2 `Infra/Coarea.lean` | Sard on a line, finiteness of deep excursions, coarea with weights, measurable enumeration, increments and pairing of crossings | `Infra/Coarea/{Defs,V2}.lean` | PROVED (dot P), checked, standard axioms; no open statement in the file |
| LIKELIHOOD A04 | `markLaw_facts`, `score_velocity_cancel`, `centredScore_facts`, `cutoff_mean_bias` | `Likelihood/Identity.lean` | PROVED (haikuC26), standard axioms |
| S2 `referenceFlow_exists` | flow of the characteristics on the padded window, transport of the law | `Infra/Flow/Reference.lean` | PROVED (dot W1), checked, standard axioms; **no open statement left in `Infra/Flow.lean`** |
| STRESS D5, D7 | `correction_primitive_facts`, `chord_slack` | `Stress/{CorrectionPrimitiveProof,ChordSlackProof,Correction}.lean` | PROVED (haikuC25), standard axioms |
| LONG G3 | `affine_green_error`, `green_neumann` | `Long/{AffineGreenProof,GreenNeumannProof,ChordLength}.lean` | PROVED (haikuC27), standard axioms |
| STEP (geometry) | `component_geometry` | `Step/Geometry.lean` | PROVED (haikuC26), standard axioms |
