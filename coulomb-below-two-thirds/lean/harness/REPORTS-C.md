# Reports of Team C (written only by Team C, on the branch `team-c/main`; newest entry at the end)

## 2026-12-24 20:41 UTC — first audit on 02f9360e

No nodes closed in this batch. No proof files submitted, axiom checks or heartbeat overrides. The initial library build is running. These are paper checks. Exponents below are in units of 1/1000000 unless indicated otherwise.

### Statement issues for the chief

* **S9.launch_tests, SourceTests.witness** (LongDefs L218–224, TeX L10748–55). The Lean quantifier allows polynomial speed, but the RHS caps the entire speed factor at 1. For any fixed admissible datum, set m=1, z=(0,T'⁻¹ e₁), U=2/T', k=p. Use the second witness alternative. A bounded-speed mark visits the fast path within T'D with probability of order (T'D)². Take order 1/(T'D) disjoint observations spaced by a sufficiently large multiple of T'²D on a compact part of the path. Each position ball has mass of order (T'D)³ by volume preservation and positivity on compact sets. Conditional on this mark, a second mark meets it within T'D† at relative speed between V†/3 and V†/2 with probability of order r=T'³D†²V†⁴. Use a fixed cone and order V†/D† times separated by a sufficiently large multiple of T'D†/V†. Projection makes these events disjoint. The reverse conditional upper bound is also O(r).

  Split the sample in halves. Expected edge count μ has exponent 352066−144996=207070. Disjoint edges are independent, and the expected number of overlapping pairs is O(μNr)=o(μ), so variance is O(μ+μNr). The endpoints cannot be linked to one another at W_r speed. Other group links cost O(N T'³ W_r⁶)=O(N^(-62/1000000)) conditionally. Thus with probability tending to one there are order μ disjoint ordinary singleton witnesses. O(p) deletions have exponent 100315. The stated RHS has exponent 50538 plus the κ loss (at most 10 units). This fails for both β endpoints. Replace min 1 (U^4) by U * min 1 (U^3), as in TubeCounts, or restrict U to at most 1 and use the existing enlargement for logarithmic speeds. The current launch lemma cannot supply ready_tested.
* **S9.long_inherited** (L150). The second conjunct counts all marked labels. LaunchTests.marks counts only live D.O. The inference fails already for an initially crowded omitted cell. At k=p, V=W_r, the crowd threshold has exponent 75863/2. Put floor(p/2) omitted marks at distinct nearby positions with the same velocity in that cell. They all satisfy Marked at prefix (0,0) without contributing to LaunchTests.marks. The manuscript counts new entries (L10021–25, L10208–11). Filter by live D.O before counting. This illustrates the missing restriction without constructing all Over and Ready hypotheses.
* **S9.long_score, long_inherited, long_tubes**. Work.Data.box covers every label and Sparse.Data.poly covers the selected set, which includes omissions. Ready.launch.speed excludes D.O. The older run can omit the same labels. Add a polynomial box at launch for all labels to Ready, for instance norm at most N², derived by exponential tails in ready_tested. Also check uniformity in ζ when applying Work.signed_score_bumps, whose constants are chosen after ζ.
* **S7.omitted_third**, TeX L7981–8031. The sparse-shell deletion uses a count of distinct fine pairs ij with a witness k in a prescribed ball of radius L³h. Visits.ball places i in the ball. Tubes.weighted counts per k and loses the factor f_z when summed over k. Add a sparse triple test in ArrTests and its array proof giving at most Λ₁(1+Nh³ f_z L₀) pairs for each such ball and shell Λ_y<L₀, L₀=N^(20000/1000000). This weaker uniform version leaves gaps 422332 and 339738 using Tubes.row. This is a missing input to the manuscript proof.
* **Definitions needed by proof files**. Please move S9.dm and Fω out of OmittedNodes, and S9.FinalList and setWork out of LongNodes, into a definitions module. Until then the bounded_set helpers use the unfolded integrand.

### Endpoint checks

* At β=7/10 and 739/1000 respectively the exponents of M are 400000 and 478000, and those of q/ε are −300000 and −261000. The omitted_step unit-column gaps (inner, outer) are (159498,200795) and (81498,122795). The other column uses (q/z²) f_z=τ and has gaps (442332,359738). The omitted_third dense gaps are (160528,79811) and (82528,1811). Both orientations cost a factor of two.
* MarkSums count exponents (69337,125929), edge (−428744,−372152), fourth (−561103,−967725/2), third (−589430,−476246), partner −565751, slow outer −63830 and −127204. The count times h′h a_mark/R leaves (48821,3650). MultSums count exponents (−6869746/25,−3885021/25) leave (2857121/25,904821/25) after division by Dℓ. These are the same for both endpoints.
* VisitTest.meanSharp uses D′/2, hence at most 8 times mean₂. Integration of the truncated kernel on the line gives 4/D′². With slab multiplicity R on [0,3T′] the double integral is at most 12T′R²/D′². Using S=261000 at both endpoints gives n=518326, m=97591, m_J=50602, m†=77709, ρ=−175716, χ†=35738. Margins in L10346–53 are 2724,60,22606,63,61. The forest gain at both interpolation endpoints is 60 before losses. Retain a smaller enlargement in the weighted tube construction for later sampling. FinalList.mass and long_tubes use the same enlargement.

C1 is preparing history invariance, C2 the bounded-set virial estimate, C3 tube scales and C4 disjoint tuple counting. C5 next takes the far-row scale identities and C6 the positive multiplier row estimate. No conditional theorem is claimed as closed.

## 2026-12-24 20:47 UTC — tuple counts and the radius of the centred row

No frozen node closed. Added Section7/Proofs/ArrProbeCount.lean and Section7/Proofs/OutFarScales.lean. An independent auditor built both whole files and checked the nine declarations. arr_family_disjoint uses only propext. The other eight use propext, Classical.choice and Quot.sound. No heartbeat overrides.

* C4 proved the factorial bound from a prescribed-family bound, using measurable supersets. In arr_probe_count_of_mean, hfixed still requires the probability of the intersection for each injective family to be at most (ENNReal.ofReal a * q)^k. Here q denotes the enlarged coarse-event measure and a is the probe factor. C4 next proves independence for the disjoint coarse tuples.
* C5 proved r₀³ = qp and both exact Bernstein identities. The next file applies xt_row_final to the whole source list.
* C1 is checking the history construction. C2 has a virial draft and is preparing the near projections. C3 has drafted the slab comparisons. C6 has drafted the multiplier row reduction. Those files are unverified. The initial ChaosF build hit a missing Group.olean while two builds overlapped and was stopped. The dependency build is continuing. No new statement changes requested since the first audit.

## 2026-12-24 20:52 UTC — disjoint tuple laws and time slabs

No frozen node closed. Added Section7/Proofs/ArrProbeIndependent.lean and Section9/Proofs/LngCSlabs.lean. An independent auditor rebuilt both files and checked all six public declarations. Only propext, Classical.choice and Quot.sound occur. No heartbeat overrides or new statement issues.

* C4 has the product probability for measurable events on prescribed disjoint tuples. The fine-to-coarse offset argument must still establish hfixed in arr_probe_count_of_mean. Q allows an offset in slot 1 only.
* C3 has integral coverage by truncated slabs under nonnegativity and integrability on Ioc 0 t. The application must restrict the integrand to Ioc t₁ t₂ to obtain a hit inside the observation interval.
* C1's history files, C2's bounded-set and near-projection proofs, C3's scale bounds, C5's fixed-time row and C6's multiplier row remain unverified. The dependency build is being prioritised for Section 9 and the fixed-time row. C5 is preparing the time grid. Next work for C1 is list_visits, for C2 projection verification, for C3 slab localisation, for C4 offset transfer and for C6 the correction impulse.

## 2026-12-24 21:01 UTC — selected offsets and localised slab bounds

No frozen node counted in this batch. Added Section7/Proofs/ArrProbeShift.lean and Section9/Proofs/LngCScales.lean, LngCLocalise.lean. The auditor rebuilt all three and checked 21 declarations including private helpers. Only propext, Classical.choice and Quot.sound occur. No heartbeat overrides.

* C4 proved the Tonelli bound when just the selected labels are shifted, under a product density, its translation bound, unit support and measurability of the event. Next is the measurable envelope for arbitrary Q, using the measurable Q′ and almost every reverse translation, then the probe volume bound.
* C3 proved the slab length, cutoff and width comparisons and the localised integral inequality. It still requires the full slab cap and the implication from positive integrand to simultaneous hit. The mesh comparison uses the unexpanded width. In the slow branch B = Lv aU, so to apply LOk later one must increase the counting speed to Lv U and include its cost. Next is shell integrability.
* The three history proof files build and the auditor checked all 67 declarations. Whole LongNodes verification is pending. C1 is checking the visit grid. C2 is checking the projection proof and the current set at a prefix. C5 has drafted a mesh argument. C6 has drafted the correction impulse estimate and next needs to absorb the row bound in the denominator. No new frozen statement changes requested.

## 2026-12-24 21:05 UTC — two independently verified Section 9 nodes

| Node | Exact closing term |
|---|---|
| S9.exists_long_history | `ChaosF.Proofs.lngA_exists_history_proof hN D hD hk` |
| S9.near_projections | `ChaosF.Proofs.omi_near_projections χ hχ T pad Cf cf` |

Both full node files built under independent audit. Their frozen statements and hypotheses are unchanged. Each public theorem uses exactly propext, Classical.choice and Quot.sound. Neither depends on an open statement. No heartbeat overrides. The five allocated files have 73 remaining placeholders, 19 in LongNodes and 5 in OmittedNodes. No new statement issues.

* Added Section9/Proofs/LngALocal.lean, LngAClosed.lean and LngAExists.lean. The history proof uses the earliest closed event, marking priority at ties, and strict growth of the set of entered labels. The hypothesis hk is retained but the construction works without it. All 67 declarations passed the axiom check.
* Added Section9/Proofs/OmiProjection.lean. The spatial integral is at most 12π times the near radius, with both centering terms bounded before choosing the environment. The six declarations passed the axiom check.
* Added Section9/Proofs/LngBMembers.lean and LngCShell.lean. All their declarations passed the axiom check. Prefix membership agrees with the full current set strictly before the prefix time. Shell integrability uses positive padding and the upper padded-window bound. The shell support lemma extracts an actual contact from positive impulse density.
* C1 next applies the visit grid. C2 has a bounded-set proof awaiting virial dependencies. C3 needs the slab capacity estimate. C4 is working on the measurable reverse-shift event. C5's OutFarRow and OutFarMesh have built and passed local axiom checks. OuterNodes still needs its full build and audit. C6's two drafts await the predictor dependencies. The broader ChaosF dependency build is running.

## 2026-12-24 21:08 UTC — fixed-time row, mesh and visit grid

Two nodes closed cumulatively. No additional node counted here. Added Section7/Proofs/OutFarRow.lean and OutFarMesh.lean, and Section9/Proofs/LngAVisitGrid.lean. The independent auditor built all three and checked all eleven public declarations. Only propext, Classical.choice and Quot.sound occur. No heartbeat overrides or new statement issues.

* The auditor applied `ChaosF.Proofs.out_far_centred_row χ hχ T pad Cf cf a ha` to a separate exact copy of the frozen statement. There are no open hypotheses. Whole OuterNodes verification is pending the Part D dependencies. C5's time interpolation requires a row modulus, the reference law and the speed event.
* C1's long visit grid has cardinality plus one at most (2N)^(40m+62), and the mean loss is at most 128. The next step is to retain the additive endpoint errors needed at the cutoff in meanSharp. The sample count is still required.
* C2 awaits virial imports. C3 needs the slab capacity argument. C4 is verifying the reverse-shift estimate. C6 is checking absorption of the multiplier rows. The full dependency build is still running.

## 2026-12-24 21:19 UTC — reference interpolation, reverse shifts and multiplier scales

No new frozen node counted. Two closed cumulatively. Added Section7/Proofs/ArrProbeEnvelope.lean, ArrProbeMesh.lean, OutFarSpeed.lean, OutFarLip.lean, OutFarModulus.lean and PthScales.lean. Exposed the threshold and sum identity in OutFarRow.lean and strengthened the rounding bounds in Section9/Proofs/LngAVisitGrid.lean. Independent slot builds and axiom checks passed. Only propext, Classical.choice and Quot.sound occur. No heartbeat changes or new statement issues.

* C1 now retains endpoint containment and the additive errors 2ε and 3ε for the length and width. The resulting relation was checked against ld_Rel. C1 is deriving the concentration bound for single labels.
* C4 proved the reverse-shift estimate under the translated density bound and a uniform shifted-event probability on the enlarged event. The new time grid has at most 202 R/z points for a set of diameter at most 100 R/w. Empty and singleton sets are allowed. Application still requires the density, support, measurability and fixed-time volume estimates.
* C5 has a speed event with launch velocities at most N² and position change at most N^(-5) across a mesh interval. For a bad set of probability at most d³ the mean of the truncated force changes by at most (2C+32)d under the paired displacement bound, with C the spatial modulus coefficient. The grid and row assembly are being checked.
* C6 has the numerical absorption for the denominator. The multiplier and impulse drafts await predictor dependencies. C2 awaits the virial build. C3 next needs capacity estimates on the slabs. The full library build continues.

## 2026-12-24 21:25 UTC — reference grid and visit probabilities

No new closure. Two nodes closed so far. Added Section7/Proofs/OutFarChange.lean, OutFarGrid.lean, OutFarRef.lean and Section9/Proofs/LngAVisitMass.lean. Independent joint slot build and 17 axiom checks passed, using only propext, Classical.choice and Quot.sound. No new open theorem hypotheses, heartbeat changes or statement issues.

* C5's out_far_centred_ref checked against the frozen signature. It spends a+2 on individual times, a+1 on the grid and on the speed event, then intersects at a. Both far rows await a build of OuterNodes.lean with its predictor dependencies.
* C1's rounded visit catalogue has mass bounded by 128 times the sum of the means times a uniform constant and Lv⁴. Next is the simultaneous ordinary one-list visit estimate. C2 is bounding the difference of two absolute exterior means. The physical displacement estimate and the single-label and cutoff concentration files are under review.
* C3 still needs the slab capacities, C4 the probe volume application, C6 the predictor imports for unclipped. The full build continues.

## 2026-12-24 21:27 UTC — physical motion, absolute rows and single-label counts

Two nodes closed cumulatively, no additional node in this batch. Added Section9/Proofs/LngAVisitCount.lean, OmiAbsEvent.lean and OmiPhysical.lean. Independent slot build, import and axiom checks passed. The six public results use only propext, Classical.choice and Quot.sound. No new open theorem hypotheses, heartbeat changes or statement issues.

* C1's count handles arbitrary events in a polynomial catalogue, with the constants fixed before the sample size, law and events. Next is its application to all ordinary visits. C2 has the D-cutoff fluctuation estimate with d-scale error for d ≤ D ≤ 1. Next are the annular and absolute row bounds on the same event. With speed at most N² at a test, displacement is at most the fifth power of the charge over the following mesh interval.
* C5 is extending the far-row comparison to two configurations with prescribed position increments. C3 and C4 next need the capacity and volume applications respectively. C6 awaits predictor imports. The full build is still running.

## 2026-12-24 21:32 UTC — one-list visits and sampled exterior estimates

Two frozen nodes closed cumulatively, none newly closed. Added Section9/Proofs/LngAVisitOne.lean, OmiAbsMean.lean, OmiAbsRows.lean and OmiMesh.lean. Generalized Section7/Proofs/OutFarChange.lean and exported out_grid_inter from OutFarRef.lean. Independent slot build and 16 axiom checks passed, with only propext, Classical.choice and Quot.sound. No new open hypotheses, options or statement issues.

* C1 proved the ordinary first conjunct of OneVisit at the quantifiers of list_visits. The exponent costs are κ/2 for the simultaneous count, κ/5 for enlargement and 3κ/10 for the fixed coefficient. Secondary visits, TwoVisit and VelVisit remain. Next is sharp truncation for force_tests.
* C2's annular mean and simultaneous absolute rows allow 2d ≤ D ≤ 1. The left-endpoint mesh in omi_tested allows mt = 11. Next is the assembly of far_rows. C5 extended the comparison to arbitrary nearby samples, with the reference flow transporting the law. The fixed-time application is under review.
* C3 and C4 next need the capacity and volume applications. C6 awaits the predictor imports. The full build continues.

## 2026-12-24 21:34 UTC — far_rows closed

Three of 75 closed. In Section9/OmittedNodes.lean the closing term for S9.far_rows is `ChaosF.Proofs.omi_far_rows T pad Cf cf a ha`. Independent audit passed on the frozen statement, hypotheses, whole-file slot build and axiom checks of the node and helper. Only propext, Classical.choice and Quot.sound. No open-node assumptions or heartbeat changes. The four other open slots in this file still issue warnings.

Added Section7/Proofs/OutFarSample.lean and Section9/Proofs/OmiTransfer.lean, OmiSample.lean, OmiScales.lean and OmiFar.lean. The proof unfolds dm inside the helper. It takes D = 12 scTau, with D/6 exactly the upper annulus radius. Displacement ≤ q⁵ costs at most a factor four on the force. The sample event is uniform in the selected subsets. The constants are 12 times the sample constant, m = 0 and mt = 11, with the threshold fixed before the environment. The integral lemma proves the upper bound and does not separately assert integrability.

* C1 and C5 have provided the sharp cutoff comparison and sampled smooth-row ingredients for force_tests. Assembly is in progress. C2 next needs the mixed-pair bound. C3 and C4 next need the capacity and probe volume applications. C6 awaits predictor imports. The unverified bounded_set draft now names its integral helper omi_virial_integral to avoid a name collision.
* No new statement issues. The full build continues.

## 2026-12-24 21:38 UTC — force_tests closed

Four of 75 closed. S9.force_tests in Section9/LongNodes.lean closes with `ChaosF.Proofs.lngA_force_tests T pad Cf cf a ha`. Added Section9/Proofs/LngAForceSharp.lean, LngAForcePoint.lean and LngAForceTests.lean. The independent audit passed the frozen statement comparison, entire LongNodes build, imports and axiom checks for all three public helpers and the node. Only propext, Classical.choice and Quot.sound. No new open hypotheses, heartbeat changes or statement issues. Eighteen open proofs remain in LongNodes.

The sharp cutoff error is supported on [b/4,b]. The absolute sample with radii b/4 and 6b covers it with a factor 16. The constants mc = 0, mt = 11 and C₁ = A + 16B precede the environment and N. Restricting the pointwise bounds to each long interval gives both tests.

* C1 is working on the initial box containing a secondary group. C2 is separating mixed pairs into current, displaced and regular contributions. In particular the crossing estimate excludes displaced partners, whose impulse must be included explicitly. C3 still needs slab capacities and C4 the probe volume application. C5's reference proofs and C6's multiplier drafts await the predictor imports. The full build continues.

## 2026-12-24 21:41 UTC — secondary group geometry and mixed impulse budget

Four frozen nodes closed cumulatively. No new node in this batch. Added Section9/Proofs/LngAGroupBox.lean, OmiMixedPoint.lean and OmiMixedScales.lean. Exported pth_log_small in Section7/Proofs/PthScales.lean. Independent slot build and axiom checks passed, with only propext, Classical.choice and Quot.sound. No open theorem assumptions, heartbeat changes or new statement issues.

* C1 obtained the launch box by summing along a simple path of length bounded by the group size. Next is the secondary witness estimate.
* C2 separated the mixed contributions at each time. Pre-entry displaced partners are counted in the opposite order in displacedImpulse. The uniform power saving before logs in the crossing bound is 9/1000, attained for the time term at β = 739/1000. The budget takes c = min (r.c/2) (1/250). Integration and block assembly remain.
* C3 next needs slab capacities. C4 is combining the probe meshes with fixed-time volume bounds. C5 and C6 await predictor dependencies. The full build continues.

## 2026-12-24 21:48 UTC — mixed_pairs closed

Five of 75 closed. S9.mixed_pairs in Section9/OmittedNodes.lean closes with `ChaosF.Proofs.omi_mixed_pairs T pad Cf cf r hr`. Added Section9/Proofs/OmiMixedInt.lean, OmiMixedSplit.lean, OmiCrossCost.lean, OmiMixed.lean and LngCFlatten.lean, and Section7/Proofs/ArrProbeUnion.lean. Independent auditors verified the frozen statement, the whole OmittedNodes build, declarations and axiom sets. Only propext, Classical.choice and Quot.sound. No new open hypotheses, heartbeat changes or statement issues. Three open slots remain in OmittedNodes.

The integral split stops each crossing at the minimum of the block duration and the individual entry time. The displaced contribution uses RegularBounds.displaced, and Run.Valid supplies group closure via the physical block. The result takes c = min (r.c/2) (1/250).

* C1 next needs secondary witness probabilities. C2 is proving the velocity integral representation for long_regular. C3 obtained a single indexed family preserving weight and hit bounds, and still needs the per-slab capacities. C4 obtained the grid union factor (202 C (z/R)²)^k including k = 0, and needs the fixed-time volume estimate. C5 and C6 await predictor imports. The full build continues.

## 2026-12-24 21:52 UTC — chief's revisions and PathNodes audit, first part

Merged b1c201db. The latest statement files and ours were compared byte for byte after removing the three new proof terms and imports. No statement drift. Two closures are already on main. The additional three passed the independent audits reported above before this merge. The rebuild after changes to MixedDefs, FrameDefs and LongDefs is in progress. No new closure here.

Two gaps in applying the outer restart argument, for the chief and the signed-test writer. These are not counterexamples to the deterministic PathNodes statements.

1. RestartDefs.yv and SignedNodes.hat_tests translate even on a zero multiplier row. At L9561–9575 the translated tests are restricted to positive multipliers. Neither shift_small nor q_derivatives bounds Q on an identically zero row. A near-stationary source can cost q τ²/R³ = N^(305369η) before capping, so the nominal derivative bound (Δ₀/R) B can grow as N^((412243/2)η). The substitution estimate on this branch is missing. Proposed correction: use the original predictor when the initial multiplier vanishes in yv and hat_tests and combine the original and positive translated tests. This preserves the weighted works and Active comparisons. Leave dzQ, Qhat and the signed increment unchanged.
2. SignedNodes.path_data_outer provides separate path and signed lists. During S6.outer_restart restoration, S6.pair_cap bounds F.work and shift_small applies to the path list. For labels on the signed list outside the path list the translated increment still needs a cap. Carry the hatted Coarse witness of sign_matchings through a strengthened signed-sum helper and path_data_outer, or return a uniform per-label absolute increment cap on the signed list from matching coverage, incr_mean and signed_support. A common-list bound needs the additional O_L(P_I s_*²) allowance, which may exceed tiny at the upper endpoint.

The profile constants allow plateau 3.1 and support 3.9 from 3.2 and 3.8 with offset 0.1. For merely measurable profiles take approximate suprema at L8210. Shift sign, backward term and direct factor two agree. Gains in units of η (inner, outer) are (19972,81241/2) for coefficients, (59,41356) at the direct boundary, and at least 20766 for omitted suffixes. Omitted-step unit-column gains are (159498,200795) at β = 7/10 and (81498,122795) at 739/1000. Dense omitted-third gains are (160528,79811) and (82528,1811). Sparse column gains retaining L₀ are (422332,339738). Deletion gains are (148769,24878).

C1 next needs secondary probabilities. C2 and the coordinator are deriving the pre-attainment estimate in long_regular. C3 needs the slab capacity with the speed enlargement in the slow branch. C4 needs the fixed-time volume application. C5 and C6 await predictor imports.

## 2026-12-24 21:55 UTC — PathNodes audit, second part

Paper audit only. No new closure. Both auditors identified the zero-multiplier issue in the preceding report independently. Two additional application issues for the chief and the signed-test writer:

* SignedNodes.q_derivatives L112–115. TeX L8983 and L9038 allow logarithmic losses on B₀ in d′ ≤ O(B₀ Δ₀). The first conjunct asks for C′ N^(-2ζ) Δ₀, but Coarse.rows permits C log^m(2N) capped entries. The issue is summing their individual bounds without that factor. A candidate obstruction is a cluster of floor(log N) identical marks k crossing i at b₁ with speed 100 N^(2ζ) g, j and other marks distant, α = a = 0, b₁ = h₁, θ = T′ = τ, and S universal. The crossing estimates give N^(2ζ) Lᵢₖ ≤ (2+π)/100 + o(1), Hᵢₖ of order N^(-2ζ)/200, and an incoming impulse of order q/(r u) at r = d₊/λ, large enough to saturate the T₀ cap. This suggests d′ at least of order log N N^(-2ζ) Δ₀. This is a scaling obstruction and has not been checked as a full Lean counterexample. Add a logarithmic power to the first RHS, or replace gz (-2) by gz (-1).
* SignedNodes.cur_shift L205–209. The hypothesis requires avoidance by every target in S₀ against S₀ᶜ. PathData.annulus supplies it only on S. Taking S instead would add sources in S₀ ∖ S. A chain i–k–l with S = {i}, S₀ = {i,k}, both adjacent distances below d₊ and il above d₊ shows the failed implication. Introduce separate targets S ⊆ S₀, retain prices and near-edge sources on S₀, require avoidance only on S against S₀ᶜ and conclude on S ∖ O (L7633–7638 and L9750–9764).

For propagation, PropSums.ext covers extA i + extA k without the extra L.sq. Use a stronger internal refined_pointwise omitting L.sq since farImp already subtracts the exact field and the annulus can be paid by bn. A direct bound of that extra term loses 379399/2 outer and 90959 inner in η units. For mark_dev_outer use StepList.capped, splitting Bker at one. Keep a partial exterior impulse estimate for marker_excess. The enlarged marker ball can be covered by O((h′/h)³) balls. The signed-list allowance P_I s_*² must be retained up to aggregation since p₊s_*² exceeds ph by 18816η at β = 739/1000.

Exact positive exponent gaps in units of η, outer then inner, at both endpoints: exterior and near propagation (21377/2,109429), matrix (108301,408834), repeated edge (137756,298442), marker exterior (3650,48821), marker fourth edge (133927/2,159499), multiplier count (904821/25,2857121/25), direct pair (100315,100315). Section 8 at β = 7/10 then 739/1000: signed variance (78058,58), s_*² 𝒮 (3787423/50,111/2), current shift variance (78895,895), current cap (39120,120). No changes to other teams' files.

## 2026-12-24 21:56 UTC — velocity estimates on long blocks

No new closure. Five verified so far, with the post-merge rebuild of LongNodes and OmittedNodes still running. Added Section9/Proofs/LngBStops.lean, LngBForce.lean, LngBMotion.lean, LngBVelocity.lean, LngBError.lean and LngBForceScale.lean. Independent slot build and axiom checks on 20 declarations passed. Only propext, Classical.choice and Quot.sound, no open-node hypotheses, heartbeat changes or additional statement issues.

The bounds hold through equality at entry and attainment. The signed error gains 60945η against xe after integration. The evaluation error has coefficient at most 1/8. The velocity bound uses D.tf < pad, eventually implied by Physical.range. C2 is estimating internal crossings. C1 is adapting the meeting probability to the longer horizon. C3 needs per-slab capacities, C4 needs the fixed-time probe volume application, C5 and C6 await the predictor imports.

## 2026-12-24 22:06 UTC — group charges and meeting costs

Five nodes closed so far, no new node in this batch. The post-merge slot build of both Section 9 statement files passed (18866 jobs), the frozen comparison passed and the five closed nodes again printed only propext, Classical.choice and Quot.sound.

Added Section9/Proofs/LngABoxCost.lean, LngAMeet.lean, LngBAttain.lean, LngBGroupImpulse.lean, LngBProjection.lean, LngBSeparated.lean and LngBGuardScale.lean. Independent joint build and axiom checks passed on all 12 public declarations. Same three axioms only. No open-node hypotheses, heartbeat changes or new statement issues.

The box cost uses −1000062η ≤ −1. The meeting exponent is −1175716η = xrho − 1. The attainment estimate gives C = 4 on [xe,xD], including the endpoint time. The internal crossing estimate is 16πq/(εU). For both guards the exponent margins are 44785η and 5785η at β = 7/10 and 739/1000, before absorbing 1/1000. C1 is proving the secondary chain estimates, C2 the strong-group scale. C3 needs slab capacities, C4 the fixed-time probe volume, C5 and C6 the predictor dependencies. Full library build continues.

## 2026-12-24 22:12 UTC — conditional long regularity

Five closed, no new node closure. Added Section9/Proofs/LngAChain.lean, LngBBarrier.lean, LngBOrdinary.lean, LngBSubsystem.lean, LngBExterior.lean, LngBPair.lean, LngBStrongScale.lean, LngBStrong.lean, LngBRegular.lean and LngCBudget.lean. All ten slot builds passed independent review, as did axiom checks for 16 public lemmas and the conditional assembly. Only propext, Classical.choice and Quot.sound. No heartbeat changes or new statement issues.

An independent scratch check of the frozen long_regular conclusion passed with the explicit hypothesis hvir of Section3/Proofs/RegSystemVirial.lean L336–342 and the term `ChaosF.Proofs.lngB_regular (ChaosF.Proofs.lngB_strong hvir) ζ hζ T pad Cf cf`. The intended input is the proved sv_projected_virial, whose dependencies are still building. No other extra hypothesis. The constants are m₁ = 0, κ₀ = 1, C = 4. Zero common acceleration suffices because the absolute exterior estimate costs O(D + L^m T) per label. The square-root margins are 21338η and 1838η at the two β endpoints. C1 is extracting disjoint secondary tuples, C2 proving the ball count for long_occupation, C3 combining local capacities. C4 needs the probe volume application. C5 and C6 await predictor dependencies.

## 2026-12-24 22:26 UTC — both one-visit estimates

Five nodes closed, no new closure. Added Section9/Proofs/LngAExtract.lean, LngATuple.lean, LngASelection.lean, LngASecondaryMass.lean, LngASecondary.lean, LngAOne.lean, LngAVelBox.lean, LngBBall.lean, LngBFarOccupation.lean, LngBOccProjection.lean, LngBLaunchSep.lean, LngBSlow.lean and LngCMulti.lean. Independent joint build (18812 jobs) and axiom checks on 17 public lemmas passed. Only propext, Classical.choice and Quot.sound, no additional open-node inputs or heartbeat changes. No new statement issues.

lngA_one proves the exact OneVisit conjunct of list_visits, simultaneously for the ordinary and secondary counts. The loss before constant absorption is 7κ/10. LngCMulti assumes the local capacity and pointwise covering estimates. C1 is treating velocity-restricted visits. C2 has the slow-pair and projection bounds and needs the short-window estimates. C3 needs the slab capacity construction, C4 is transferring the shift probability, C5 and C6 await the predictor dependencies. The full build continues.

## 2026-12-24 22:36 UTC — prescribed velocity tests and occupation integrals

Five nodes closed so far, no new closure. Added Section7/Proofs/ArrProbeLaw.lean and OutAffineCut.lean and Section9/Proofs/LngACatalogue.lean, LngASingle.lean, LngAVelMass.lean, LngAVelGrid.lean, LngAVelApprox.lean, LngAVelScale.lean, LngBOccSum.lean, LngBOccVel.lean and LngBVariation.lean. Independent joint slot build and axiom checks for all 23 declarations passed. Only propext, Classical.choice and Quot.sound. No open-node inputs, heartbeat changes or new statement issues.

Velocity rounding costs 16 for the list, with 17κ/20 spent in total before constant absorption. The occupation bounds are 2π|S|ε/V for fast candidates and m₀|I| + 4π|S|²ε/Wᵣ for slow ones. LngBOccVel takes a velocity guard and sufficient padding. LngBVariation uses a pointwise exterior occupation bound. C1 is treating two visits. C2 needs the short-window scale estimates, C3 the slab capacity construction. C4 needs the shifted-event bound, C5 the affine cover, C6 the predictor imports. The full library build remains in progress.

## 2026-12-24 22:44 UTC — velocity visits and the two-list estimate

Five closed, no new closure. Added Section7/Proofs/OutAffineMax.lean and Section9/Proofs/LngAVelVisit.lean, LngATwoMass.lean, LngASharp.lean, LngADiscretise.lean, LngBOccBound.lean, LngBOccScale.lean, LngATwoScale.lean, LngAJoint.lean and LngATwoApprox.lean. Independent joint slot build (18826 jobs) and checks of 16 declarations passed. Only propext, Classical.choice and Quot.sound. No heartbeat changes or new statement issues.

lngA_vel_visit gives the exact VelVisit conjunct. The two-list estimates use the sharp factor 27/8 and a discretisation with k = ⌈κ⌉₊. The choice δ = N^(-3/5) gives variation margins 79685η and 1685η at the two β endpoints. The instantaneous occupation estimate assumes position tracking. OutAffineMax uses an interior touching test. No extra open-node inputs. C1 is treating the trivial two-list cases, C2 the slow candidate count, C3 needs slab capacities, C4 the shifted-event bound, C5 the rest of the affine cover and C6 the predictor imports. The full build continues.

## 2026-12-24 22:54 UTC — list_visits closed

Six nodes closed in total. Closed Section9/LongNodes.lean list_visits with `ChaosF.Proofs.lngA_list_visits T pad Cf cf a ha m₀ m κ hκ`. No extra hypothesis. The independent auditor compared the entire file with the frozen copy and compiled the node and its helper against the separate signature. Whole-file slot build and all eight helper builds passed (18948 jobs in the independent run). All 15 public helper lemmas and the node use only propext, Classical.choice and Quot.sound. No heartbeat changes or new frozen statement issues.

Added Section9/Proofs/LngATwoUnion.lean, LngATwoGrid.lean, LngATwoTrivial.lean, LngATwoPay.lean, LngATwoVisit.lean, LngAVisits.lean, LngBOccClose.lean and LngBOccFew.lean. The proof keeps meanSharp and the secondary multiplier, pays for the separation entry and rounding error out of p/L, and intersects the three samples at confidence exponents a+1, a+2, a+2. The occupation helpers use explicit tracking and displacement bounds.

C1 is proving the source encounter cost for list_pairs, with the actual enlarged radius K*y. C2 is handling fast trajectories for long_occupation. C3 needs the slab capacities, C4 shifted events, C5 the affine cover and C6 the predictor imports. The full library build continues.

## 2026-12-24 23:00 UTC — disjoint partners and the source radius

Six nodes closed so far, no new closure. Added Section9/Proofs/LngAApart.lean, LngAPartnerSelect.lean, LngAPartnerChain.lean, LngAPartnerScale.lean, LngAPartnerGrid.lean, LngAPartnerPay.lean, LngASourceMass.lean, LngBOccNear.lean, LngBOccLocal.lean, LngBOccQuick.lean and LngBOccPartition.lean. Independent joint slot build and checks on 21 declarations passed, only propext, Classical.choice and Quot.sound. No open-node inputs, heartbeat changes or new frozen statement issues.

The two secondary witness classes give disjoint triples and disjoint quadruples separately. The two tolerances cost K^10 = N^(κ/2), leaving κ/4 for constants after counting. The source estimate uses width K*y, hence K^4, under K*y ≤ D'/4. Occupation on each short interval still takes tracking, displacement, velocity variation and the far bound. C1 is proving source measurability. C2 is partitioning at high speed. C3 needs slab capacities, C4 shifted events, C5 the affine cover, C6 the predictor imports. Full build in progress.

Merged 79c0144b. No umbrella Mathlib imports remain among the Team C proofs. In response to the new orders, the two independently signature-checked OuterNodes terms ready for whole-file testing by the chief are `ChaosF.Proofs.out_far_centred_row χ hχ T pad Cf cf a ha` (OutFarRow) and `ChaosF.Proofs.out_far_centred_ref χ hχ T pad Cf cf a ha` (OutFarRef). The projected virial term for long_regular is `ChaosF.Proofs.lngB_regular (ChaosF.Proofs.lngB_strong ChaosF.Proofs.sv_projected_virial) ζ hζ T pad Cf cf` with LngBRegular, LngBStrong and Section3/Proofs/RegSystemVirial. The latter has been checked here only with the exact virial signature as an input. Both predictor and virial dependencies are still building locally. None of these three is counted in the six.

## 2026-12-24 23:45 UTC — centre estimates, occupation loss and affine chord

Six nodes counted. No new node in this push. Added Section9/Proofs/LngACentreGrid, LngACentreMass, LngBOccLoss, LngCBoxHit and Section7/Proofs/OutAffineChord. These five modules built and all nine declarations checked with #print axioms have only propext, Classical.choice and Quot.sound. No open-node hypotheses or local heartbeat increases in this batch. The affine chord argument assumes a touching branch with nonnegative second derivative. The occupation error fits within N^(-3/5). No new statement issue.

Five more closures passed independent comparison and a separate complete-file Lean build with the following terms. The isolated path reused some prior Section 3 and Level 0 objects, so these are pending the current Lake rebuild and are not included here.

* list_pairs uses `ChaosF.Proofs.lngA_list_pairs T pad Cf cf a ha m₀ m κ hκ`.
* list_forest uses `ChaosF.Proofs.lngA_list_forest T pad Cf cf a ha m₀ m κ hκ`.
* long_regular uses `ChaosF.Proofs.lngB_regular (ChaosF.Proofs.lngB_strong ChaosF.Proofs.sv_projected_virial) ζ hζ T pad Cf cf`.
* long_occupation uses `ChaosF.Proofs.lngB_occupation long_regular ζ hζ T pad Cf cf`.
* bounded_set uses `ChaosF.Proofs.omi_bounded_set m₁` uniformly in the cutoff.

All five had only the three standard axioms in the isolated check. The current build flagged edits during compilation of OmiBounded and LngABoxCost. A second pass is queued. C1 is bounding simultaneous disjoint tuples for the launch tests. C2 is comparing the two exterior cutoffs using pointwise ball counts in the annulus. C3 is proving the strong-group mass bound, then returning to capacities. C4 needs the shift events, C5 the convexity of the sums of top projections, C6 the predictor dependencies. The Section 7 dependency build is still running.

## 2026-12-25 00:10 UTC — four further Section 9 closures

The 00:04 order arrived after the isolated checks and the regular Lake rebuild. The rebuild completed all 10454 jobs, including both full Section 9 node files. The independent check compared the statements and hypotheses with the earlier main, built both files and checked the terms. All eleven Section 9 closures and 94 declarations in the helper batch printed only propext, Classical.choice and Quot.sound. No open-node hypotheses remain in these terms. No heartbeat increases. No new statement issue.

* list_pairs uses `ChaosF.Proofs.lngA_list_pairs T pad Cf cf a ha m₀ m κ hκ`.
* list_forest uses `ChaosF.Proofs.lngA_list_forest T pad Cf cf a ha m₀ m κ hκ`.
* long_occupation uses `ChaosF.Proofs.lngB_occupation long_regular ζ hζ T pad Cf cf`.
* bounded_set uses `ChaosF.Proofs.omi_bounded_set m₁`.
* long_regular, also closed upstream, uses `ChaosF.Proofs.lngB_regular (ChaosF.Proofs.lngB_strong ChaosF.Proofs.sv_projected_virial) ζ hζ T pad Cf cf`.

The chief also closed far_centred_row with `ChaosF.Proofs.out_far_centred_row χ hχ T pad Cf cf a ha` and far_centred_ref with `ChaosF.Proofs.out_far_centred_ref χ hχ T pad Cf cf a ha` on main. This gives 13 closures including those two. Our Section 7 dependency build is still in progress. The change of FrameDefs to import MixedDefs on incoming main was not in the above build. We will recheck after merging.

Added in Section9/Proofs — LngACentreUnion, LngACentreVisit, LngAForest, LngAForestChain, LngAForestGrid, LngAForestLoss, LngAForestMass, LngAForestProb, LngAForestRoot, LngAForestSum, LngAForestTypes, LngALaunchClose, LngALaunchCover, LngALaunchMean, LngALaunchPack, LngALaunchRare, LngALaunchSize, LngALaunchTubeBall, LngAPairs, LngAPartnerCount, LngAPartnerMass, LngAPartnerVisit, LngASlow, LngASlowMass, LngASlowRare, LngASlowTree, LngASourceApprox, LngASourceBound, LngASourceCode, LngASourceCount, LngASourceGrid, LngASourceMeas, LngASourceRound, LngASourceScale, LngASourceUnion, LngASourceVisit, LngBExtPre, LngBExtShell, LngBExtShellScale, LngBExtSplit, LngBOccGlobal, LngBOccHigh, LngBOccShort, LngBOccWindow, LngBOccupation, LngCForestDet, LngCForestTree, LngCLaunchCut, LngCLaunchReach, LngCLaunchSlow, LngCSlowDet, OmiBounded. Updated LngABoxCost, LngAMeet and LngBRegular.

C1 continues the three slow encounter witness counts. C2 is bounding old regular crossings for long_exterior. C3 is finishing the phase-centre count and returns to slab capacity. C4 continues shift events, C5 top projection convexity, C6 predictor imports. Subsequent isolated results will be identified separately as requested.

## 2026-12-25 00:26 UTC — launch_tests, isolated check only

The closing term is `ChaosF.Proofs.lngA_launch_tests T pad Cf cf a ha m`. Import `ChaosF.Section9.Proofs.LngALaunchTests`. This push contains the proof modules for the chief to build and wire. It leaves LongNodes untouched. Thirteen nodes counted pending confirmation of this one.

The isolated whole-file check with the term in LongNodes passed. The node and all 94 helper declarations checked with #print axioms use only propext, Classical.choice and Quot.sound. No hypotheses from open nodes, no heartbeat increases and no new statement issue. The isolated environment used prior dependency objects and the two Part D phase-tail proofs needed by GtSpeed in advance of the full Cap import. The regular Lake rebuild is in progress. An earlier build reported a missing import for Fintype.card_embedding_eq and we added Mathlib.Data.Fintype.CardEmbedding.

The group bound is 40000. The omission constant precedes κ and CR. The ordinary, secondary and strong tubes, launch balls, slow components, all three source witness patterns and the centre count are simultaneous after whole-group closure. The auxiliary `lngA_launch_up` allows larger mc for ready_tested.

Added in Section9/Proofs — LngABallMean, LngABallScale, LngABatch, LngABatchCount, LngABatchProb, LngABatchSum, LngABatchTuple, LngACentreLine, LngAClassify, LngAColourAll, LngAColourBoth, LngAColourGrid, LngAColourMass, LngAColourTest, LngALaunchMain, LngALaunchSpeed, LngALaunchTests, LngALineMass, LngALineRound, LngAMarkExp, LngAMarkField, LngAMarkGrid, LngAMarks, LngASources, LngAWitness, LngAWitnessChain, LngAWitnessCount, LngAWitnessEdge, LngAWitnessEmbed, LngAWitnessGrid, LngAWitnessMass, LngAWitnessPack, LngAWitnessRaw, LngAWitnessScale, LngAWitnessSec, LngAWitnessSupport, LngAWitnessTypes, LngCBallRanges, LngCBatchDet, LngCColourTube, LngCLaunchAbsorb, LngCLaunchBall, LngCLaunchBalls, LngCLaunchCentre, LngCLaunchFibre, LngCLaunchLineScale, LngCLaunchLinear, LngCLaunchNear, LngCLaunchOne, LngCStrongMass.

C1 is combining the list events for ready_tested. C2 is integrating the old-block regular-pair terms for long_exterior. C3 is bounding the catalogue of slab starts before returning to capacities. C4 continues shift events, C5 top projection convexity and C6 the predictor estimates. The Section 7 dependency build is still in progress.

## 2026-12-25 00:37 UTC — ready_tested, isolated check only

Import `ChaosF.Section9.Proofs.LngAReadyTested`. The one-line closing term is `ChaosF.Proofs.lngA_ready_tested T pad Cf cf a ha m₁ κ₀ hκ₀ 𝒵₀ h𝒵`. Proof files only for the chief to compile and wire. Thirteen closures confirmed so far. The local Lake rebuild of LongNodes and OmittedNodes at 7c097ce7 passed with standard axioms on the eleven completed Section 9 nodes.

Added in Section9/Proofs — LngAReadyBox, LngAReadyGrid, LngAReadyLen, LngAReadyLists, LngAReadyPhysical, LngAReadySample, LngAReadyTested, LngCReadySlabs. The isolated whole-file check and independent audit passed. The node and all 11 helper declarations report only propext, Classical.choice and Quot.sound. This check used the actual Part D Cap with the launch dependency rebuild still in progress. Official Lake build pending. No extra hypotheses, heartbeat increases or new statement issues.

The proof uses real k = P.CR * likelihoodScale N as permitted by the statement. The finite catalogue covers each long start and every slab start up to its endpoint. Each event supplies the launch tube bound there. Force events and the all-label box are intersected with the required confidence losses.

C1 handles the deferred integral and C2 the old-block envelope for long_exterior. C3 continues capacity estimates, C4 shift events, C5 top projections and C6 the predictor estimate.

The chief confirmed launch_tests on main at 00:35 UTC as this report was being prepared. Fourteen Team C closures confirmed.

## 2026-12-25 00:45 UTC — long_exterior, isolated check only

Import `ChaosF.Section9.Proofs.LngBLongExterior`. Closing term `ChaosF.Proofs.lngB_long_exterior ζ hζ T pad Cf cf r hr`. Proof files only for the chief to build and wire. Fifteen closures confirmed on main including ready_tested.

The independent audit and isolated whole-file check passed. The node and 39 public helper declarations report only propext, Classical.choice and Quot.sound. No hypotheses on open statements, no increased heartbeat limits and no new statement issues. Official Lake verification of this batch is pending. The local build of OuterNodes stopped because the file changed during the build and is being rerun.

The comparison uses the fixed prefix and the moving set separately. It includes partial old blocks and handles entry ties by integrating over open intervals. One valid constant is 48 * r.C * r.CR + 30 * r.CR + 28, independent of Cs. At the upper endpoint the small internal projection margin is 623/1000000.

Added in Section9/Proofs — LngAExtCompare, LngAExtDeferred, LngAExtIntegral, LngAExtLengths, LngAExtPoint, LngAExtSplit, LngAExtTail, LngAExtTailSum, LngAExtTrack, LngBExtBefore, LngBExtBlock, LngBExtCost, LngBExtCover, LngBExtCross, LngBExtEnvelope, LngBExtFar, LngBExtFarWindow, LngBExtFloor, LngBExtInternal, LngBExtOld, LngBExtProject, LngBExtRegular, LngBExtSpend, LngBExtThree, LngBExtVelocity, LngBExtWindow, LngBLongExterior.

C1 and C2 are adapting the occupation and work bounds to long_inherited. C3 is assembling the slab capacities. C4 continues the shift event estimates, C5 the top projection estimates and C6 the predictor proof.

## 2026-12-25 01:04 UTC — long_score, conditional, isolated check only

Sixteen confirmed closures including long_exterior. Import `ChaosF.Section9.Proofs.LngBLongScore`. The closing term is `ChaosF.Proofs.lngB_long_score Work.signed_score_bumps_unif ζ hζ T pad Cf cf Ce hCe`. The explicit first hypothesis `hwork : Work.ScoreBumpsUnif` matches the complete statement in WorkUnif.lean. The upstream proof is open. This push leaves the frozen file unchanged and does not count long_score as closed.

The isolated copy of the whole file with that explicit hypothesis passed the independent audit. The conditional node and all 16 public helper declarations report only propext, Classical.choice and Quot.sound. No heartbeat increases. The official Lake build of these new modules remains pending. The earlier local Lake build of ready_tested passed, with all 11 public declarations rechecked.

The terminal set uses constant entry time zero. We use Th = N^(1/2) in Work.Data, with 1834/1000000 horizon margin at β = 739/1000. The work estimate gives c = 10 * eta. No other hypotheses or new mathematical statement issues.

Added in Section9/Proofs — LngAInhCube, LngAInhOutside, LngBInhAcc, LngBInhBox, LngBInhData, LngBInhOcc, LngBInhScale, LngBLongScore, LngBScoreData, LngBScoreGain, LngBScoreSet and LngBScoreTime.

Definition move requested for long_compare and inner_pairs. Run.scoreWork is inside Section4/Frame.lean immediately before macro_score. Please move Run.scoreWork to Section4/FrameDefs.lean so the helpers can use the definition without a node-file import.

C1 and C2 continue the sparse regularity fields for long_inherited. C3 continues the capacity argument, C4 shift events, C5 top projections and C6 the path estimates after unclipped.

## 2026-12-25 01:07 UTC — unclipped, isolated check only

Import `ChaosF.Section7.Proofs.PthUnclipped`. The closing term is `ChaosF.Proofs.pth_unclipped P Bs T pad Cf cf χ hP hχ`. Sixteen closures confirmed. This push contains only proofs and the report.

The isolated whole PathNodes file with the term passed the independent audit. No extra hypotheses. The temporary RestartDefs copy used PredDefs in place of PredNodes during the build of the predictor dependencies. PthRows and PthImpulse have also built with Lake. The official PthUnclipped and PathNodes builds remain pending. All ten public path helpers and the node use only propext, Classical.choice and Quot.sound. The three Pth files set backward.isDefEq.respectTransparency false. No heartbeat increases or new statement issues.

Added in Section7/Proofs — PthRows, PthImpulse, PthUnclipped, ArrProbeGlue, OutAffineTop and OutAffineConvex. The latter three modules built in Lake and their four theorems passed the standard axiom check. They establish the shift identity for a matching and the convexity estimate for sums of top projections.

C1 continues the block summation for inner_pairs and C2 assembles sparse data for long_inherited. C3 continues the slab estimates, C4 the shifted probe volume, C5 the affine cover and C6 shift_small.

## 2026-12-25 01:13 UTC — sparse data and slab summation, isolated check only

Sixteen confirmed closures. No new closing term. Added Section9/Proofs/LngAInhCrowd, LngAInhRegOne, LngAInhRegTwo, LngAInhSlab, LngBInhFree, LngBInhGiven, LngBInhSizes, LngBInhSparseData, LngBInhWork and LngCAssemble. All thirteen public results passed isolated checks with only propext, Classical.choice and Quot.sound. Full Lake verification is pending. No heartbeat increases or new statement issues.

`ChaosF.Proofs.lngB_inh_sparse_data hfixed ζ hζ T pad Cf cf r hr` supplies Sparse.Given under the explicit hypothesis `hfixed : Work.FixedUnif`. The slab assembly lemma takes the individual capacity and weight bounds explicitly.

C1 continues the omitted-pair bounds, C2 applies the sparse estimate, C3 specializes slab assembly to shellB, C4 continues the shifted probe volume, C5 the affine cover and C6 shift_small.

## 2026-12-25 01:18 UTC — shift_small and conditional inner_pairs, isolated check only

Sixteen closures confirmed. The independently audited import for shift_small is `ChaosF.Section7.Proofs.PthShiftSmall`. The closing term is `ChaosF.Proofs.pth_shift_small P Bs T pad Cf cf χ hP hχ`. No extra hypotheses. Whole PathNodes checked with the isolated RestartDefs copy importing PredDefs in place of PredNodes. The file sets backward.isDefEq.respectTransparency false.

The independently audited import for inner_pairs is `ChaosF.Section9.Proofs.OmiInnerPairs`. The term is `ChaosF.Proofs.omi_inner_pairs ζ hζ T pad Cf cf a ha r hr (ChaosF.macro_score ζ hζ T pad Cf cf a ha r hr)`. Conditional on macro_score, still open. Whole OmittedNodes checked with its exact instantiated statement as hmacro, using hmacro as the last argument. Run.scoreWork is unfolded in the helper. The relative cutoff error is of order N^(-117239/1000000).

Added Section7/Proofs/PthShiftSmall and Section9/Proofs/OmiInnerPair, OmiInnerCap, OmiInnerIntegral, OmiInnerSum, OmiInnerPartition, OmiInnerGain, OmiInnerPairs and LngCShellAssemble. The latter specializes assembly to shellB given local slab estimates and a weight budget. All sixteen public declarations and both isolated node checks use only propext, Classical.choice and Quot.sound. Full Lake checks pending. No heartbeat increase or new statement issue.

C1 splits regular components, C2 continues the sparse estimate, C3 the local shell capacities, C4 the matching probe, C5 the corrected top projections and C6 path_diff.

## 2026-12-25 01:27 UTC — coef_change, isolated check only

Sixteen closures confirmed. Import `ChaosF.Section7.Proofs.PthCoefChange`. The closing term is `ChaosF.Proofs.pth_coef_change P Bs T pad Cf cf χ hP hχ`. No extra hypotheses. The isolated whole PathNodes file using RestartDefs with PredDefs in place of PredNodes passed the independent audit. Only propext, Classical.choice and Quot.sound for the node and all 29 public declarations checked in this batch. Official PathNodes build pending. No heartbeat changes. PthPathDiff sets backward.isDefEq.respectTransparency false.

The squared estimate is 16 Λ₁² Λ₀ τ h. With c = 1/100 the remaining squared margins after log absorption are 9944 η and 51241 η. The coefficient argument is at L8362–8380 in the current TeX. The reference to L8330–8352 is stale. No change of statement requested.

Added Section7/Proofs/PthCoefChange, PthCoefDev, PthCoefGain, PthCoefSum, PthCoefSupport, PthPathDiff, ArrProbeVolume, OutAffineProjection, OutAffineLabel and Section9/Proofs/LngCShellLocal, OmiRegularSplit. The two affine modules and ArrProbeVolume built in Lake. ArrProbeVolume takes the fixed-family probe volume estimate explicitly. LngCShellLocal requires slab witnesses with budget, capacity and support estimates.

C1 compares the two suffix weights, C2 continues long_inherited, C3 the local capacities, C4 the matching probability, C5 the labelled affine partition and C6 the single-orientation path difference.

## 2026-12-25 01:35 UTC — path_diff and conditional suffix_inner, isolated check only

Sixteen closures confirmed. Import `ChaosF.Section7.Proofs.PthPathCompare`. The closing term is `ChaosF.Proofs.pth_path_diff P Bs T pad Cf cf χ hP hχ`. No extra hypotheses. The proof retains twice the time-weighted direct impulse and adds the past difference only for the backward comparison.

Import `ChaosF.Section7.Proofs.PthSuffixInner` for the conditional term `ChaosF.Proofs.pth_suffix_inner P Bs T pad Cf cf χ hP hχ (propagation P Bs T pad Cf cf χ hP hχ) (suffix_compare P Bs T pad Cf cf χ hP hχ)`. Both dependencies remain open. Checked with their exact instantiated statements as hprop and hcomp. The excluded pairs are preserved and the final exponent is min(u,v/2)/2 for suffix and propagation exponents u and v.

Added Section7/Proofs/PthPathOrientation, PthPathCompare, PthInnerTw, PthInnerGain, PthInnerTransfer and PthSuffixInner. Both whole PathNodes copies passed independent audit using the isolated RestartDefs with PredDefs in place of PredNodes. All ten public declarations and both isolated nodes use only propext, Classical.choice and Quot.sound. Official build pending. The first two files set backward.isDefEq.respectTransparency false. No heartbeat changes or new statement issues.

C1 works on integrating the suffix bound, C2 on encounter entries, C3 on slab capacities, C4 on probes, C5 on the affine partition and C6 on suffix errors.

## 2026-12-25 01:43 UTC — suffix_regular, isolated check only

Sixteen closures confirmed. Import `ChaosF.Section7.Proofs.PthSuffixRegular`. The closing term is `ChaosF.Proofs.pth_suffix_regular P Bs T pad Cf cf χ hP hχ`. No extra hypotheses. The independently audited whole PathNodes file passed with PredDefs in place of PredNodes in scratch RestartDefs. Official build pending. The common ball uses c₂ = 1/(8(1+exp(max 1 Cf))) and 8ρ ≤ R. The resulting scale is ℓ²/τ on each level. The current inner argument is at L8337–8357. No new statement issue.

Added Section7/Proofs/PthRegularFlow, PthRegularGeometry, PthRegularIntegral, PthRegularKernel, PthRegularWeight, PthSuffixError, PthSuffixPoint, PthSuffixRegular, OutAffineVariation and Section9/Proofs/LngBInhEncounter. OutAffineVariation also built with Lake. All nineteen public helpers and the isolated node use only propext, Classical.choice and Quot.sound. No heartbeat changes. PthSuffixError sets backward.isDefEq.respectTransparency false.

C1 handles step integrals, C2 encounter separation, C3 local capacities, C4 probe probabilities, C5 variation estimates and C6 the step marker.

## 2026-12-25 01:46 UTC — step_regular, isolated check only

Sixteen confirmed closures. Import `ChaosF.Section7.Proofs.PthStepRegular`. The closing term is `ChaosF.Proofs.pth_step_regular P Bs T pad Cf cf χ hP hχ`. No extra hypotheses. The independently audited whole PathNodes file passed with PredDefs in place of PredNodes in scratch RestartDefs. Official build pending. The marker gives strict separation above 3R and c′ ≤ 1/8 keeps the physical separation above R. The combined bound has constant 32 max(1, Bs 1). Current references are L8058–8075, L8295–8303 and L8353–8357. No new statement issue.

Added Section7/Proofs/PthStepIntegral, PthStepJoin, PthStepMarker, PthStepPhysical, PthStepPoint, PthStepRegular, PthStepSmall and PthStepTwo. The node and all twelve public helpers use only propext, Classical.choice and Quot.sound. PthStepMarker sets backward.isDefEq.respectTransparency false and sets maxHeartbeats 500000 locally for pth_step_marker.

C1 handles projected visit durations, C2 encounter geometry, C3 slab capacities, C4 matching probes, C5 variation estimates and C6 shell coverage for work_diff.

## 2026-12-25 01:56 UTC — work and encounter integrals, isolated check only

Sixteen closures confirmed. No new node closing term. Added Section7/Proofs/PthWorkCore, PthWorkFine, PthWorkKernel, PthWorkMajorant, PthWorkOccupation, PthWorkProfile, PthWorkShell, PthWorkVelocity, PthWorkVisit and Section9/Proofs/LngBInhEncData, LngBInhEncIntegral, LngBInhEncSep. All 31 public declarations checked with only propext, Classical.choice and Quot.sound. No heartbeat changes. The Section 7 check uses the scratch RestartDefs import adjustment as before.

For work_diff the one-sided comparison uses the closer endpoint and the profile integral on a shell is at most 28z/w. For long_inherited each encounter contributes at least one to the signed test integral. No additional open assumptions on these lemmas. The sparse argument still needs Work.FixedUnif. No new statement issue. C1 handles the coefficient comparison, C2 the encounter sum, C3 slab capacities, C4 probe probabilities, C5 variation estimates and C6 the speed scales.

## 2026-12-25 02:06 UTC — work_diff, isolated check only

Sixteen confirmed closures. Import `ChaosF.Section7.Proofs.PthWorkDiff`. The closing term is `ChaosF.Proofs.pth_work_diff P Bs T pad Cf cf χ hP hχ`. No extra hypotheses. An independent audit checked the frozen signature and the whole scratch PathNodes build. Scratch RestartDefs imports PredDefs in place of PredNodes, and scratch FrozenMeanSwitch imports PredDefs in place of FrozenMeanScoreError. Official build pending. The targeted Lake build stopped at a missing ContactListFinal object in Frame and the ongoing full build also reported a missing Frame object in LongNodes.

Added Section7/Proofs/PthWorkCoef, PthWorkDiff, PthWorkFlow, PthWorkJoin, PthWorkPoint, PthWorkScales, PthWorkScore, PthWorkSlow, PthWorkSum and PthWorkWeight. The work bound has constant 28(8A+4B)H. The two launch margins are 10194η and 311725η. All 44 public work declarations across both batches and the isolated node use only propext, Classical.choice and Quot.sound. PthWorkFlow and PthWorkSlow set backward.isDefEq.respectTransparency false. No heartbeat changes.

Also added Section7/Proofs/ArrProbeDirect applying probe_event_volume directly, and Section9/Proofs/LngBInhEncCentre, LngBInhEncExt, LngBInhEncLevel, LngBInhEncSum. The thirteen public declarations passed the isolated axiom check with the same three axioms. No new statement issue. C1 handles reference projection, C2 encounter pair sums, C3 slab capacities, C4 matching probabilities, C5 variation and C6 the direct force integral.

Orders at 01:58 received before push. Updated total is eighteen nodes wired on main including unclipped and long_score, with long_score still depending on the open uniform work estimate. The path_diff proof is already on this branch, isolated check only. Import `ChaosF.Section7.Proofs.PthPathCompare` and use `ChaosF.Proofs.pth_path_diff P Bs T pad Cf cf χ hP hχ`. The terms for shift_small, coef_change, suffix_regular, step_regular and work_diff are ready for the same check.

## 2026-12-25 02:13 UTC — direct_pair, isolated check only

Eighteen nodes on main per the latest orders. Import `ChaosF.Section7.Proofs.PthDirectPair`. The closing term is `ChaosF.Proofs.pth_direct_pair P Bs T pad Cf cf χ hP hχ`. No extra hypotheses. Independent audit passed for the whole isolated PathNodes file, using PredDefs in place of PredNodes in scratch RestartDefs. Official build pending. At L8300–8334 projection costs 64, the visit window costs 9, and StrongEdges.direct absorbs 576 with c = 1/100. No exceptional pairs are needed.

Added Section7/Proofs/PthDirectForce, PthDirectImpact, PthDirectIntegral, PthDirectPair, PthDirectPoint, PthDirectProjection, PthDirectSum, PthDirectVisit and PthDirectWindow. The 15 public declarations and node use only propext, Classical.choice and Quot.sound. PthDirectIntegral and PthDirectVisit set backward.isDefEq.respectTransparency false. No heartbeat changes.

Added Section9/Proofs/LngBInhSparse, LngBInhEncCount, LngBInhEncPair and LngBInhEncPoint. Nine public declarations passed isolated checks with the same three axioms. The first conjunct of long_inherited takes Work.FixedUnif explicitly. All line-action helpers required here now passed isolated compilation. The full Lake build also reported a missing LnF object in Sparse. No new statement issue. C1 handles long_compare block integration, C2 velocity centres, C3 tube construction, C4 matching probabilities, C5 variation and C6 marking estimates.

## 2026-12-25 02:23 UTC — long_inherited components, isolated check only

No additional node closure. Eighteen on main per orders. The third conclusion follows from `ChaosF.Proofs.lngB_inh_enc_bound hfixed ζ hζ T pad Cf cf r hr` with hfixed of type Work.FixedUnif. The fourth follows from `ChaosF.Proofs.lngB_inh_vel_bound hB ζ hζ T pad Cf cf r hr c₁ hc₁` with hB of type Work.ScoreBumpsUnif. The window estimate retains the nonzero occupation allowance, multiplying κ by the ratio of speeds when changing scale.

Added Section9/Proofs/LngBCompareBlocks, LngBInhEncBound, LngBInhMarkClasses, LngBInhMarkCrowd, LngBInhMarkData, LngBInhMarkFirst, LngBInhMarkScales, LngBInhMarkSetup, LngBInhMarkSmall, LngBInhMarkWindow, LngBInhVelBound, LngBInhVelClaim and LngCShellBox. All 35 public declarations passed the isolated axiom check with only propext, Classical.choice and Quot.sound. No heartbeat changes or new statement issues. C1 handles maximal phase families, C2 phase separation, C3 slab capacities, C4 matching probabilities, C5 variation and C6 the marked count.

## 2026-12-25 02:35 UTC — long_inherited, isolated check only

Eighteen nodes confirmed on main per the latest orders. Import `ChaosF.Section9.Proofs.LngBLongInherited`. The closing term is `ChaosF.Proofs.lngB_long_inherited Work.fixed_bounds_unif Work.signed_score_bumps_unif ζ hζ T pad Cf cf r hr mf c₁ hc₁`. Both uniform work estimates are explicit hypotheses, still open in this checkout. The independent audit passed for all five conclusions and the whole isolated LongNodes file with the two hypotheses. The phase work horizon uses exponent β − 0.240834, at most 0.498166, and the phase count saves N^(-1/80000). The import path via EncCountC and MixedDefs reaches WorkBounds transitively. The proof uses no open result from it implicitly.

Added Section9/Proofs/LngBInhMarkLarge1, LngBInhMarkLarge2, LngBInhMarkTotal, LngBInhPhaseBound, LngBInhPhaseClaim and LngBLongInherited. All ten public declarations and the conditional node use only propext, Classical.choice and Quot.sound. LngBInhMarkLarge2 sets maxHeartbeats locally to 480000. No other heartbeat changes.

Also added Section9/Proofs/LngBCompareAlign, LngBCompareGroup, LngBComparePair, LngBCompareRows and Section7/Proofs/ArrProbeGrid, OutAffineLabelVariation, PthLargeEdge, PthLargeRadius. Seventeen public declarations checked with the same three axioms. PthLargeEdge sets backward.isDefEq.respectTransparency false. No new statement issue. C1 continues the long group bounds, C2 the short-block comparison, C3 shell targets, C4 shifted probes, C5 labelled projections and C6 impact comparison. The full Lake build encountered changed StepNodes and missing PthUnclipped after merging upstream. A fresh build is pending.

A second isolated build with the exact frozen statement and the closing term above passed. Its axiom output contains sorryAx from the two open WorkBounds theorems. With those estimates passed as hypotheses the axiom output is clean.

## 2026-12-25 02:48 UTC — crossing and group contributions, isolated checks only

No additional node closure. Eighteen confirmed on main. Added Section9/Proofs/LngBCompareBlock, LngBCompareCross, LngBCompareExterior, LngBCompareFarCap, LngBCompareLift, LngBCompareLongInside, LngBCompareOldNear, LngBCompareScale, LngBCompareSplit, LngCShellTargets and Section7/Proofs/OutAffineGap, OutAffineRanks, PthLargeSpeed. The 31 public declarations passed isolated compilation and axiom checks with only propext, Classical.choice and Quot.sound. No heartbeat changes or new open hypotheses. No new statement issues. Full build restarted after the dependency changes.

For the reverse comparison the bounded-group virial can use the whole crossing bound per old group since sqrt(q/ε) p ≤ N^(-0.030185). C1 handles that comparison, C2 the forward block bounds, C3 the local tube capacities, C4 shifted probes, C5 convex rank sums and C6 the two-launch price comparison.

### 2026-12-25 02:59 UTC

**Isolated check only** for `long_compare`, conditional on `long_conclusion`. Import `ChaosF.Section9.Proofs.LngBLongCompare` and use `ChaosF.Proofs.lngB_long_compare long_conclusion ζ hζ T pad Cf cf r hr`. An independent auditor checked the statement, the exact universally quantified premise, both estimates, and the whole temporary LongNodes file with that premise explicit. The proof compiled against the refreshed FrameDefs. The whole-file scratch build used the earlier Frame dependency. Full Lake verification pending. Eighteen closures confirmed on main.

Added Section9/Proofs/LngBCompareForward, LngBCompareGain, LngBCompareIntegral, LngBCompareOldInside, LngBComparePoint, LngBCompareReverse, LngBCompareReverseBlock, LngBLongCompare, LngCConclusionBuild, LngCConclusionCore, LngCConclusionDyadic, LngCConclusionHigh, LngCConclusionMarks, and Section7/Proofs/OutAffineConvexRanks. All 18 public declarations and the conditional node checked with only propext, Classical.choice and Quot.sound. No heartbeat changes or new statement issues. C1 bounds the deferred integral by the sum of stopped impulses, C2 counts selected labels on aligned blocks, C3 proves the stopping argument, C4 continues the shifted probe cover, C5 affine variation, C6 the two-launch price comparison.

### 2026-12-25 03:05 UTC

**Isolated check only** for `long_conclusion`. Import `ChaosF.Section9.Proofs.LngCLongConclusion` and use `ChaosF.Proofs.lngC_long_conclusion long_inherited long_push long_moderate ζ hζ T pad Cf cf r hr`. The three indicated statements are explicit hypotheses. The independent auditor checked the exact signatures, the whole temporary LongNodes file, the forest and stopping argument including ties, and the deferred saving min(δ, 1/1000)/2. The conditional node and all 13 public declarations in this batch passed isolated axiom checks with only propext, Classical.choice and Quot.sound. Full Lake build pending. Eighteen closures confirmed on main.

Added Section9/Proofs/LngCConclusionDeferred, LngCConclusionGain, LngCConclusionLow, LngCConclusionScales, LngCConclusionStop, LngCConclusionSum, LngCLongConclusion, LngCPushLevels, LngCPushTime, LngCPushMatch and LngCPushCost. No heartbeat changes or new statement issues. C1 bounds the cost for ForestLists, C2 transfers the partner velocity to launch, C3 groups speeds in a fixed number of intervals to sum the p/logScale cost of PartnerVisit. C4 continues shifted probes, C5 affine variation and C6 the two-launch price comparison.

### 2026-12-25 03:15 UTC

**Isolated check only** for `long_push`. Import `ChaosF.Section9.Proofs.LngCLongPush` and use `ChaosF.Proofs.lngC_long_push long_targets ζ hζ T pad Cf cf r hr`. The sole premise is the full statement of `long_targets`. Independent audit passed for the signatures, whole temporary LongNodes build, axioms, trigger precedence at ties, matching and exponent margins at both endpoints. The count uses 25 fixed speed bins to avoid paying the logarithmic term once per level. Twenty-five closures confirmed on main at 03:14 UTC. The proofs of `long_compare` (02:59) and `long_conclusion` (03:05) are also available for integration.

Added Section9/Proofs/LngCLongPush, LngCModerateBins, LngCPushBinLists, LngCPushBinTest, LngCPushBins, LngCPushCap, LngCPushCount, LngCPushEdges, LngCPushForest, LngCPushForestCost, LngCPushPartnerCost, LngCPushRoots, LngCPushTrigger, LngCPushUnion and LngCPushVelocity. The conditional node and 18 public declarations passed isolated checks with only propext, Classical.choice and Quot.sound. Full Lake verification pending. No heartbeat changes or new statement issues. C1 handles moderate velocity counts, C2 the two-visit estimate, C3 moderate matching and then slab capacity. C4 continues matching probabilities, C5 affine variation and C6 propagation estimates.

### 2026-12-25 03:24 UTC

**Isolated check only** for `long_moderate`. Import `ChaosF.Section9.Proofs.LngCLongModerate` and use `ChaosF.Proofs.lngC_long_moderate long_targets ζ hζ T pad Cf cf r hr`. Sole remaining premise is the exact statement of `long_targets`. Independent audit passed for the statements, full temporary LongNodes file, logarithmic summation and the two-visit estimate. The latter uses the factor 8 for the half-separation and 2 for the recorded path length. The worst per-path exponent at β = 739/1000 is −18127/4000000 with δ ≤ 1/1000 and κ ≤ 1/1000000. No statement issues or heartbeat changes. Twenty-five confirmed closures on main.

Added Section9/Proofs/LngCLongModerate, LngCModerateCap, LngCModerateContacts, LngCModerateCost, LngCModerateCover, LngCModerateMatch, LngCModeratePartnerCost, LngCModeratePath, LngCModerateRecord, LngCModerateSplit, LngCModerateSum, LngCModerateTwo, LngCModerateTwoCost, LngCModerateVelBin, LngCModerateVelocity and Section7/Proofs/ArrProbeUniform, OutAffinePartition, PthLargeRow. The conditional node and 23 public declarations checked with only propext, Classical.choice and Quot.sound. The full build started before the new PeFinal dependency in Section3/Mixed and failed there. A new build is queued. C1–C3 continue the slab capacities and long targets, C4 the shifted probe law, C5 accumulated variation, C6 launch speed bounds.

### 2026-12-25 03:40 UTC

**Isolated check only** for `probe_disjoint`. Import `ChaosF.Section7.Proofs.ArrProbeDisjoint` and use `ChaosF.Proofs.arr_probe_disjoint P hP Bs T pad Cf cf κ hκ n`. No open premises. Independent audit checked the frozen statement, whole temporary ArrayNodes file, reversal of the pair, mark update, measurable majorants for arbitrary Q, constants and k = 0. Rechecked the whole file after switching ArrProbeUniform to ChaosF.MathlibImports. Twenty-five confirmed closures on main.

Added Section7/Proofs/ArrProbeCoarseMeas, ArrProbeDensity, ArrProbeDiameter, ArrProbeDisjoint, ArrProbeFineGrid, ArrProbeFineMeas, ArrProbeLift, ArrProbeMotion, ArrProbeScales, ArrProbeSets, ArrProbeTuple, ArrProbeWindow, OutAffineBand, OutAffineControl, OutAffineElapsed, PthCompareJoin, PthLargeDev, PthLargeScale and PthLargeTransfer. Only propext, Classical.choice and Quot.sound for the node and 26 public declarations. No heartbeat changes. The transfer helper requires the direct radius floor for the speed estimate. C1–C3 continue the long slab and target estimates, C4 weighted spatial shells, C5 dyadic slicing of convex projections, C6 splitting the two weights in suffix_compare.

**Statement issue for weighted_impulse**. Please add `0 ≤ B` to the ball hypotheses, as in the application. Without it the uniform bound on D at L6723–6743 fails. Take r₀ = W₀ = 1, n = a³ equal weights 1/n at stationary grid points of spacing 4 in a cube of side 4a, B = 1/n − 1. Below radius 2 a ball holds at most one point and at radius ≥ 2 the claimed mass bound exceeds 1. The inverse-square sum at the origin is at least (1 + 7a)⁻² but W₀ + B/r₀² = 1/n. This contradicts the deterministic shell estimate for arbitrarily large a at fixed N. It does not by itself disprove the final probability inequality.

### 2026-12-25 03:52 UTC

**Isolated check only** for `suffix_compare`. Import `ChaosF.Section7.Proofs.PthSuffixCompare` and use `ChaosF.Proofs.pth_suffix_compare P Bs T pad Cf cf χ hP hχ (large_displacement P Bs T pad Cf cf χ hP hχ) (omitted_suffix P Bs T pad Cf cf χ hP hχ) (omitted_step P Bs T pad Cf cf χ hP hχ) (propagation P Bs T pad Cf cf χ hP hχ) (marker_excess P Bs T pad Cf cf χ hP hχ) (mult_excess P Bs T pad Cf cf χ hP hχ)`. These six arguments are the remaining explicit hypotheses. The independent audit passed on the frozen conclusion and premises, the whole temporary PathNodes file, threshold order and arithmetic. The conditional theorem uses only propext, Classical.choice and Quot.sound. The wired copy also has sorryAx from those six nodes. No new statement issues or heartbeat changes. Twenty-five confirmed closures on main.

Added Section7/Proofs/PthSuffixCompare, PthCompareBudget, PthCompareCard, PthCompareClaims, PthCompareDirect, PthCompareFinish, PthCompareGain, PthCompareParts, PthComparePoint, PthComparePositive, PthCompareRow, PthCompareSelect, PthCompareSplit, PthCompareSum, PthCompareSymm, PthCompareTerms, PthCompareUnpack, PthCompareWork, ArrWeightedBall, ArrWeightedShell and OutAffineDyadic. The 58 public declarations checked with standard axioms. The weighted geometry lemmas assume B ≥ 0. C1 and C2 assist the annulus and row estimates, C3 the slab capacities, C4 the weighted impulse, C5 the affine cover and C6 the velocity comparison for refined_pointwise.

### 2026-12-25 04:02 UTC

**Isolated check only** for `refined_pointwise`. Import `ChaosF.Section7.Proofs.PthRefinedPointwise` and use `ChaosF.Proofs.pth_refined_pointwise P Bs T pad Cf cf χ hP hχ`. No open premises. Independent audit passed on the frozen statement, quantifier order, mathematics, dependencies and whole temporary PathNodes file. The node and 15 public declarations have only propext, Classical.choice and Quot.sound. No option changes or new statement issues. Twenty-five confirmed closures on main.

Added Section7/Proofs/PthRefAnnulus, PthRefControl, PthRefDevBound, PthRefFar, PthRefForce, PthRefIntegral, PthRefNear, PthRefPair, PthRefRow, PthRefVelocity and PthRefinedPointwise. The stronger helper `pth_refined_strong` permits any nonnegative e in place of L.sq. We use e = 0 for propagation. The annulus costs up to 32 times the near price and the physical difference up to 160. The full-field subtraction is already in farImp. Far pairs use the matrix estimate. Omitted pairs use annulus separation and miss. C1, C2 and C6 proceed with near edges, scales and symmetry for propagation, C3 with slab capacities, C4 with weighted impulse and C5 with the affine cover. The full build encountered changed dependencies in Mixed, RestartDefs, OmittedNodes and MidNodes. Rebuild in progress.

### 2026-12-25 04:12 UTC

**Isolated check only** for `propagation`. Import `ChaosF.Section7.Proofs.PthPropagation` and use `ChaosF.Proofs.pth_propagation P Bs T pad Cf cf χ hP hχ (omitted_miss P Bs T pad Cf cf χ hP hχ) (omitted_third P Bs T pad Cf cf χ hP hχ)`. These two arguments are the remaining explicit hypotheses. The conditional proof and all 27 public declarations use only propext, Classical.choice and Quot.sound. The whole temporary PathNodes copy also reports sorryAx for the wired node through these two inputs. Independent audit and rerun passed. No option changes or new statement issues. Twenty-five confirmed closures on main.

Added Section7/Proofs/PthPropagation, PthPropAlong, PthPropApply, PthPropEstimate, PthPropExclude, PthPropGain, PthPropGraph, PthPropMatrixScale, PthPropNear, PthPropOriented, PthPropPoint, PthPropScale, PthPropSymm, PthPropTerms and PthPropTime. The stronger pointwise estimate with zero slack avoids the extra positive triple sum. The exterior exponent 179253/2000000 is below 90315/1000000. The repeated near edge has multiplicity two. C1, C2 and C6 work on capped rows, reference cutoffs and the speed exclusion for mark_dev_outer. C3 continues the slab estimates, C4 weighted impulse and C5 affine cover.

### 2026-12-25 04:21 UTC

**Isolated check only** for `mark_dev_outer`. Import `ChaosF.Section7.Proofs.PthMarkDevOuter` and use `ChaosF.Proofs.pth_mark_dev_outer P Bs T pad Cf cf χ hP hχ`. No extra hypotheses. The temporary whole PathNodes copy and independent audit passed. Only propext, Classical.choice and Quot.sound for the node, all 15 new declarations and the generalized force estimate. No new statement issues or option changes. Twenty-five closures confirmed on main.

Added Section7/Proofs/PthMarkAnnulus, PthMarkCap, PthMarkControl, PthMarkCount, PthMarkDevOuter, PthMarkMiss, PthMarkPair, PthMarkPrice, PthMarkRow, PthMarkScalar and PthMarkSecant. Updated PthRefForce to expose the arbitrary-radius decomposition. Reran the whole isolated file with the old refined_pointwise term successfully. For a far pair above the kernel cap, D³ = q implies the impact radius is at most 2D, so the slow exclusion bounds its price. C1, C2 and C6 continue large_displacement with the base scale, reference paths and price witness at a fixed launch. C3 continues slab estimates, C4 weighted impulse and C5 affine cover.

### 2026-12-25 04:30 UTC

**Isolated check only** for `large_displacement`. Import `ChaosF.Section7.Proofs.PthLargeDisplacement` and use `ChaosF.Proofs.pth_large_displacement P Bs T pad Cf cf χ hP hχ`. No extra hypotheses. Independent slot rerun of the whole temporary PathNodes file passed. The node and all public helper checks reported only propext, Classical.choice and Quot.sound. No heartbeat changes or statement issues. PthLargeVelocity uses the backward transparency setting. Twenty-five closures confirmed on main.

The single-launch velocity bound supplies a price witness on the tested array. The base term gains 37320 eta. The three strong-edge tests in both orientations cost at most six times tiny per shell. The final exponent is c₁/2. Added Section7/Proofs/ArrLargeWork, PthLargeBad, PthLargeBaseSmall, PthLargeBoth, PthLargeBudget, PthLargeDirect, PthLargeDisplacement, PthLargeFixed, PthLargeFlow, PthLargeGain, PthLargeMargin, PthLargePrice, PthLargeRegular, PthLargeScore, PthLargeSum, PthLargeThird, PthLargeVelocity and PthLargeWork. Also added ArrWeightedPotential for the weighted impulse variance. C1, C2, C4 and C6 next work on the omitted paths, including the time windows, scale estimates and tube inequalities. C3 continues the slab estimates and C5 the affine segment construction.

### 2026-12-25 04:46 UTC

**Isolated check only** for `omitted_suffix`. Import `ChaosF.Section7.Proofs.PthOmittedSuffix` and use `ChaosF.Proofs.pth_omitted_suffix P Bs T pad Cf cf χ hP hχ`. No additional hypotheses. Whole temporary PathNodes and independent rerun passed. During the full rebuild I copied the isolated dependency files to avoid reading oleans during their replacement. The node and all 47 public declarations use only propext, Classical.choice and Quot.sound or no axioms. No option changes or statement issues. Twenty-five closures confirmed on main.

For each tube take the largest fine radius with individual weight above the density term. Monotonicity gives one sparse count for all radii. After deleting those pairs on both arrays, the full-window tube estimate suffices, with no relative-speed restriction. Transport preserves the omitted paths and controls their speed budget. The retained estimate uses p₊ τ³ ≤ 2 N^(-0.02) p h and leaves exponent 1/100. Added Section7/Proofs/ArrOmitIntegral, ArrOmitKernel, ArrOmitMass, ArrOmitTube, ArrOmitWindow, PthOmitAll, PthOmitCap, PthOmitConclusion, PthOmitConstants, PthOmitCover, PthOmitGain, PthOmitGroup, PthOmitLaunchSum, PthOmitMass, PthOmitPoint, PthOmitRadii, PthOmitRetained, PthOmitScale, PthOmitSelect, PthOmitSparse, PthOmitSum, PthOmitSymm, PthOmitTransport, PthOmitTube and PthOmittedSuffix. Also added OutAffineSegment for the endpoint chord and its speed bound. C1 and C2 next take target counts and secant columns, C4 and C6 the path cover and step scales, C3 slab estimates and C5 barycentres.

### 2026-12-25 05:04 UTC

**Isolated check only** for two unconditional proofs. Import `ChaosF.Section7.Proofs.PthOmittedStep` for both.

- `omitted_step` takes `ChaosF.Proofs.pth_omitted_step P Bs T pad Cf cf χ hP hχ`.
- `omitted_miss` takes `ChaosF.Proofs.pth_omitted_miss P Bs T pad Cf cf χ hP hχ`.

The two individual whole-file tests and the independent audit with both terms inserted in the same temporary PathNodes file passed. Both nodes and all 41 public declarations use only propext, Classical.choice and Quot.sound. No option changes, extra hypotheses or statement issues. Twenty-five closures confirmed on main.

A common symmetric deletion covers the omitted physical and reference paths. Each retained force equals the Coulomb kernel at separation at least h. Summing its secant bound in launch-centred columns and using the omitted speed budget leaves a gain of 1/100. Added Section7/Proofs/ArrStepBound, ArrStepCover, ArrStepDev, ArrStepPhysical, PthOmittedStep, PthShortBall, PthShortCenters, PthShortColumnScale, PthShortConstants, PthShortCost, PthShortDeletion, PthShortDrop, PthShortDyadic, PthShortFine, PthShortGain, PthShortGeometry, PthShortIntegral, PthShortKernel, PthShortLog, PthShortPair, PthShortPoint, PthShortReference, PthShortRetained, PthShortScale, PthShortSymm and PthShortVisits. C1 next handles marker scales, C2 product differences and C6 flow stability. C3 continues slab bounds, C4 weighted impulse and C5 the affine cover.

### 2026-12-25 05:17 UTC

**Isolated check only** for `mult_excess`. Import `ChaosF.Section7.Proofs.PthMultExcess` and use `ChaosF.Proofs.pth_mult_excess P Bs T pad Cf cf χ hP hχ`. No extra hypotheses. Both the coordinator and independent auditor checked the full temporary PathNodes file. The node and all 28 public helper checks used only propext, Classical.choice and Quot.sound. No heartbeat changes or statement issues. PthMultVelocity uses the backward transparency setting. Thirty closures confirmed on main per the 05:09 orders. The next batch prioritizes omitted_third alongside the marker estimates. The two omitted-target terms were pushed at 94ed276d.

The empty deletion suffices. A changed factor forces a large row entry on one launch. The inverse-square occupation bound gives Chg with 64 there and regularity gives Chg with 256 at the charging launch. MultSums.count alone saves at least 30000 eta on retained witnesses. Transported omitted witnesses use Tubes.coarse at exponents −340000 and −80000 in eta units. The final exponent is 1/100. Added Section7/Proofs/PthExcessFlow, PthExcessProducts, PthMultBoth, PthMultBudget, PthMultCoarse, PthMultCount, PthMultDwell, PthMultExcess, PthMultFixed, PthMultHit, PthMultHitsCost, PthMultKernel, PthMultOmitted, PthMultScale, PthMultTransfer, PthMultTubeScale, PthMultVelocity and PthMultWitness, including the product and local-flow helpers for marker_excess. C1, C2 and C6 next handle marker rates, localized Lipschitz bounds and direct edge geometry. C3 continues slab bounds, C4 weighted impulse and C5 the affine cover.

### 2026-12-25 05:35 UTC

**Isolated check only** for `omitted_third`. Import `ChaosF.Section7.Proofs.PthOmittedThird` and use `ChaosF.Proofs.pth_omitted_third P Bs T pad Cf cf χ hP hχ`. No extra hypotheses. The independent audit verified the frozen signature, whole temporary PathNodes file check, transfer and rates. The node and 47 declaration checks used only propext, Classical.choice and Quot.sound. No heartbeat changes or statement issues. PthThirdPacking and PthThirdVelocity use the backward transparency setting. Thirty closures confirmed on main.

The dense part caps Tw at τ²/N^0.019. The weighted tube estimate and StepList.missplus give a gain of 500 eta before logarithms. Above that cap the encounter yields a sparse shell on both launches, with the factor 2048 absorbed by N^0.001. The closest eligible third label for each fine pair supplies the packing bound. The symmetric deletion leaves the original miss decomposition unchanged. The final exponent is 1/10000. Added Section7/Proofs/PthExcessLocal, PthExcessRates, PthOmittedThird, PthThirdCatalogue, PthThirdClosest, PthThirdCollapse, PthThirdColumn, PthThirdConstants, PthThirdContact, PthThirdCost, PthThirdCount, PthThirdDeletion, PthThirdDense, PthThirdDenseBudget, PthThirdDenseScale, PthThirdDenseSum, PthThirdDrop, PthThirdDwell, PthThirdGain, PthThirdPacking, PthThirdRetained, PthThirdSparseScale, PthThirdSplit, PthThirdTransfer, PthThirdVelocity. C1 takes slow marker rates, C2 the weighted direct integral and C6 the contact time gap. C3 continues slab estimates, C4 weighted impulse and C5 affine cover.

### 2026-12-25 06:01 UTC

**Isolated check only** for `marker_excess`. Import `ChaosF.Section7.Proofs.PthMarkerExcess` and use `ChaosF.Proofs.pth_marker_excess P Bs T pad Cf cf χ hP hχ`. Pair with `ChaosF.Section7.Proofs.PthOmittedThird` from ebf80284 and `ChaosF.Proofs.pth_omitted_third P Bs T pad Cf cf χ hP hχ`. No extra hypotheses. The coordinator and independent auditor verified the whole temporary PathNodes file with both terms inserted, including all 22 theorem axiom checks. These and all 69 public marker helper checks used only propext, Classical.choice and Quot.sound. No heartbeat increases or statement issues. PthExcessGap and PthExcessIdentity use the backward transparency setting. Forty-two closures confirmed on main.

Empty deletion suffices. Localized Lipschitz control needs a 4R encounter on one launch, transferred to 5R on both. Coarse, slow and covered omitted contributions use the tube and visit bounds. The regular inner term uses refined_strong. The outer estimate removes the direct interaction from the annulus sums and integrates it with the time weight using the contact gap and inverse-linear dwell estimate. MarkSums.edge pays the resulting logarithmic loss. The final gain is 1/60000. Added Section7/Proofs/PthExcessAggregate, PthExcessBase, PthExcessBoth, PthExcessBound, PthExcessBudget, PthExcessClean, PthExcessClear, PthExcessCoef, PthExcessCombine, PthExcessDirect, PthExcessDwell, PthExcessEdge, PthExcessField, PthExcessFixed, PthExcessForce, PthExcessGap, PthExcessHit, PthExcessIdentity, PthExcessInner, PthExcessNear, PthExcessOmittedBudget, PthExcessOuter, PthExcessOuterOne, PthExcessPrice, PthExcessPrimitive, PthExcessRange, PthExcessRegular, PthExcessRow, PthExcessScalar, PthExcessScales, PthExcessShells, PthExcessSlow, PthExcessSmall, PthExcessSum, PthExcessSupport, PthExcessTerms, PthExcessTransfer, PthExcessVisits, PthExcessWeight, PthMarkerExcess. C1, C2 and C6 next support C3 on long targets, partner estimates and level decompositions. C3 continues slab estimates, C4 weighted impulse and C5 affine cover.

### 2026-12-25 06:18 UTC

**Isolated check only** for `affine_cover`. Import `ChaosF.Section7.Proofs.OutAffineCover` and use `ChaosF.Proofs.out_affine_cover n`. No extra hypotheses. Coordinator and independent auditor checked the whole temporary OuterNodes file with this term. Other open nodes retain their original warnings. The node, 30 new declarations and 29 imported affine helpers use only propext, Classical.choice and Quot.sound. No heartbeat increases or statement issues. Forty-three closures confirmed on main per the 06:01 orders. The last PathNodes proof was sent at 64ff3b1d.

The induction takes m = n and handles every smaller subsystem with the same constants. Six corrected coordinate projections about the affine barycentre flight give a convex maximum. On its high bands the variations of the ranks control labelled displacements. Splitting at a coordinate gap keeps the two sides at least d apart and costs at most d/h more exterior impulse. The low sublevel has a single chord per particle, whose speed is bounded by a true speed. Added Section7/Proofs/OutAffineBary, OutAffineConstants, OutAffineCover, OutAffineDrift, OutAffineExternal, OutAffineGeom, OutAffineHigh, OutAffineJoin, OutAffineLow, OutAffineMulti, OutAffinePeak, OutAffineProfile, OutAffineRecurse, OutAffineShift, OutAffineSplit, OutAffineStep, OutAffineSub, OutAffineSystem. C1 and C2 continue target sampling and time estimates, C3 the shell capacity, C4 the two-point impulse variance, C5 and C6 the time and counting parts of long_allowance.

### 2026-12-25 06:41 UTC

**Isolated check only** for `long_allowance`. Import `ChaosF.Section7.Proofs.OutAllowance` and use `ChaosF.Proofs.out_long_allowance_of ChaosF.Proofs.ws_signed_all T pad Cf cf a ha r hr`. No remaining hypotheses. Coordinator and independent auditor verified the whole temporary OuterNodes file with this term and the signed work proof from Section 3. Other open nodes retain their warnings. This theorem and all 69 public declarations checked below used only propext, Classical.choice and Quot.sound. Local 600000 heartbeats in LngCTargetCross and LngCTargetFirstShell. No new statement issues. Forty-five closures confirmed on main. The ongoing local full build missed imports of ArrProbeDisjoint and PthOmittedThird added after the build started.

The inner touched count is summed with a factor two from the time partition. The auxiliary and outer indexing bounds give the same coefficient 3 + 4C. Added Section7/Proofs/OutAllowance, OutAllowanceCard, OutAllowanceSum, OutAllowanceTime, ArrWeightedConvolution, ArrWeightedInstant, ArrWeightedLaw, ArrWeightedVariance. The latter four establish both instantaneous bounds for the weighted impulse. Added Section9/Proofs/LngCShellCapList, LngCShellMax, LngCShellPiece, LngCTargetAtt, LngCTargetCarrier, LngCTargetCollect, LngCTargetCross, LngCTargetEnlarge, LngCTargetFirstShell, LngCTargetFirstSlab, LngCTargetGap, LngCTargetList, LngCTargetMass, LngCTargetMean, LngCTargetMesh, LngCTargetOne, LngCTargetPartition, LngCTargetPortion, LngCTargetRare, LngCTargetSample, LngCTargetSampleCost, LngCTargetShell, LngCTargetSlab, LngCTargetSpeeds, LngCTargetTrack, LngCTargetUnion, LngCTargetWidth, LngCTargetWindow. These include shell selection, time partition, sampling and the separation of final and exceptional lists. The sampling still assumes the weighted tube estimate with a smaller loss. No closure claimed for long_targets, long_tubes or weighted_impulse. C1 and C6 continue the first list width and cardinality, C2 the earlier contact split, C3 the shell capacity, C4 the time-integrated second moment and C5 outer estimates using the affine cover.

### 2026-12-25 06:59 UTC

**Helper batch only.** 46 of 75 confirmed on main. No new node claimed. `ChaosF.Proofs.lngC_target_assembly` in LngCTargetAssembly gives the full conclusion of `long_targets` from Work.ScoreBumpsUnif, the exact statements of `long_partners` and `late_sources`, and the following auxiliary estimate still to prove. For every cutoff ζ, T pad Cf cf and positive run constants r we need `lngC_TargetTubes ζ T pad Cf cf r`.

```lean
def lngC_TargetTubes (ζ : ℝ → ℝ) (T pad Cf cf : ℝ) (r : RunConst) : Prop :=
  ∃ m₁ : ℕ, ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ P : Pm, P.Big m₁ κ₀ ∅ → ∀ Cs : ℝ, 0 < Cs →
    ∃ N₀ : ℕ, ∀ E : Env, E.ζ = ζ → E.T = T → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
    ∀ (R : Run N) (Z : ℝ → Config N) (te : ℝ) (g : ℕ) (D : Block N),
      Over pad Cf cf r E R Z te g D → Ready P D T pad Cf cf E.f →
      ∀ H : Entries N, IsHistory D H → ∀ n t, Prefix D H Cs n t →
        ∃ Q : Pm, Q.Lv N = sc (P.κ/1000) N ∧ lngC_GridTubes D H t Q m₁

def lngC_GridTubes {N : ℕ} (D : Block N) (H : Entries N) (t : ℝ) (Q : Pm) (m : ℕ) : Prop :=
  ∀ z ∈ Icc (1 / 100 : ℝ) (261 / 1000 + xD), ∀ l : ℕ, let U := 2 ^ l * (sc xr N / 4)
    U ≤ (N : ℝ) ^ (5 : ℝ) → lngC_Tubes Q m D H t z U

def lngC_Tubes {N : ℕ} (Q : Pm) (m : ℕ) (D : Block N) (H : Entries N) (t z U : ℝ) : Prop :=
  ∃ (k : ℕ) (τ : Fin k → VisitTest) (ω : Fin k → ℝ),
    (∀ e, 0 ≤ ω e ∧ lngC_ShellTubeOk (N := N) Q z U m (τ e)) ∧
    ∑ e, ω e ≤ Q.Lv N * (D.k * (charge N / D.ε) * sc z N / min 1 U) ∧
    ∀ i, i ∉ D.O → ∀ a ∈ Icc 0 t, ∀ b ∈ Icc a t, b ≤ entry D H i →
      shellB D H U a b i ≤
        ∑ e ∈ Finset.univ.filter (fun e => ∃ u ∈ Icc a b, lngC_ShellTubeHit Q D U i (τ e) u), ω e
```

The smaller loss is needed in all three occurrences of Lv for the weighted construction, including the weight sum. Sampling incurs a logarithmic factor, and multiplying the cardinality by the slab length and enlarged speed cancels the z factor. The original Lv already spends the full allowance in FinalList.mass. We plan to prove both estimates from one construction allowing Q.Lv between N^(κ/1000) and P.Lv, while keeping Ready P throughout. The available tube_count and ball_visits count random launch points after deletion. Here we need deterministic weighted coverage of shellB on every subinterval before entry on the actual growing history. Section 3 capacity and weighted_tubes have the related construction on the shorter horizon. No frozen change requested.

Added Section9/Proofs/LngCShellFloor, LngCTargetAssembly, LngCTargetBin, LngCTargetBins, LngCTargetBlock, LngCTargetCentres, LngCTargetEarlier, LngCTargetFirstLevel, LngCTargetFirstOne, LngCTargetFirstWidth, LngCTargetHeavy, LngCTargetLarge, LngCTargetLast, LngCTargetLevel, LngCTargetPairCost, LngCTargetPairPool, LngCTargetPairs, LngCTargetParent, LngCTargetPrior, LngCTargetRegularCases, LngCTargetSlow, LngCTargetWitness and Section7/Proofs/ArrWeightedTime. Strengthened LngCTargetCollect to preserve a spare factor N^(-κ) in separation for pooling adjacent levels. The first sampling list stops at attainment, the second starts after the required gap. The proof counts both visits in a fixed finite set of bins. All 47 public declaration checks used only propext, Classical.choice and Quot.sound. No heartbeat changes. Preliminary slot checks only. C1 and C2 next handle large and small speed capacity estimates, C3 the floor boxes, C4 the weighted impulse, C5 the outer tests and C6 the target geometry for capacity.

### 2026-12-25 07:21 UTC

**Helpers for the weighted tubes and the two Section 7 tracks.** 46/75 confirmed on main. No new node claimed. Preliminary slot elaboration, 42 public axiom checks, all using only propext, Classical.choice and Quot.sound. Local maxHeartbeats 600000 in lngC_cap_bundle and 640000 in lngC_cap_q. The whole-library build continues.

Added Section9/Proofs/LngCCapAppend, LngCCapBundle, LngCCapChoose, LngCCapCrude, LngCCapData, LngCCapDefs, LngCCapFam, LngCCapNum, LngCCapPath, LngCCapQ, LngCCapResolution, LngCCapSlab, LngCCapSmall, LngCCapSource, LngCCapSplit, LngCCapVelocity, LngCShellFlight and LngCShellFloorHit. The single-slab estimate uses cur D H u. In the pooled integral, lngB_members_prefix identifies it with Sparse.members (before D H n) (entry D H) u at every 0 ≤ u < t. The positive boxes use the target maximizing the impulse stopped at entry. For the fast regime, lngC_cap_q takes rf_rowStmt, Work.SignedUnif and Work.FixedUnif, all available, and separates the row bounds at the endpoints from those on the central slabs. It requires Cg * logScale N ^ mg ≤ sc δ N. We choose δ using a logarithmic power so the condition on Q.Lv will also be logarithmic. The slow regime still needs the localized estimate of L10522–10602. No frozen change requested.

Added Section7/Proofs/ArrWeightedIntegral and OutGroupMerge. ArrayNodes has one final assembly, array_tests, which needs common events and deletion sets. For weighted_impulse the integrated replacement bound is proved, the expected supremum and concentration remain. OuterNodes has three assemblies, aux_lists, long_lists and inner_step_list. The group_tubes speed-weighted partition estimate and contact tests still need proofs. C1 continues the logarithmic margin, C2 the slow regime, C3 the fast windows, C4 the dyadic maximal estimate, C5 the group impulse partition, C6 the boundary estimates.

### 2026-12-25 07:30 UTC

**Fast regime of long_tubes.** Preliminary slot checks only, 46/75 confirmed. The theorem lngC_cap_fast_unif ζ hζ T pad Cf cf r hr z₀ hz₀ proves coverage for logScale N ^ 4 * sc eW N ≤ U, using the requested hypothesis C * logScale N ^ m ≤ Q.Lv N. It needs no open node. The slow regime remains. The auditor checked that the regular launch speed in Block.Ready.ref.speed controls the speeds in group_tubes. No frozen change requested.

Added Section9/Proofs/LngCCapFast, LngCCapFastUnif, LngCCapHigh, LngCCapLog, LngCSlowBump, LngCSlowLog and Section7/Proofs/ArrWeightedContinuous, ArrWeightedDyadic, ArrWeightedMax, OutGroupPartition, OutGroupPieces, OutGroupSpeed. All 27 public declarations checked with only propext, Classical.choice and Quot.sound. No heartbeat changes. C1 continues the scalar test, C2 the history level, C3 bounded overlap, C4 the two-time measure bound, C5 the affine cover on a group and C6 the velocity projection.

### 2026-12-25 07:49 UTC

**Correction requested for long_ext_disp.** ExteriorImpulseBounds permits exceptional receivers. The conclusion applies to every i in S₁, including the exceptional set. On both longer scales and at both endpoints of the β range, in units of eta, q/d² has exponent −219462, D p^(1/3) has −299895, and p q/d² has −119147. Thus (p q/d²)/(h+a0) is N^(100315 eta)/(1+N^(-80433 eta)+N^(-k eta)), with k=121 on the outer and 14321 on the auxiliary step.

Paper counterexample from the independent audit. For a fixed good environment with T positive use the outer step [0,h], S₁=univ, J empty, c₀=1/100, m₁=1, Cl=2, ml=0. Launch at rest from N^(2/25) e₁ and j N³ e₁ for j=1,...,N−1. Repulsive energy in the normalization with pair potential q/r is O(N^(-2)), below the 1/N barrier at separation one, so the path is global and collision free. The mutual acceleration on the step is O(N^(-6)). By unit mass and tails, the first reference field is (1+o(1)) N^(-4/25) e₁ uniformly and the others are O(N^(-6)). Both directional errors are O(h² N^(-4/25)) ≪ N^(-c₀)d. The contact components are singletons, the ball tests and derivative rows hold by separation, speeds are small and miss vanishes. The impulse square sum is O(h² (N^(-8/25)+N^(-11))) ≪ h. ExteriorImpulseBounds allows the first label alone to be exceptional, but its displacement at h is asymptotic to h² N^(-4/25)/2, too large by a factor of order N^(59462 eta).

Please replace the aggregate impulse premise by the following premise after ∀ i ∈ S₁, as needed by contact_exterior_displacement_bound (TeX L586–594, 3601–3616, 6268–6275, 6406–6421).
```lean
(∀ t ∈ Icc I.a I.b,
  ‖impulseVec I.h (I.from' back) t
    (fun u => outRow (outForce χ E.ζ (E.ε N) I.d) E.f u
      (I.ref E Z back u) Finset.univ i)‖ ≤
    Cl * logScale N ^ ml * (I.h * a0 I.d N)) →
```
Assembly can delete the exceptional sets in both directions at cost O_L(p) before applying the result. No change requested for gap_tests. LongLists.capped_r uses retained centers, and StepList.capped at d can use S4.capped_kernel_rows.

**C6 assembly review.** inner_step_list comes closest, with S4.inner_lists, a new missplus trimming on the frozen list, capped_kernel_rows, and the pointwise field via the Section 4 displacement argument. inherited_set needs the shorter chain on the intersection, two square_inherit_proof applications, the power comparisons and the transfer of separation. aux_lists and long_lists still depend on the preceding product, contact, isolation and miss tests. long_ext_disp reduces to assembly after the correction above. group_tubes now has a physical cover conditional on the summed exterior impulse. long_contacts still needs an adapter to the true tubes for J outside U.

**Helpers only, 46/75 confirmed.** Preliminary slot compilation and 81 public axiom checks, all only propext, Classical.choice and Quot.sound. No heartbeat changes in these files. No additional open node assumptions. Added Section7/Proofs/ArrWeightedEncounter, ArrWeightedRow, ArrWeightedTwoBall, OutGroupCover, OutGroupMany, OutGroupOne, OutGroupSystem, OutGroupUniform. Added Section9/Proofs/LngCSlowBoth, LngCSlowCont, LngCSlowCrowd, LngCSlowDefs, LngCSlowDiff, LngCSlowForce, LngCSlowGeometry, LngCSlowLevel, LngCSlowMajor, LngCSlowOne, LngCSlowPack, LngCSlowPair, LngCSlowPenalty, LngCSlowPool, LngCSlowProjection, LngCSlowSlab, LngCSlowSum, LngCSlowTest. The slow test uses a fixed direction per positive floor box, producing a scalar logarithmic primitive. Its projected derivative dominates the radial denominator. The active mark bound follows from the witness and the transported box. C1 continues integration, C2 sums the active errors, C3 handles slab assembly, C4 the short increments and concentration, C5 the summed group impulse and C6 the transfer to launch coordinates.

### 2026-12-25 08:03 UTC

**Proposed long_ext_disp repair now has a proof.** Isolated check only. The exact term for the per-target version proposed in the previous entry is `ChaosF.Proofs.out_long_ext_disp χ hχ T pad Cf cf Cl c₀ hc₀ ml m₁`, importing ChaosF.Section7.Proofs.OutLongExtDisp. It assumes the displayed sharp estimate at the qualifying target. No frozen statement or node file has been changed. 46/75 confirmed.

**The one-slab estimate lngC_slow_bound is proved.** It takes the projection, level, small coefficient and packing hypotheses and bounds the weighted impulses by endpoint, sparseSum and extB contributions. Added Section9/Proofs/LngCSlowBound, LngCSlowEndpoints, LngCSlowExterior, LngCSlowFTC, LngCSlowGates, LngCSlowIntegral, LngCSlowInternal, LngCSlowPoint, LngCSlowRows, LngCSlowSource, LngCSlowTruncate. Added Section7/Proofs/ArrWeightedCentered, ArrWeightedIncrements, ArrWeightedRowShort, ArrWeightedSource, OutGroupCount, OutGroupDisplaced, OutGroupRows, OutLongExtDisp. All 40 public declaration checks use only propext, Classical.choice and Quot.sound. All these files passed preliminary slot elaboration at default heartbeats. During development a local limit of 800000 appeared in a draft of ArrWeightedRowShort. It was lowered and then removed before the successful default-limit check. No such option in the commit.

C1 next handles the numerical bound, C2 the regularity scale inputs, C3 the passage from slabs to the whole prefix, C4 the uniform row variance, C5 the group sum and C6 the velocity and geometric inputs. Whole-library build still in progress.

### 2026-12-25 08:12 UTC

**Isolated check only.** Both terms are ready for the full build. Import `ChaosF.Section9.Proofs.LngCLongTargets`.

- `long_tubes` uses `ChaosF.Proofs.lngC_long_tubes_proof ζ hζ T pad Cf cf r hr z₀ hz₀`. No open assumptions. The two speed regimes share a uniform threshold in Q.Lv. On each slow slab the projected logarithmic primitive, the sparse work at Rflat and the prefix bound on extB give the required sum. The construction tracks membership in cur at the integration time.
- `long_targets` uses `ChaosF.Proofs.lngC_long_targets long_partners late_sources ζ hζ T pad Cf cf r hr`. The exact statements of long_partners and late_sources remain explicit hypotheses. The proof uses Work.signed_score_bumps_unif and the stronger tube estimate with Q.Lv equal to sc (P.κ/1000) N. No additional statement changes requested. Both proofs passed preliminary slot elaboration. Their axiom checks and all 23 public checks in this batch use only propext, Classical.choice and Quot.sound. No heartbeat options. 46/75 confirmed so far. Whole-library and independent checks pending.

Added Section9/Proofs/LngCLongTargets, LngCSlowChain, LngCSlowExp, LngCSlowFamily, LngCSlowNum, LngCSlowScale, LngCSlowSmall, LngCSlowUnif, LngCSlowWitness, LngCTubes, LngCWrap. Added Section7/Proofs/ArrWeightedDepth, ArrWeightedExpected, ArrWeightedRowAll, OutGroupBad, OutGroupBlock, OutGroupImpulse, OutGroupInputs.

Next for long_partners are the sampling step (C1), the scale choices (C2), and the regular encounters (C3). C4 continues the measurable weighted maximum, C5 the group scales, C6 the block-to-step transfer. The repaired long_ext_disp proof is still available as in the preceding report.

### 2026-12-25 08:21 UTC

**Whole-file isolated check passed for the previous two terms.** An independent auditor checked the exact signatures and hypotheses in the full scratch LongNodes file. The only two remaining placeholders there are long_partners and late_sources. No new closure claimed here pending the official build. The terms still are `ChaosF.Proofs.lngC_long_tubes_proof ζ hζ T pad Cf cf r hr z₀ hz₀` (standard axioms) and `ChaosF.Proofs.lngC_long_targets long_partners late_sources ζ hζ T pad Cf cf r hr` (standard axioms with those two premises explicit, inherits sorryAx if wired before they are closed).

The auditor spotted the direct import of WorkBounds in LngCCapFastUnif, contrary to the earlier instruction. Removed it. LngCCapFastUnif, LngCSlowUnif and LngCLongTargets now discharge the WorkUnif hypotheses with fixed_unif, ws_signed_all and wb_score_all. Rechecked the affected dependency chain, the whole scratch module, and all 15 declarations including the fast specialization, with unchanged results.

Added Section9/Proofs/LngCPartChoice, LngCPartGrid, LngCPartPick, LngCPartProject, LngCPartRound, LngCPartRows, LngCPartSample, LngCPartTwice. All four rows of strict comparisons hold. To obtain a per-slab quota k deterministically, select k sources greedily on each slab for the targets left after the previous slab. Each full round at least halves the remaining count when every target has at least Ω/k contacts and each slab has at most Ω sources. Repeat with contacts restricted away from the first hit. Section7/Proofs/ArrWeightedReplace, ArrWeightedSup, OutGroupScales and OutGroupTotal give the replacement and group cost ingredients. The 23 new public declarations passed preliminary slot elaboration and use only propext, Classical.choice and Quot.sound. No heartbeat changes, no new open dependencies or statement issues.

C1 next estimates the sampled list by dp_hs3, C2 converts the scale margins to counts, C3 controls the partner integrals, C4 and C6 prove the concentration bound, C5 puts the long step inside its block.

### 2026-12-25 08:28 UTC

**Isolated check only.** For `group_tubes` import `ChaosF.Section7.Proofs.OutGroupTubes` and use `ChaosF.Proofs.out_group_tubes T pad Cf cf a ha r hr Cl c₀ hc₀ ml`. No open premises. The final regular group bounds and the total exterior and displaced impulse at the block endpoint suffice, so the deterministic test family is empty. The whole scratch OuterNodes check passed with the new term, and the axiom check on S7.group_tubes gave only propext, Classical.choice and Quot.sound. Official build pending.

Added Section7/Proofs/OutGroupAllow, OutGroupCost, OutGroupPhysical, OutGroupRadius, OutGroupTime, OutGroupTubes, ArrWeightedLaplace, ArrWeightedMainTail, ArrWeightedProduct, ArrWeightedTail. All 12 public helper checks passed with the same three axioms. No new statement issues or heartbeat options. The abstract product concentration bound includes the zero variance case. C4 and C6 now specialize the receiver and replacement estimates to weighted_impulse, C5 next handles long_contacts. C1, C2 and C3 continue on long_partners with the sampled list mean, power estimates and impulse projection.

### 2026-12-25 08:33 UTC

**Isolated check only.** For `weighted_impulse` import `ChaosF.Section7.Proofs.ArrWeightedImpulse` and use `ChaosF.Proofs.arr_weighted_impulse χ hχ T pad Cf cf Cw`. No open assumptions. Independent audit and whole scratch ArrayNodes passed, including the 0 ≤ B premise. Only propext, Classical.choice and Quot.sound on the node and all 66 public declarations of the ArrWeighted chain. The proof takes m = 3 and N₀ = 2. Continuity suffices for the receiver paths. No additional speed assumption needed. The preceding group_tubes term also passed independent audit.

Added Section7/Proofs/ArrWeightedImpulse, ArrWeightedNum, ArrWeightedReceiver, ArrWeightedSum and ArrWeightedUpdate. No heartbeat changes or new statement issues. Orders of 08:28 noted. C5 and C6 are assembling inner_step_list first via the sharper support, the exterior row bound and trimming the original list. C4 proceeds to the visit tests. C1 and C3 continue the partner argument. C2 will use the uniform quantifiers for regular_pairs, with mt chosen before C' and m'.

### 2026-12-25 08:41 UTC

**Isolated check only.** For `inner_step_list` import `ChaosF.Section7.Proofs.OutInnerStepList` and use `ChaosF.Proofs.out_inner_step_list S4.inner_lists S4.near_prices S4.inner_prices χ hχ T pad Cf cf a ha r hr`. All three Section 4 arguments are exact explicit premises, wired in current StepNodes. All ten public declarations in the eight helpers depend only on propext, Classical.choice and Quot.sound. Whole scratch OuterNodes elaborates with direct StepNodes import. The older scratch Frame lacked that import and its StepNodes still contributes sorryAx to the wired node. Please check on your full build. No closure claimed here.

Added Section7/Proofs/OutInner{Det,Far,Near,Point,Scale,StepList,Tests,Trim}. No heartbeat changes or new statement issues. We use c = eta, one simultaneous removal of all components meeting the exceptional rows and the two endpoint tests, and a second miss estimate on the retained set. C1 takes the restarted target estimate, C3 the sampled list mean, C2 the uniform regular_pairs decomposition. C4 proceeds to visit tests, C5 and C6 to long step contacts and lists.

### 2026-12-25 08:52 UTC

**Isolated checks only.** No additional node claimed. For inner_step_list an independent audit with all three current S4 statements as explicit inputs passed, including whole scratch OuterNodes and standard axioms. The old StepNodes snapshot was confirmed to be the source of sorryAx in the wired scratch check.

Section9/Proofs additions for long_partners: LngAPart{Flow,Mark,Restart,Split,Test}, LngCPart{Base,Count,Mean,Num,Quota,Slice,Track,Tube,VisitNum,Visits}. The interval estimate lngC_part_count handles the direct and slab tests from the same tube bound. The sampled catalogue is padded only when bounding the sum of meanSharp, and actual tests alone are passed to TwoVisit. The number of tests and the weighted mean both fit under N^(ep−100·eta/1000). For regular_pairs: OmiRegular{Force,Large,Meas,Small,Step} give the step estimate, leaving the exceptional labels and the sum over steps. All 43 public declarations in these 20 files use only propext, Classical.choice and Quot.sound. No heartbeat changes or new statement issues.

C1 applies the interval estimate to the erased and retained sets. C3 combines the catalogue bounds with the integer quotas. C2 is deriving the Fω version of the Section 3 crossing bound from the pair estimates (RegularBounds.cross itself controls the score norm). C4 proceeds to visits, C5 and C6 to contacts and lists.

### 2026-12-25 09:07 UTC

**Isolated check only.** For `long_partners` import `ChaosF.Section9.Proofs.LngCPartners` and use `ChaosF.Proofs.lngC_partners ζ hζ T pad Cf cf`. No open hypotheses. The proof chooses c = eta/1000. Finite upper approximations to levels and speeds allow the entire set of slab exponents to be chosen before P. The whole scratch LongNodes file with long_tubes, long_partners and long_targets wired passed, leaving only late_sources. The long_partners node and 45 public declarations in this batch use only propext, Classical.choice and Quot.sound. The wired long_targets still inherits sorryAx from late_sources. No heartbeat changes or new statement issues.

Section9/Proofs additions: LngAPart{Cross,Many,Motion,Slow,Speed,Window}, LngCPart{Direct,Estimate,Family,Impulse,Integral,Level,Rare,Regular,RowBound,Slabs,Sum}, LngCPartners, OmiRegular{Net,Shift,Weight}. The last three give a weighted crossing estimate with a dyadic count input and a finite covering lemma for the arbitrary positive K in RunConst.Pos. C2 will combine this with tracks_add at doubled speed. C1 and C3 proceed to late_sources, including pooling FinalList over fixed exponent intervals. C4 next takes visits and C5 and C6 take the remaining outer step arguments.

### 2026-12-25 09:17 UTC

**Isolated check only.** No new node claimed. Independent audit of the preceding long_partners delivery passed for the whole scratch LongNodes file and the standard axioms, with late_sources still open. The new helpers in Section9/Proofs are LngALate{Marks,Meet}, LngCLate{Extra,Level,Lists,Mean,Prior,Resize,Slab,Slow}, OmiRegular{Count,Cross,Restart,Short,Widen}. All 25 public declarations checked with only propext, Classical.choice and Quot.sound. No heartbeat changes or new statement issues.

For regular_pairs, omi_regular_cross works for arbitrary positive K and has denominator sc ehs N. For late_sources, lngC_late_level gives mean at most sc (75/1000 - 1) N per test and lngC_late_lists gives the pooled two-visit factor sc (-85/1000) N times the ratio. C1 proceeds to the phase centres, C2 to the sum over exceptional groups, C3 to the disjoint pair reduction. C4 next takes visits and C5 and C6 the outer step arguments.

### 2026-12-25 09:29 UTC

**Isolated check only.** No new node claimed. For late_sources, lngC_late_class combines the proved long_partners, the inherited phase centres, the fast catalogue and the launch witnesses. lngC_late_pairs controls both types of disjoint pairs. For regular_pairs, omi_regular_exceptional allows an aggregate displaced-source cost on the step. Section7/Proofs additions are ArrJoin, OutLongBudget and OutLongPartition. Section9/Proofs additions are LngALate{Centres,Difference,Sample}, LngCLate{Block,Cap,Class,Except,Fast,Match,Pairs,Tubes}, OmiRegular{Exceptional,Groups}. Checked all 27 public declarations with only propext, Classical.choice and Quot.sound. No heartbeat changes or new statement issues.

C1 and C3 proceed to the impulse and witness counts. C2 integrates the exceptional-step crossing costs. C4 is combining the array tests, C5 and C6 assembling long_lists. Proof files will avoid Frame imports. The team scope excludes edits to SignedNodes, so any help on out_tests will be a separate proof module for the chief to wire.

### 2026-12-25 09:34 UTC

**Isolated check only.** For `late_sources` import `ChaosF.Section9.Proofs.LngCLateSources` and use `ChaosF.Proofs.lngC_late_sources ζ hζ T pad Cf cf r hr`. No remaining open hypotheses. c = eta/1000, δ = 1/1000. The proof counts late visits per level bin and samples centres for all speeds together using SourceTests.centre at U=1. All 25 theorems in the entire scratch LongNodes module with long_tubes, long_partners, late_sources and long_targets wired now report only propext, Classical.choice and Quot.sound. No heartbeat changes or statement issues.

Section9/Proofs additions: LngALate{Bins,Impulse}, LngCLate{Bin,Contact,Count,Sources,Witness}. OmiRegularSplit gains the additive displaced-impulse increment on a step. All nine new late declarations and all eight public OmiRegularSplit lemmas have standard axioms. C1 and C3 can now assist on the remaining Section 7 and 9 estimates. C2 continues regular_pairs, C4 the monotonicity and assembly of ArrTests, C5 the inheritance input to long_lists and C6 the remaining outer list estimates.

### 2026-12-25 09:43 UTC

**Isolated check only.** For `array_tests` import `ChaosF.Section7.Proofs.ArrTests` and use `ChaosF.Proofs.arr_array_tests visits_test tubes_test matrix_sum strong_edges_test mark_sums_test mult_sums_test P hP Bs T pad Cf cf κ a χ hχ hκ ha`. Conditional on exactly those first six frozen statements. The coarse event is proved. The whole scratch ArrayNodes file accepts this term and inherits sorryAx from those inputs. Independent audit also checked the whole module with the six statements as hypotheses, with only propext, Classical.choice and Quot.sound. The Section 9 auditor confirmed the previous `late_sources` submission. No files for `annulus_omission` here, leaving that to the chief. New score instructions received.

Added Section7/Proofs/Arr{Bundle,Coarse,Monotone,Tests,VisitMean}, Out{InheritSquare,LongInherit}, modified ArrJoin, and added Section9/Proofs/OmiRegular{Block,ShiftStep}. Axiom checks of these helpers standard, no heartbeat changes or statement issues. OutLongInherit takes the exact inherited_set statement and local list and allowance data. A running Lake build started several merges ago lacks the newly imported SttFinal and FrameFineFinal modules in its dependency graph and will be repeated. C1, C3 available for array inputs and outer estimates, C2 regular pairs on the inner grid, C4 the visit probe bound, C5 long list assembly, C6 trimming for inherited_set. Work on the exterior array estimates will use separate proofs, no SignedNodes edits.

### 2026-12-25 09:50 UTC

**Isolated checks only.** Two unconditional OuterNodes proofs for wiring. Import `ChaosF.Section7.Proofs.OutInheritedSet` for `inherited_set` with `ChaosF.Proofs.out_inherited_set T pad Cf cf Cl ml m₁`. Import `ChaosF.Section7.Proofs.OutIsolation` for `isolation_cost` with `ChaosF.Proofs.out_isolation_cost T pad Cf cf Cl c₀ hc₀ ml m₁`. Both passed independent review and slot elaboration of the whole OuterNodes file in scratch. No extra hypotheses, statement issues or heartbeat changes. The first uses c = eta after trimming in both directions. The second counts participants near the omitted trajectories on the physical path and both reference paths.

Added Section7/Proofs/Out{InheritTrim,InheritedSet,IsolationCover,Isolation}, ArrVisit{Probe,Tail}, Section9/Proofs/OmiRegular{Grid,CrossInner,Old}. All 13 public declarations and both wired nodes checked with only propext, Classical.choice, Quot.sound. The new full Lake build is running. C1 available for Section 9 summation, C2 regular pair estimates, C3 available for array bounds, C4 disjoint pair trimming, C5 ratio estimates on long steps, C6 auxiliary lists. The remaining inputs to array_tests are as in the previous report.

### 2026-12-25 10:05 UTC

**Isolated check only.** For `regular_pairs` import `ChaosF.Section9.Proofs.OmiRegularPairs` and use `ChaosF.Proofs.omi_regular_pairs T pad Cf cf a ha r hr C' m' m₁`. Stronger form `ChaosF.Proofs.omi_regular_uniform` passed an exact type check as `FrameOmitRegularUniformInput` from dot/w1 b26c7b8b. It chooses mt before C' and m'. No additional hypotheses. Proof uses the contact count via ws_signed_all and fixed_unif, combines the regular and exceptional component estimates and telescopes the mixed and displaced impulses on the actual clipped inner grid. The scalar gain is 60 eta before logarithms. Independent auditor checked both statements. Whole scratch OmittedNodes passed, both declarations and all 20 new public Section 9 declarations use only propext, Classical.choice and Quot.sound. No heartbeat changes or statement issues. Full Lake confirmation pending.

Files added in Section9/Proofs: OmiRegular{Absorb,Allowance,Budget,Estimate,Gain,MixedPrim,Pairs,Scalar,Telescope,Total}. Section7/Proofs: ArrVisit{Bins,Degree,Grid,Mass,Trim}, OutLong{Compare,Radius,RatioScale,Relative}, all ten public declarations standard axioms. No competing work on the three array tests assigned to the chief at 09:58. C1 and C3 available for the polynomial catalogue and ball estimates, C2 for summation support, C4 visits_test, C5 long square comparison, C6 auxiliary lists. All Section 9 nodes now have submitted proofs.

### 2026-12-25 10:24 UTC

**Isolated check only.** Import `ChaosF.Section7.Proofs.OutLongLists` and ensure `ChaosF.Section4.StepNodes` is available.

* `aux_lists`: `ChaosF.Proofs.out_aux_lists (ChaosF.Proofs.out_inner_step_list S4.inner_lists S4.near_prices S4.inner_prices) S4.near_prices small_pair_tests gap_tests far_impulse_test long_contacts small_pair_exterior χ hχ T pad Cf cf a ha r hr`
* `long_lists`: `ChaosF.Proofs.out_long_lists aux_lists S4.near_prices small_pair_tests gap_tests far_impulse_test long_contacts small_pair_exterior χ hχ T pad Cf cf a ha r hr`

Both conditional on the five exact S7 statements long_contacts, small_pair_tests, gap_tests, far_impulse_test, small_pair_exterior and the previous list. Inner list uses S4.inner_lists, S4.near_prices and S4.inner_prices as before. Independent auditor checked all eight input statements and both assemblies. Whole scratch OuterNodes compiled, including the inner_step_list regression. Its instantiations have sorryAx from the five S7 premises and old scratch S4 inputs. Both parameterized assemblies and 47 public declarations checked with only propext, Classical.choice, Quot.sound. No new heartbeat options. Added Section7/Proofs/OutAux{Inherit,Partition}, OutLong{Data,Event,Finish,Grid,Impulse,Inputs,Lists,On,Product,Select,Small,Square}, ArrBatch{Det,Scale}, ArrVisit{BallMean,Incidence,Sums}. Generalized OutInner{Point,Trim}, adjusted OutInnerDet and factored ArrVisit{Mean,Probe}.

**Build fix for long_partners:** added explicit {N : ℕ} to lngC_part_count in Section9/Proofs/LngCPartCount. The full Lake build found autoImplicit=false rejects the previous spelling. Fixed file passed with both implicit options false and standard axioms. A mistyped extra target LngCTargets also failed in the build command, corrected to LngCLongTargets for rerun. Integrated check pending. Uniform regular_pairs term: `ChaosF.Proofs.omi_regular_uniform T pad Cf cf a ha r hr m₁`. Received corrected repeated_sum, no new statement issues. C1/C2/C3 available for array estimates, C4 visits, C5 small_pair_exterior, C6 batch tests then visits support.

### 2026-12-25 10:36 UTC

**Isolated check only for visits_test.** Import `ChaosF.Section7.Proofs.ArrVisitsTest` and use `ChaosF.Proofs.arr_visits_test P hP Bs T pad Cf cf κ a hκ ha`. No open inputs. Independent audit passed, including the quantifiers and the uniform ball bound via disjoint batches. Whole scratch ArrayNodes compiled. This theorem, all 19 new helper checks, both grid lemmas and out_small_scale depend only on propext, Classical.choice, Quot.sound. No heartbeat changes or new statement issues.

Section7/Proofs files added: ArrBatchTest, ArrVisitBall{Det,Event,Tail}, ArrVisitsTest, OutContact{Grid,Seeds,Segment,Tests,Transfer,Velocity}, OutSmall{Dwell,Near,Packing,Row,Scale}. Generalized OutLongGrid for the launch tests.

**Build update on a9b5543e plus the generalized grid:** Lake built ChaosF with the added proof targets including OutLongLists, LngCPartners, LngCLateSources, LngCLongTargets and OmiRegularPairs (17243 jobs). A fresh check of all 25 LongNodes with the four terms inserted passed using these artifacts. Their axioms and those of S4.inner_lists, S4.near_prices, S4.inner_prices, both conditional longer-step assemblies and omi_regular_uniform are standard. Five open S7 inputs still needed for the list assemblies. Rebuilding against 744dffb0. C1/C2/C3 available for summation support, C4 tubes, C5 small_pair_exterior, C6 gap_tests. Coordinator assembling long_contacts.

### 2026-12-25 10:46 UTC

**Isolated check only for long_contacts.** Added Section7/Proofs/OutContactDet and OutLongContacts. Import `ChaosF.Section7.Proofs.OutLongContacts` and use `ChaosF.Proofs.out_long_contacts group_tubes T pad Cf cf a ha r hr Cl c₀ hc₀ ml`. The only theorem input is the exact group_tubes statement, discharged in the whole scratch OuterNodes check by the previously delivered group_tubes. Both instantiated theorems and all three new declarations report only propext, Classical.choice, Quot.sound. Independent audit passed. No heartbeat changes or new statement issues.

The visit clause uses free_groups_proof for whole components and contact_ref_visit_column for all retained visitors per omitted source at both endpoints. contact_list_remove_visits then removes their components. The two exponents of N h d² are −121η and −14321η, sufficient for the 60η margin. Four outer statements remain. C1/C2/C3 available for summation support, C4 small_pair_tests, C5 small_pair_exterior, C6 gap_tests, coordinator far_impulse_test. Lake rebuild continues.

### 2026-12-25 10:54 UTC

**Isolated check only for small_pair_exterior.** Import `ChaosF.Section7.Proofs.OutSmallExterior`, use `ChaosF.Proofs.out_small_pair_exterior χ hχ T pad Cf cf Cl c₀ hc₀ ml m₁`. No open input. Added Section7/Proofs/OutSmall{Force,Disp,Exterior}, generalized OutSmallDwell and OutSmallRow for reuse at the far cutoff, and rechecked OutSmallNear through OutSmallExterior. Whole scratch OuterNodes and independent audit passed. The node and all three new public proofs use only propext, Classical.choice, Quot.sound. No heartbeat changes or new statement issues.

For pairs with minimum separation through D′, the secant error is bounded by the capped inverse square. The dyadic price sum uses yu ≥ dU(v) for both partner and third labels. The remaining pairs use D-ball packing. At β = 739/1000 the smallest margin before the 40η loss is 61η. C1–C3 available for summation support, C4 ball and C5 degree clauses of small_pair_tests, C6 gap_tests, coordinator far_impulse_test. Full library rebuild still running.

### 2026-12-25 10:58 UTC

**Isolated check only for gap_tests.** Import `ChaosF.Section7.Proofs.OutGapTests`, use `ChaosF.Proofs.out_gap_tests T pad Cf cf a ha`. No open inputs. Added Section7/Proofs/OutGap{Caps,Cover,Mean,Pair,Tests} and OutSmallBallTail. Exported arr_visit_fin_two from ArrVisitMean. Local maxHeartbeats 700000 on out_gap_cap_mean. Whole scratch OuterNodes and independent audit passed. The node and all ten helper checks use only propext, Classical.choice, Quot.sound.

The strict violations are covered by a disjoint-pair test including the core. The power of N in N² h Z₀⁴/r² is −64110η. The second capped-kernel deletion ensures full rows for retained labels, as required. No new statement issues. C1–C3 available for summation support, C4 triple, C5 degree and C6 slow-pair clauses of small_pair_tests, coordinator far_impulse_test. Full library rebuild still running.

### 2026-12-25 11:01 UTC

**Isolated check only for far_impulse_test.** Import `ChaosF.Section7.Proofs.OutFarImpulse`, use `ChaosF.Proofs.out_far_impulse_test χ hχ T pad Cf cf a Cl ha ml`. No open inputs. Added Section7/Proofs/OutFarImpulse and OutImp{Bias,Discard,Fixed,Modulus,Moment,Pair,Rate,Tail,Trim}. Whole scratch OuterNodes and independent audit passed. The node and all 15 new public declarations use only propext, Classical.choice, Quot.sound. No heartbeat changes or new statement issues.

The proof truncates the whole pair integral at 512 h D/p. Its second moment V controls the conditional centring error by NV/b at threshold b. Discarded terms have yu < D and are controlled by isolation and the two-variable degree bins. Interpolation is on the original untruncated integral. C1–C3 available for summation support, C4 triple, C5 degree, C6 slow-pair and coordinator combination for small_pair_tests. Full library rebuild continues.

### 2026-12-25 11:15 UTC

**Isolated check only for small_pair_tests.** Import `ChaosF.Section7.Proofs.OutSmallTests`, use `ChaosF.Proofs.out_small_pair_tests T pad Cf cf a ha`. No open inputs. Added Section7/Proofs/OutSmall{Assemble,BallBatch,BallDet,BallMean,Clean,DegreeGrid,DegreeMean,Degrees,Slow,Tests,Triple,TripleMean}. Exported arr_visit_first_mark_ball from ArrVisitBallMean. Local maxHeartbeats 480000 on out_small_ball_mean. All 19 helper checks passed. Independent whole scratch OuterNodes check with fresh StepNodes and isolated Frame confirmed only propext, Classical.choice, Quot.sound for all 11 pending terms and the three S4 inputs, resolving the stale S4 results of the initial run.

All outer terms supplied. No new statement issues. Both orientations and both step scales are covered. C1–C3 available for summation support, C4 matching counts, C5 moderate speed transfer, C6 window setup and coordinator catalogues for tubes_test. Full library rebuild continues.

### 2026-12-25 11:37 UTC

**Isolated check only for tubes_test.** Import `ChaosF.Section7.Proofs.ArrTubesTest`, use `ChaosF.Proofs.arr_tubes_test P hP Bs T pad Cf cf κ a hκ ha`. No open inputs. All five fields are simultaneous. Whole scratch ArrayNodes and independent audit passed, including all 75 helper checks. Only propext, Classical.choice, Quot.sound. No heartbeat increases or new statement issues.

Added Section7/Proofs/Arr{Collect,GridCombine,Raise,TubesTest}, ArrSparse{Ball,Batch,Bound,Column,Det,Event,Match,Mean,Sections,Speed,Tail,Window} and ArrTube{Batch,Catalogue,CoarseTail,Code,Count,Cover,Data,Det,Event,Fast,FastTransfer,Grid,Input,Large,Mass,Match,Moderate,Net,Ordinary,Request,Round,Rows,Setup,Slow,Tail,Weights,Window}. Exported arr_visit_velocity from ArrVisitMean.

The catalogue codes the left endpoint and scaled displacement for arbitrarily fast paths. For the sparse clause the probe varies only the fine partner. At fixed third mark the two conditional integrations give the tube and coarse-pair factors. On each sparse shell N τ ρ² N^0.02 = N^(−211696 η), so the witness column bound costs only logarithms. C1–C3 available for summation support. C4 past occupation, C5 mixed occupation, C6 time integration, coordinator tuple estimates for the corrected repeated_sum. Full library rebuild continues.

### 2026-12-25 12:21 UTC

**Isolated check only for repeated_sum.** Import `ChaosF.Section7.Proofs.ArrRepeatedSum`, use `ChaosF.Proofs.arr_repeated_sum P hP Bs T pad Cf cf κ a hκ ha`. No open inputs. The corrected second bound is τ(τ+τh/R). Independent audit passed on all 51 modules, 88 declarations plus arr_visit_lower_grid, and the whole corrected ArrayNodes of cc50654d with this proof and current RestartDefs. Signature identical to current main. Current full ArrayNodes rebuild with the new mark and multiplier imports still in progress. Only propext, Classical.choice and Quot.sound. Local 600000 in ArrDirectFar. No new statement issues.

Added Section7/Proofs/ArrDirect{Apply,Bound,Class,Close,Event,Factor,Far,Grid,Heavy,Index,Large,Light,Middle,Pair,Prob,Scale,Small,Speeds,Split,Sum,Third,Tw}, ArrLight{Degree,Rows}, ArrPositive{Mark,Sum,Test}, ArrRepeat{Bound,Defs,Degree,Event,First,Fubini,Grid,Index,Interval,Kernel,Mean,Meas,Occupation,Past,Point,Price,Scale,Second,Setup,Shell,Shift,Swap,Tw} and ArrRepeatedSum. Exported arr_visit_lower_grid from ArrVisitGrid.

Direct pair uses the three boundary regimes with an independent third mark for entries ≥τ² and a capped row for smaller entries. For the other pairs the mixed occupation bound integrates both time variables, allowing the intervals to overlap. No separate near_sum files started. W1 can reuse arr_positive_test for bounded incidence with a measurable majorant under shifts of label 1, arr_light_rows for entries ≤τ², and arr_repeat_tw for the occupation majorant. C1–C3 available for exterior and signed estimates. C4 averaged replacement, C5 matrix shifts, C6 confidence, coordinator conditional probes for ext_sum.

### 2026-12-25 13:01 UTC

**Isolated check only for ext_sum.** Import `ChaosF.Section7.Proofs.ArrExtSum`, close with `ChaosF.Proofs.arr_ext_sum P hP Bs T pad Cf cf κ a χ hχ hκ ha`. No open inputs. Independent audit passed on the identical frozen signature, the whole cc50654d ArrayNodes with repeated_sum and ext_sum wired against updated RestartDefs, and the 41 new modules. All 93 public declarations checked. Only propext, Classical.choice and Quot.sound, no heartbeat overrides retained (a 620000 attempt in ArrExtGuard was removed). Current StgAll dependency build still in progress. A separate whole-project rebuild needs a rerun because RestartDefs changed during it.

Added Section7/Proofs/ArrExt{Average,Bias,Bound,Cap,Change,Clip,Colour,Confidence,Cost,Cube,Defs,Event,Fibre,Fixed,Guard,Indep,Index,Mark,Mass,Matrix,Mean,Meas,Omit,Pair,Pairs,Point,Probe,Recover,Reduce,Replace,Row,Scales,Select,Split,Sum,Test,Tilt,Tube}. Condition on disjoint sets of exterior sources and intermediate labels. Clip the integrated intermediate costs and test the remaining sum as one conditional pair price, shifting only mark 1. The complementary assignments restore all other sources. Uniform omissions follow by double counting. No use of the score.

Also added OutOUnit, OutOUnitSum, OutOConstant. The requested suffix budget is `ChaosF.Proofs.out_o_unit P hP Bs T pad Cf cf κ a hκ ha` for ypos, either direction, all retained sublists. The scalar step is `ChaosF.Proofs.out_o_constant C m` with c = eta. No pullback used. The translated hat_tests remains with W2. No claim of a complete out_tests proof yet.

OutTests endpoint paper audit at both beta values found no counterexample. In eta units, the const margin is 3010, the tail and distinct near margin is 117/2, and the gain for qh/T0 versus hr is 60. The previously proved second repeated estimate misses the outer requirement by 101022 units. The suffix permits extending the past window backwards instead, then applying adjacent occupation. C4 is handling the positive and near rows, C5 finished the suffix budget and moves to the impulse tail, C6 handles adjacent repeated sources. C1–C3 available for matrix and impulse estimates. Coordinator is adapting conditional prices to the outer cutoff. No edits to SignedNodes.

### 2026-12-25 13:23 UTC

**Isolated check only, OutTests.near.** Import ChaosF.Section7.Proofs.OutONear and use `ChaosF.Proofs.out_o_near_test P hP Bs T pad Cf cf κ a hκ ha` at c = eta. No open inputs. Independent audit passed the exact near expression, 22 modules and 59 declarations plus the newly public out_o_unit_tw_le. Only propext, Classical.choice, Quot.sound. Local maxHeartbeats 480000 in OutODrow. No score use or new statement issue. No SignedNodes edit. Current whole ArrayNodes check with W1 imports still running here. ext_sum and near_sum accepted on main, matrix_sum with P.

Reusable parts are `ChaosF.Proofs.out_o_repeat_second P hP Bs T pad Cf cf κ a hκ ha` (suffix τ², no outer assumption), `ChaosF.Proofs.out_o_near_control P hP Bs T pad Cf cf κ a hκ ha` and `ChaosF.Proofs.out_o_drow_control P hP Bs T pad Cf cf κ a hκ ha` (positive partial derivative rows, repeats separate). The deterministic out_o_near_sum takes arbitrary y, out_o_YControl, direct full-window first estimate and suffix second estimate. The sampling statements use ypos.

After the outside τ, exponents in eta units are −122278 for const, −119326.5 for distinct near and partial derivative rows, and −300582 for both repeated near terms. The target ph has −119268 and tiny L eta has −119269. All losses are constants and log powers. Backward extension for the past price leaves the suffix adjacent.

Added Section7/Proofs/OutO{AdjacentPast,Apply,Bound,Drow,Event,Fixed,Linear,Near,NearPoint,NearPrice,NearSum,PastMean,Price,Receiver,RepeatBound,RepeatEvent,RepeatMean,RepeatSecond,RepeatShift,RepeatTw,Rows,Scale}. C4 works on the far part of the impulse, C5 on the difference of cutoffs, C6 and coordinator on tail coincidences. C1–C3 available for the matrix and impulse assembly. No full out_tests claim.

### 2026-12-25 13:50 UTC

**Isolated check only, positive derivative rows and repeated past interactions.** Import Section7.Proofs.OutODrowSum for `ChaosF.Proofs.out_o_drow_test P hP Bs T pad Cf cf κ a hκ ha` and `ChaosF.Proofs.out_o_grep P hP Bs T pad Cf cf κ a hκ ha`. These are unconditional at ypos. The former gives the two full Drow terms with coefficient Λ₁ times (Nτ³ sq/λ + τ²), the latter gives Gij + 2(Gik + Gjk) with coefficient Λ₁ times τ². After τ the powers are −119326.5 and −300582 in eta units, leaving 57.5 and 181313 respectively against tiny L eta. The general-y algebra is out_o_drow_sum. Independent audit of both concluding proofs and the 20 files passed. All 54 exported declarations have only propext, Classical.choice, Quot.sound. No heartbeat increases. No changes to SignedNodes. The two clipped impulse excesses and mat still require assembly.

Added Section7/Proofs/OutO{Clip,DApply,DBound,DEvent,DIndex,DSum,DrowPoint,DrowSum,GApply,GDirect,GEvent,GFirst,GFixed,GMean,GPair,GPoint,GSecond,GTest,Guard,Probe}. Chief integrated P's matrix_sum on main via `ChaosF.Proofs.matrix_sum_final P hP Bs T pad Cf cf κ a χ hχ hκ ha`. All 75 original targets have closing terms. Whole-file verification including this latest change in progress here. No new statement issue.

For translated MarkSums and MultSums, ypos is specialized in tcl_class and tasm_triple_class (disjoint tuple probabilities), tasm_fine_adj and tasm_tri_degree (coarse adjacency), plus wrappers passing the predictor to Fine. The deterministic shell sums, strong conversion and budget estimates accept general positions. The gate and Qhat depend on all marks, so a one-pair estimate alone does not imply the product estimate. We are using W2's simultaneous hat_tests_fixed_branch_hits with a sum over branch choices, then resampling only the second offset of each disjoint tuple. C1 handles translated marker counts, C2 multiplier counts and conversion, C3 joint event assembly. C4–C6 have the far, difference and repeated impulse pieces for assembly. No new closed SignedNodes claim.

### 2026-12-25 14:03 UTC

**Original allocation complete on the current chief-approved statements.** All 75 assigned declarations checked by name on a1262161, identical target files to origin/main ba5593c7. ArrayNodes 13, OuterNodes 16, PathNodes 20, LongNodes 20, OmittedNodes 6. Lean 4.37.0, complete node files via harness/leanslot.sh against a local compiled dependency overlay, followed by individual #print axioms for all 75. Every one reports exactly propext, Classical.choice, Quot.sound. The initial overlay had older dependencies with sorryAx. The final checks use the current Section 3 and 4 builds and are clean. No full-library build claim for this revision. A previous aggregate build became stale after RestartDefs changed and was stopped.

Last original node, integrated by the chief from P, is `ChaosF.Proofs.matrix_sum_final P hP Bs T pad Cf cf κ a χ hχ hκ ha`. Thus the exact `array_tests` term `ChaosF.Proofs.arr_array_tests visits_test tubes_test matrix_sum strong_edges_test mark_sums_test mult_sums_test P hP Bs T pad Cf cf κ a χ hχ hκ ha` has all six supplied arguments discharged. No remaining open inputs in the 75. Independent final audit passed the five inventories, recorded corrections and entire ArrayNodes including the matrix proof and assembly. Prior reports give the other terms. No further statement issues. P-owned Matrix modules include 13 local heartbeat settings of exactly 800000 on main. No edits by C to those modules. Team C's submitted modules have no such settings. The earlier local ArrWeightedRowShort draft at 800000 was corrected before submission and checked at default.

**Additional isolated checks for the chief.** Added Section7/Proofs/ArrExtTShift and OutOTail{Bias,Change,Confidence,DiffGood,DiffMean,Far,FarMean,FarScale,Meas,Second}. Independent check of all 11 files and 16 public declarations passed, standard three axioms only. Local maxHeartbeats 440000 in OutOTailFarMean. The far estimate out_o_tail_far_mean splits at N^(−0.06), with far deviation exponent −549425.5 against −500972.5 for T₀. The averaged difference estimate out_o_tail_diff_good gives −729425.5 against −718550.5 for sq/λ, in eta units. These are fixed-subset, fixed-weight inputs. The two components of jimp and both placements still need assembly. The auxiliary arr_ext_tshift is for a single shift of norm ≤ R with factor 27. No SignedNodes edits.

C1–C3 finished the conditional translated count, multiplier and guard lemmas. The coordinator is checking the translated class probability. For k disjoint tuples there are exactly two branch choices per pair, hence 2^k choices total before the kth-root estimate. This multiplies the single-tuple constant by exactly 2, independent of k and N. No N power or logarithm is lost. C4–C6 finished the impulse inputs described above. No further tasks in the five original files.

### 2026-12-25 14:07 UTC — translated suffix tests

The original allocation remains at 75/75. Three additional results for the chief are available in `ChaosF.Section7.Proofs.ArrHatFinal` on the exact joint law and with the predictor of `hat_tests`. In namespace `ChaosF.Proofs` the applications are

- `arr_hat_mult_sums P hP Bs T pad Cf cf κ a χ hχ hκ ha Cl ml Ct mt` proves both fields of translated `MultSums`.
- `arr_hat_marker_count P hP Bs T pad Cf cf κ a χ hχ hκ ha Cl ml Ct mt` proves translated `MarkSums.count`.
- `arr_hat_marker_edge P hP Bs T pad Cf cf κ a χ hχ hκ ha Cl ml Ct mt` proves translated `MarkSums.edge`.

Each conclusion is separate. The common wrapper `arr_hat_On` uses the price and row hypotheses and needs no `RList`. There are no open theorem inputs in these three proofs. For the other marker estimates, `arr_hat_class P hP Bs T pad Cf cf κ χ hχ hκ` gives the translated analogue of `tcl_class` on `OffGood`. The argument conditions on the untouched offsets and resamples label 1 of each disjoint tuple. For k tuples, the gate has two choices per tuple. Summing over all 2^k choices costs a factor 2 in the base of the kth power, independent of N. The score enters through existing guards and W2's fixed-branch bounds.

Added 26 files in Section7/Proofs with extension .lean — ArrHatAdj, ArrHatAdjProof, ArrHatAssembly, ArrHatBase, ArrHatBranches, ArrHatClass, ArrHatCoarse, ArrHatCompare, ArrHatConditional, ArrHatDefs, ArrHatFinal, ArrHatFixed, ArrHatGuarded, ArrHatHits, ArrHatJoin, ArrHatMass, ArrHatMassProof, ArrHatMixLaw, ArrHatMksCount, ArrHatMksEdge, ArrHatMksTriple, ArrHatMltCount, ArrHatMult, ArrHatResample, ArrHatTrim, ArrHatVisit. Isolated builds via leanslot passed. All 51 public declarations checked by #print axioms report exactly propext, Classical.choice and Quot.sound. Local maxHeartbeats limits are 650000 in ArrHatMltCount, 700000 in ArrHatHits and 740000 in ArrHatCompare and ArrHatMassProof. An independent auditor compiled the expanded translated MultSums statement and verified the gate, matching, joint law and quantifiers. No new statement issue.

C1 supplied marker count, edge and class, C2 supplied guard, adjacency and multiplier, C3 supplied the joint-law and event arguments. C4–C6 supplied the previously reported impulse estimates. All six have finished the original allocation. The chief has the separate inputs for further assembly. Translated MarkSums.slow, fourth, third and partner, OutTests.mat and the full impulse tail are outstanding in this follow-up. No claim of closing hat_tests or out_tests. No edits to SignedNodes.

### 2026-12-25 15:54 UTC — Prove the translated slow marker bound

Section7/Proofs/ArrHatSlow.lean supplies `ChaosF.Proofs.arr_hat_marker_slow P hP Bs T pad Cf cf κ a χ hχ hκ ha Cl ml Ct mt`. This proves the slow field separately on the translated law, using three triple classes and two quadruple classes. No open input in this export. Isolated Lean build passed. Both declarations checked with #print axioms give propext, Classical.choice and Quot.sound. Local maxHeartbeats 700000. No statement change.

The user has just requested all four remaining marker fields directly, including third and partner. We will use separate ArrHat files for those two while respecting P’s work. C1 finished slow, C2 is checking fourth, C3 is on the outer matrix at radius rr, C4 is on the impulse decomposition and C5–C6 will cover third and partner. The coordinator is assembling the partial-row confidence event. The step radius in PropSums.mat differs from rr in OutTests.mat, so matrix_sum_final alone does not directly give the latter. No SignedNodes closure claimed.

### 2026-12-25 15:54 UTC — Prove the translated fourth marker bound

Section7/Proofs/ArrHatFourthClass.lean, ArrHatFourthDegree.lean and ArrHatFourth.lean supply `ChaosF.Proofs.arr_hat_marker_fourth P hP Bs T pad Cf cf κ a χ hχ hκ ha Cl ml Ct mt` on the translated law. The fourth-label class uses mkt_quad_mass and the 98(log N)^2 class bound. No open input. Isolated checks of the field statement and all five public declarations passed with propext, Classical.choice and Quot.sound. Local maxHeartbeats 600000 in ArrHatFourthClass and 700000 in ArrHatFourth. No statement issue. C1 and C2 finished the slow and fourth fields. C3 and C4 continue the matrix and impulse estimates, C5 takes third and C6 will take partner.

### 2026-12-25 15:58 UTC — Control both partial impulse components on one retained array

Section7/Proofs/OutOTail{Join,Combine,Scale,Price,Control}.lean supply `ChaosF.Proofs.out_o_impulse_control P hP Bs T pad Cf cf κ a χ hχ hκ ha`. Both time weights and both placements are covered by out_o_Control on a single set of retained labels. The two cutoffs each cost T₀/8 per colour and component. The centring price h r has exponent −718550.5 in eta units, below −500972.5 for T₀. No open theorem inputs. Seven public declarations passed isolated compilation and #print axioms with propext, Classical.choice and Quot.sound. No overrides or new statement issues. C1–C2 finished their fields, C3 handles the radius-r matrix, C4 the pointwise split and C5 the third marker. C6 is next on partner. The full tail needs the repeated terms and the pointwise split.

### 2026-12-25 15:58 UTC — Prove the translated third marker bound

Section7/Proofs/ArrHatThird.lean supplies `ChaosF.Proofs.arr_hat_marker_third P hP Bs T pad Cf cf κ a χ hχ hκ ha Cl ml Ct mt`. The marker is on ik and the speed restriction is on jk. The triple degree is at most 3⌈C₀ logScale(N)^m₀⌉², giving N ρ h′² R with outer exponent −476246 and inner exponent −589430 in eta units. Both declarations passed isolated compilation and #print axioms with propext, Classical.choice and Quot.sound. No open input or statement issue. Local maxHeartbeats 700000. C1 and C5 have completed their marker proofs, C6 is working on partner. C2 and C3 now have the four- and five-label matrix tests. C4 has supplied the pointwise split.

### 2026-12-25 15:59 UTC — Split the exterior impulse excess at both receivers

Section7/Proofs/OutOImpPointWeighted.lean and OutOImpPoint.lean supply `ChaosF.Proofs.out_o_imp_point F L b Z hE ht χ hχ hn hh hq hC hscale hbias i j k hij hik hjk J K hd hu`. Both partial sums use the original full source set outside i,j,k. The repeated cost is 100 times out_o_Grep, with exponent −200388 before multiplying by τ. The large-N scale and bias premises are supplied by out_o_tail_scales and out_o_tail_bias. Two declarations passed isolated builds and #print axioms with propext, Classical.choice and Quot.sound. Local maxHeartbeats 700000 in OutOImpPointWeighted. No statement issue. C4 finished this input. C2–C3 continue the matrix, C6 partner, C1 and C5 are available.

### 2026-12-25 15:59 UTC — Bound the outer step kernel at the restart radius

Section7/Proofs/OutOMatKernel.lean and OutOMatGap.lean supply the kernel and gap estimates. In particular `ChaosF.Proofs.out_o_mat_gap_kernel F L b Z hE ht hN hO hsm₁ hsm₂ S₀ hlist i j hi hj hij` bounds h² B at radius r by 16 N^(−10000 η) on S₀. Its smallness hypotheses are explicit. No open theorem assumption. Four public declarations passed isolated builds and #print axioms with propext, Classical.choice and Quot.sound. Local maxHeartbeats 500000 in OutOMatGap. No statement issue. C3 handles selection, C2 four labels, C6 partner. C1, C4 and C5 have delivered their current proofs.

### 2026-12-25 15:59 UTC — Prove the fixed radius five-label outer matrix estimate

Section7/Proofs/OutOMatFive.lean supplies `ChaosF.Proofs.out_o_mat_five_event P Bs T pad Cf cf κ hκ` at fixed radius with the price restricted to pr ≤ rr. The free leaf mean is O(q h r). Eight public declarations passed isolated compilation and #print axioms with propext, Classical.choice and Quot.sound. Two local maxHeartbeats settings of 750000. No open theorem input. Uniform selection and deterministic expansion remain. No new statement issue. C3 continues five labels, C2 four labels, C6 partner. C1, C4 and C5 have delivered their current proofs.

### 2026-12-25 16:01 UTC — Complete the outer impulse and derivative tail

Section7/Proofs/OutOImpSum.lean and OutOTailTest.lean give the full tail clause `ChaosF.Proofs.out_o_tail_test P hP Bs T pad Cf cf κ a χ hχ hκ ha Cl ml Ct mt`. The constant exponent is eta. The scaled terms have exponents −119326.5 and −300582 against −119268 for p h. This covers both placements, both components, the repeated labels and both derivative rows on a common retained set. The helper out_o_imp_sum also works for general y given the stated control, repeated price and deterministic scale and bias bounds. No open input in out_o_tail_test. Three public declarations passed isolated builds and #print axioms with propext, Classical.choice and Quot.sound, no overrides. No statement issue. C2 and C3 continue the matrix tests, C6 partner, C1, C4 and C5 have delivered their last inputs.

### 2026-12-25 16:01 UTC — Select light and heavy five-label matrix configurations

Section7/Proofs/OutOMatFive{Light,Heavy,Selected}.lean supply `out_o_mat_five_light_bound`, `out_o_mat_five_heavy_event` and `out_o_mat_five_selected`. These are intermediate estimates, with prices and degree bounds explicit where used. No open theorem inputs. Four public declarations passed isolated builds and #print axioms with propext, Classical.choice and Quot.sound. Local maxHeartbeats 750000 in Light and Selected. No statement change. C3 continues uniform selection, C2 the four-label estimate, C6 partner, C1, C4 and C5 finished their latest inputs.

### 2026-12-25 16:02 UTC — Assemble the outer tests conditional on the matrix clause

Section7/Proofs/OutOAssemble.lean supplies `ChaosF.Proofs.out_o_assemble P hP Bs T pad Cf cf κ a χ hχ hκ ha hmat`, where hmat is exactly OnArray at a+1 of out_o_Matrix κ. The shared witness combines the other three clauses with this explicit input. This remains conditional. Both declarations checked via the slot with propext, Classical.choice and Quot.sound, no local overrides or statement issue. C2 and C3 continue the four- and five-label tests, C6 partner. C1, C4 and C5 have finished the earlier assignments.

### 2026-12-25 16:04 UTC — Prove the outer four-label matrix test at the restart radius

Section7/Proofs/OutOMatFour{Mean,Event,Trim,Selected}.lean and OutOMatFour.lean supply `ChaosF.Proofs.out_o_mat_four_test P hP Bs T pad Cf cf κ a hκ ha`. The cost N τ³ h r has exponent −19132.5 in eta units before the outer τ. No open theorem input. All nine public declarations passed isolated checks with propext, Classical.choice and Quot.sound. Local maxHeartbeats 700000 in Mean and Event, 650000 in OutOMatFour. No new statement issue. C1 handles deterministic expansion, C2 finished this clause, C3 continues five labels, C6 is on partner and C4–C5 delivered their latest inputs.

### 2026-12-25 16:08 UTC — matrix bounds and selection

Orders of 16:05 read. The two preceding local commits were held for the new order and pushed with this report.

* Section7/Proofs/OutOMatFiveLocal.lean supplies out_o_mat_five_local at a fixed radius under explicit light and heavy bounds. OutOMatFiveHeavy and OutOMatFiveLight restrict the capped-row premise to S₀ and use the appropriate near predicate. All seven public declarations in these files passed isolated builds and #print axioms with propext, Classical.choice and Quot.sound. Local maxHeartbeats 750000 in Local and Light.
* Section7/Proofs/OutOMatScales.lean and OutOMatPay.lean supply out_o_mat_displacement hn L ho and out_o_mat_pay. The displacement q/Z₀ has exponent −289384.5. The unit and four-label costs after scaling have exponent at most −119326.5. The five-label incidence term after τ h² is at most −120994 at β = 739/1000. The target p h is −119268 in eta units. Both declarations passed isolated builds and #print axioms with propext, Classical.choice and Quot.sound. No override or open input.

C1 continues deterministic expansion, C3 uniform selection, C6 partner. C2, C4 and C5 have delivered their latest files. No statement issue. The translated OutTests assembly will use separate inputs for W2.

### 2026-12-25 16:15 UTC — Combine the six estimates for the outer matrix test

C3 supplied the two five-label placements and their joint witness with the four other estimates. Use `out_o_mat_inputs_test P hP Bs T pad Cf cf κ a hκ ha`. Files OutOMatFiveGrid, OutOMatFiveTest, OutOMatInputs, OutOMatInputTest. Local limits 750000 in the first two and 650000 in the last. Slot compilation and axiom checks passed with only propext, Classical.choice and Quot.sound. No open hypotheses or statement issues. Independent audit matched the inputs to the matrix expansion and checked the three previously delivered mark fields and full impulse tail. C1 handles deterministic reduction and its translated version, C6 partner, C2–C5 next the translated inputs. Coordinator assembles the ordinary node.

### 2026-12-25 16:17 UTC — Prove the outer matrix clause and assemble one product-law witness

The proof term for SignedNodes.out_tests is `ChaosF.Proofs.out_o_tests P hP Bs T pad Cf cf κ a χ hχ hκ ha`. It combines `out_o_mat_test P hP Bs T pad Cf cf κ (a+1) hκ (by linarith)` with the other three clauses. No open hypotheses. Files OutOMatDetPoint, OutOMatDetRows, OutOMatDetTw, OutOMatDet, OutOMatCompare, OutOMatDev, OutOMatAbsorb, OutOMatLog, OutOMatFinish and OutOFinal. Local limits 650000 in OutOMatDet and OutOMatFinish. Slot builds and axiom checks passed with only propext, Classical.choice and Quot.sound. Whole SignedNodes compilation and node audit still pending, so the closing edit follows separately. C1 and C3 work on translated conditional prices and five labels, C6 finishes partner, C2/C4/C5 next on translated fields. No statement issues.

### 2026-12-25 16:22 UTC — Prove the translated partner clause of MarkSums

W2 can use `ChaosF.Proofs.arr_hat_marker_partner P hP Bs T pad Cf cf κ a χ hχ hκ ha` from ArrHatPartnerFinal. The near proof uses vanishing at the initial time and the short suffix estimate with 2^k branch choices on k pairs, then the reference class below the fine radius. The far proof uses the translated class. Together with slow, fourth and third, all four requested marker fields are now available on arr_hat_On. No open hypotheses. Files ArrHatPartner (600000), ArrHatPartnerFar, ArrHatPartnerHitSum, ArrHatPartnerHits (700000 each), ArrHatPartnerNear and ArrHatPartnerMass (740000 each), ArrHatPartnerTime (390000), ArrHatPartnerFinal (580000), ArrHatPartnerGuard, ArrHatPartnerNearEvent and ArrHatPartnerNearGeom (default). All caps local. All modules compiled. Independent auditor verified the exact field against the frozen OffGood law and the exact out_tests term, with only propext, Classical.choice and Quot.sound. No statement issues. C1 conditional pair prices, C2 four labels, C3 five labels. C4–C6 next translated receiver, repeated and constant terms. Whole SignedNodes verification in progress.

### 2026-12-25 16:29 UTC — Control translated pair prices with frozen source labels

Theorem `out_o_hat_receiver P hP Bs T pad Cf cf κ a χ hχ hκ ha R E hE n hgood` takes an explicit price estimate hgood and gives the translated receiver test. For each colour the disjoint pair mass conditions on its source labels, and each stage loses at most a fraction 1/2048 of colours. The deterministic matrix reduction `out_o_hat_det` takes six explicit fields OutOHatInputs. Files OutOHatJoin, OutOHatDetInputs, OutOHatDet, OutOHatMassDefs, OutOHatMassFixed, OutOHatMassCompare, OutOHatMass, OutOHatClass, OutOHatProbe, OutOHatPalette, OutOHatFixed, OutOHatEvent, OutOHatPairs, OutOHatApply, OutOHatReceiver. Slot builds and axiom checks passed with only propext, Classical.choice and Quot.sound. Local limits 740000 for OutOHatMass and OutOHatMassCompare, 650000 for OutOHatDet. No statement issues. C1 and C4 next the repeated prices, C2 and C3 the weighted four- and five-label events, C5 the direct price and C6 the unit estimate. Coordinator checks the receiver applications and the whole ordinary node file.

### 2026-12-25 16:33 UTC — Prove the translated constant and four-label estimates

W2 can use `w2_hat_on_to_assembly (out_o_hat_constant P hP Bs T pad Cf cf κ a χ hχ hκ ha)`. Also unconditional are `out_o_hat_four_test P hP Bs T pad Cf cf κ a χ hχ hκ ha` and `out_o_hat_gsecond P hP Bs T pad Cf cf κ a χ hχ hκ ha`. The translated tail still takes out_o_hat_Repeat. The translated matrix reduction takes the six OutOHatInputs, using the coarse threshold for RList and the test threshold for DevBound, both raised to J. Files OutOHatUnit, OutOHatRows, OutOHatConstant, OutOHatTail, OutOHatFiveSetup, OutOHatFour, OutOHatFourEvent, OutOHatFourFixed, OutOHatFourGrid, OutOHatFourIndex, OutOHatFourMean, OutOHatFourRadius, OutOHatFourTrim, OutOHatGFixed, OutOHatGEvent, OutOHatGApply, OutOHatGTest, OutOHatGSecond, OutOHatMatFinish. All slot builds and axiom audits passed with only propext, Classical.choice and Quot.sound. Local limits 750000 in FiveSetup, FourEvent and FourMean, 650000 in Four and FourFixed, 690000 in MatFinish. No statement issues. C1 second near price, C3 five labels, C5 direct price, C2/C4/C6 next Part B. Coordinator combines the fields and prepares the Hilbert–Schmidt estimate. The full ordinary node build is still running.

### 2026-12-25 16:36 UTC — Bound the four-edge integral for the supercritical Hilbert–Schmidt estimate

Part B, ProofsB/VarSup/Cycle.lean. `varSupCycle_le μ A B C D ha hb hc hd U R hab hC hD` bounds the cycle by U R², with the two-edge integral bounded by U and the remaining two rows by R. Also proved the rotation and splitting formulas. The intended use is to integrate first at the vertex with the largest of three successive time separations, then majorise by three powers with exponent −α/3. No open-node hypotheses. Strict slot build and all four axiom checks passed, only propext, Classical.choice and Quot.sound, default heartbeats. No claim yet about the complete P² norm. C6 time integrals, C1–C5 translated estimates and then velocity bounds. Full SignedNodes build ongoing.

### 2026-12-25 16:40 UTC — Integrate the three consecutive time singularities

Part B, VarSup/Weight and TimeWeight. `varSupWeight_chain α T hα hT` gives finiteness on [0,T]⁴ for the three consecutive factors of exponent −α/3. The proof uses α/3 < 1, uniformly bounds the integral at one time and iterates. No open inputs, default heartbeats. Strict slot compilation and axioms passed with propext, Classical.choice and Quot.sound. C6 next Tonelli expansion, C4 velocity estimate, C3 translated five-label test. No statement issue.

### 2026-12-25 16:41 UTC — Close the translated tail and reduce the near field to the W2 partner estimate

The translated tail is unconditional via `w2_hat_on_to_assembly (out_o_hat_tail P hP Bs T pad Cf cf κ a χ hχ hκ ha)`. Near uses `w2_hat_on_to_assembly (out_o_hat_near P hP Bs T pad Cf cf κ a χ hχ hκ ha (w2_hat_prop_partner P hP Bs T pad Cf cf κ (a+1+1) hκ (by linarith) χ hχ))`. The partner input is explicit on this branch. Its exact query is out_o_hat_Partner κ. W2 integration check running separately. Files OutOHatDirectCover (600000), DirectClass (700000), DirectDegree, DirectSum, Direct, Grep, RepeatPos, RepeatBound, RepeatEvent, RepeatIndex, RepeatSecond, Near, NearField, all with OutOHat prefix. All slot builds and axiom checks passed with only propext, Classical.choice and Quot.sound. No statement issue. C3 finishes five labels, coordinator matrix assembly, C2/C4/C6 Part B velocity separation, integral and Tonelli, C1/C5 next Part B.

### 2026-12-25 16:42 UTC — Bound the time-dependent cycle by a product of three singular weights

Part B, VarSup/CycleBound. `varSupCycle_bound h hs ht hu hv` uses the explicit VarSupRows assumptions on a symmetric kernel. Three rotations allow the smallest of the three inverse time powers to be used. The cube identity also holds on the diagonal in the extended nonnegative reals. Default heartbeats, strict slot and axioms passed with propext, Classical.choice and Quot.sound. No open node used. C2/C4 velocity estimates, C6 expansion, coordinator checks integration.

### 2026-12-25 16:42 UTC — Expand the averaged cycle into four time integrals

Part B, VarSup/CycleExpansion. `varSupCycle_expand μ ν K hK` and `varSupKernel_integral_meas ν K hK` for jointly measurable nonnegative kernels with s-finite measures. No open assumptions beyond these parameters. Default heartbeats. Strict slot build and axioms passed with propext, Classical.choice and Quot.sound. C6 completed expansion, coordinator checks its application, C2/C4 velocity estimates.

### 2026-12-25 16:43 UTC — Integrate the four-edge cycle on the whole time interval

Part B, VarSup/CycleFinite. Under VarSupRows μ K α T R, 2 < α < 3, 0 < T and R finite, `varSupCycle_finite h hα hT hR` proves finiteness for the time-integrated kernel. The physical row and product estimates are still needed. Default heartbeats. Strict slot compilation and axiom checks passed with propext, Classical.choice and Quot.sound. Coordinator converts the bound to IsHilbertSchmidtKernel. C2/C4 velocity estimates.

### 2026-12-25 16:44 UTC — Derive the Hilbert–Schmidt square from the two row estimates

Part B, VarSup/Square. `varSupSquare_HS h hα hT hR` gives both finiteness of the nonnegative square integral and IsHilbertSchmidtKernel of the real convolution. The hypothesis h is VarSupRows μ K α T R. Application to the physical frame is in progress. All four declarations compiled and #print axioms passed with only propext, Classical.choice and Quot.sound. No heartbeat override. C2 velocity separation, C4 velocity integral, C5 density envelope, C3 translated five labels.

### 2026-12-25 16:45 UTC — Bound the singular velocity integral by inverse time separation

Part B, VarSup/Velocity. `varSup_velocity α hα` gives a constant uniform for 0 < h ≤ 1 under the explicit lower distance bound h/2, density ≤ 1 and mass ≤ 1. It includes the case of zero distance from the image. Strict slot and axiom checks passed with only propext, Classical.choice and Quot.sound. Default heartbeats. C4 finished the velocity integral, C2 the separation estimate, C1 and C5 handle densities and rows. C3 translated five labels.

### 2026-12-25 16:48 UTC — Separate velocities over short Vlasov time intervals

Part B, VarSup/VelocitySeparation. C2 proved varSup_velocity_separation hf hΦ for the given BaseProfile and IsVlasovFrame. The conclusion holds for every pair of times in a common short interval with lower bound |s−t|/2 times the velocity difference. Local 350000 heartbeats. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). No open lemma used. C1 on physical estimates, C3 finished the translated five-label test, C5 on the density envelope. Coordinator checking the translated matrix, then assembling the physical estimates with the cycle bound. No additional node claimed.

### 2026-12-25 16:48 UTC — Normalize the spatial and velocity density envelope

Part B, VarSup/Envelope. C5 proved varSup_envelope hf by uniform Schwartz decay of order eight. The same measurable weight in position and velocity is bounded by one and has mass at most one. Slot build and axiom check passed (propext, Classical.choice, Quot.sound), no override or open input. C1 finishing physical estimates, C2 and C4 separation and velocity bounds available, C6 cycle expansion complete. Next combine with the frame and check the translated matrix and the whole SignedNodes build.

### 2026-12-25 16:49 UTC — Complete the translated five-label estimate and exterior matrix clause

OutOHatFive{Confidence,Event,Heavy,Index,Light,Local,Mean,Rows,Selected,Shell,Test}, OutOHatMatInputs. C3 proved out_o_hat_five_test P hP Bs T pad Cf cf κ a χ hχ hκ ha. The last translated field is out_o_hat_matrix P hP Bs T pad Cf cf κ a χ hχ hκ ha hf, with hf : arr_hat_On P Bs T pad Cf cf (a+1+1+1+1+1+1) χ (out_o_hat_Partner κ). Supply w2_hat_prop_partner P hP Bs T pad Cf cf κ _ hκ (by linarith) χ hχ from W2. This matrix theorem returns the list-aware form directly. Use w2_hat_on_to_assembly on tail, constant and near. Checking all four in a separate W2 build. Slot checks and standard axioms only (propext, Classical.choice, Quot.sound). Local heartbeats 600000, 650000, 750000. SignedNodes whole-file build continues. C1 on physical estimates, C2 on the grid, C3–C6 preparing further Part B work. No new statement issue.

### 2026-12-25 16:50 UTC — Control single and paired singular kernels in physical variables

Part B, VarSup/PhysicalBound. C1 proved varSup_physical_bound α hα hD g hg hg1 hgm, providing one finite positive row constant for one and two kernels given a product envelope and the velocity separation inequality. Envelope and separation already proved. C4 working on the real convolution, C2 grid completed, C3 scale, C5 Markov. Slot and independent audit passed with propext, Classical.choice, Quot.sound. Local 650000 heartbeats. No added statement assumption or node closure.

### 2026-12-25 16:51 UTC — Construct a finite supercritical time grid

Part B, VarSup/Grid. C2 proved varSup_grid T hT N hN u hu. Grid points lie in [T/2,T], the cardinal is at most (T+2)N exp(8u) and N times the distance to the grid is at most exp(−8u). Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats, no open input. C3 and C5 on the summable bound, C4 real square, coordinator on frame estimates. No headline claim.

### 2026-12-25 16:53 UTC — Identify the real convolution and integrated Schur bound

Part B, VarSup/RealSquare. C4 proved varSupP_row h hT and varSup_real_square_HS h hα hT hR. The latter gives the Hilbert–Schmidt property for the actual real integral in the intermediate variable. Inputs are VarSupRows, the exponent range, positive time and finite row bound. Standard axioms only (propext, Classical.choice, Quot.sound), default heartbeats. Next the frame specialization and higher-order terms. Definition request for the final assembly: please extract the definitions and supporting non-node lemmas of Information/VariantPower, in particular IsSmoothVariantDatum and variantDatumEventSupProbability, for use in ProofsB without importing the frozen node. Until extracted, working with generic types and explicit hypotheses.

### 2026-12-25 16:53 UTC — Apply Markov to the affinity on a finite grid

Part B, VarSup/BadGrid. C5 proved varSup_bad_grid μ g A u b hb h for a measurable family and a common upper bound on its mean positive part. Slot build and axiom check passed with propext, Classical.choice, Quot.sound. Default heartbeats. C1 on Borel–Cantelli, C2 grid finished, C3 scale, C4 real convolution finished, C6 interpolation. No claim on the averaged affinity input.

### 2026-12-25 16:54 UTC — Bound supercritical grid losses by an inverse square

Part B, VarSup/Scale. C3 proved varSup_scale hc hd hA hB and the growth limits for L_N and log N. For 0<c<d the N exp(11 exp(c L_N)) loss with a constant is absorbed by exp(−B exp(d L_N)), leaving N⁻². Default heartbeats. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). C1 Borel–Cantelli, C2 series, C4 Schur, C6 interpolation done, coordinator on the physical and grid assemblies.

### 2026-12-25 16:55 UTC — Prove both kernel estimates in the initial Vlasov frame

Part B, VarSup/Physical. varSup_frame_rows hf hΦ hα supplies VarSupRows for every time in a common short interval with finite R. Only BaseProfile, IsVlasovFrame and 2 < α < 3 are needed. Used pushforward and two-time composition, with the diagonal times handled separately. Local 480000 heartbeats. Slot build and axiom checks passed with propext, Classical.choice, Quot.sound. C2 series, C4 Schur, coordinator on the physical square and the probabilistic assembly. No additional headline closure.

### 2026-12-25 16:55 UTC — Interpolate the affinity bound between grid points

Part B, VarSup/Interpolate. C6 proved varSup_interpolate hC hu N g hg hclose A E hmod hgood he. The modulus, grid-point bound and event-to-affinity comparison enter explicitly. Default heartbeats. Slot build and axiom checks passed with propext, Classical.choice, Quot.sound. C2 series, C4 Schur, coordinator on the physical square and the probabilistic assembly. No additional headline closure.

### 2026-12-25 16:55 UTC — Extract eventual simultaneous success for all reference choices

Part B, VarSup/Eventually. C1 proved varSup_eventually μ B h for any finite choice type from an eventual inverse-square estimate on the exceptional sets. Default heartbeats. Slot build and axiom checks passed with propext, Classical.choice, Quot.sound. C2 series, C4 Schur, coordinator on the physical square and the probabilistic assembly. No additional headline closure.

### 2026-12-25 16:56 UTC — Control convolution on squared kernel integrals by the Schur bound

Part B, VarSup/Schur. C4 proved varSup_schur μ P Q hp hq hs R hr with the exact R² factor via Hölder and Tonelli. Default heartbeats. Slot and axiom check passed with propext, Classical.choice, Quot.sound. C3 on higher powers, C2 series, coordinator assembling the real-square statement and fixed-data extraction.

### 2026-12-25 16:57 UTC — Prove the Hilbert–Schmidt square of the integrated Vlasov kernel

Part B, VarSup/FrameSquare. varSup_frame_square_HS hf hΦ hα uses only BaseProfile α T f, IsVlasovFrame α T f Φ and 2 < α < 3. For some δ ∈ (0,T] and every 0 < t ≤ δ the ordinary real convolution of the TeX P against f₀ is a Hilbert–Schmidt kernel. Independent audit checked the exact two real time integrals and intermediate phase integral. This closes the P² estimate of TeX 2917–2954. Slot build and axiom checks passed with propext, Classical.choice, Quot.sound. Default heartbeats. Next higher-degree remainder and fixed-data extraction. No claim on the full supercritical node.

### 2026-12-25 16:58 UTC — Sum a family with geometrically decaying second moments

Part B, VarSup/Series. C2 proved varSup_series ν F hm B hB hb using an increasing family of partial sums with uniformly bounded second moments. Slot build and axiom checks passed with propext, Classical.choice, Quot.sound. Default heartbeats. Next higher-degree remainder and fixed-data extraction. No claim on the full supercritical node.

### 2026-12-25 16:58 UTC — Iterate the Schur bound from the Hilbert–Schmidt square

Part B, VarSup/Powers. C3 proved varSupPower_meas μ P hp n and varSupPower_bound μ P hp hs R hr n. Power index n+1 represents the kernel of degree n+2. Slot build and axiom checks passed with propext, Classical.choice, Quot.sound. Default heartbeats. Next higher-degree remainder and fixed-data extraction. No claim on the full supercritical node.

### 2026-12-25 17:00 UTC — Extract one sample for all large N and all reference laws

Part F integration: in a separate scratch build against dot/w2 at 7849003b, w2_hat_out_assemble accepted all four fields with no open clause. Apply w2_hat_on_to_assembly to out_o_hat_tail, out_o_hat_constant and out_o_hat_near and pass out_o_hat_matrix directly, all at a+1+1. The latter two take w2_hat_prop_partner P hP Bs T pad Cf cf κ _ hκ (by linarith) χ hχ at a+4 and a+8 (successive additions of 1). Axioms propext, Classical.choice, Quot.sound. No W2 file changed. Scratch limit 600000. Whole SignedNodes build in progress.
Part B, VarSup/Selection. varSup_select μ good hg F E hT hc hd hA hB hmean hmod he proves the event supremum for one sample, both reference laws and all large N. Explicit inputs are smooth-data support, a measurable mean affinity estimate A exp(−B exp(d L_N)), modulus and event comparison. Default heartbeats and standard axioms only. Next generalize the posterior bound, whose current theorem assumes IsRieszParticleFlow 2, and specialize the kernel series.

### 2026-12-25 17:00 UTC — Sum the supercritical kernel majorant from degree two

Part B, VarSup/Majorant. C5 proved varSupMajorant_finite μ P hp hs R hr D hD hsmall hsq. The degree n+2 term has factor (n+3)D^(n+2), and 2DR ≤ 1/2 suffices for the squared integral of the sum to be finite. Slot build and axiom check passed (propext, Classical.choice, Quot.sound), default heartbeats. No identification of the operator remainder claimed. Next specialize to the frame and generalize the posterior estimate.

### 2026-12-25 17:02 UTC — Extend the posterior density identities to Riesz flows

Part B, VarSup/PosteriorMeasure. varSup_posteriorPointwiseAffinity_eq_densityIntegral hS hf0dens hqtdens hf0meas hqtmeas and the supporting density identities now use IsRieszParticleFlow postα S for arbitrary postα. Adapted the proofs from Information/PosteriorMeasure, without changing any existing file or definition. Slot and axiom checks passed, default heartbeats, propext, Classical.choice, Quot.sound. C1 and C2 on the expansion, C6 frame majorant, coordinator on posterior generalization.

### 2026-12-25 17:03 UTC — Extend the initial likelihood concentration to arbitrary Riesz flows

Part B, VarSup/PosteriorGood. varSup_hoeffding_goodPoint_P0_proof (postα := α) uses the inverse flow on collision-free configurations. The exceptional collision set is null by absolute continuity. Slot build and axiom checks passed (propext, Classical.choice, Quot.sound). Default heartbeats. C1 signed Dyson terms, C3 smooth dyadic scale, C4 generator estimate, coordinator on posterior and remainder assembly.

### 2026-12-25 17:04 UTC — Sum the kernel majorant on a common short interval

Part B, VarSup/FrameMajorant. C6 proved varSup_frame_majorant hf hΦ hα D hD for any fixed finite coefficient D. The short interval is chosen before t. Slot build and axiom checks passed (propext, Classical.choice, Quot.sound). Default heartbeats. C1 signed Dyson terms, C3 smooth dyadic scale, C4 generator estimate, coordinator on posterior and remainder assembly.

### 2026-12-25 17:04 UTC — Compose integrated powers and prove symmetry

Part B, VarSup/PowerProduct. C2 proved varSupPower_mul μ P hp n m x z and varSupPower_symm μ P hp hs n x z without any open input. Slot build and axiom checks passed (propext, Classical.choice, Quot.sound). Default heartbeats. C1 signed Dyson terms, C3 smooth dyadic scale, C4 generator estimate, coordinator on posterior and remainder assembly.

### 2026-12-25 17:04 UTC — Dominate the ordered time integrals by kernel powers

Part B, VarSup/Dyson. C1 proved varSupDyson_meas h n and varSupDyson_le h n ht x z by ordered time integration and Tonelli from VarSupRows. Default heartbeats. Slot build and axiom check passed with propext, Classical.choice, Quot.sound. C1 signed recursion, C3 dyadic scale, C4 generator, coordinator on degree products and posterior.

### 2026-12-25 17:06 UTC — Bound the pulled-back generator by the singular frame kernel

Part B, VarSup/Generator. C4 proved varSup_generator_bound hf Φ, with D given by the product of the score bound and one plus the field bound. Slot build and axiom checks passed (propext, Classical.choice, Quot.sound). Default heartbeats. Next sum the signed coefficients, continue the posterior generalization and specialize the selected block.

### 2026-12-25 17:06 UTC — Dominate the signed ordered terms by integrated powers

Part B, VarSup/SignedDyson. C1 proved varSupSignedDyson_meas μ A hA n and varSupSignedDyson_le h A D hD hA n ht x z. The signed generator is explicit, allowing the choice of its negative for the evolution. Slot build and axiom checks passed (propext, Classical.choice, Quot.sound). Default heartbeats. Next sum the signed coefficients, continue the posterior generalization and specialize the selected block.

### 2026-12-25 17:06 UTC — Check the smooth dyadic block against posterior scale constraints

Part B, VarSup/Dyadic. C3 proved varSup_dyadic D for any fixed D with ε=1/100000. It supplies m=2^j comparable to exp(ε L_N), verifies m≤N^(1/10000) and the smooth amplitude m^(−D−log(2+j))≥N^(−1/100). Slot build and axiom checks passed (propext, Classical.choice, Quot.sound). Default heartbeats. Next sum the signed coefficients, continue the posterior generalization and specialize the selected block.

### 2026-12-25 17:06 UTC — Bound every coefficient of the product series from degree two

Part B, VarSup/Degree. varSupDegree_le μ P hp hs D B hb n x z gives the factor (n+3)D^(n+2) at degree n+2, counting the two endpoint coefficients and n+1 products. Slot build and axiom checks passed (propext, Classical.choice, Quot.sound). Default heartbeats. Next sum the signed coefficients, continue the posterior generalization and specialize the selected block.

### 2026-12-25 17:11 UTC — Identify the global likelihood and affinity for Riesz flows

Part B, VarSup/PosteriorGlobal. varSup_affinityGlobal_agree hk S D a t ha x hx hS hD and supporting mass and measurability statements extend the proofs from PosteriorGlobalDensity, PosteriorDensityMass and PosteriorLikelihoodMeasurable to any Riesz exponent. Default heartbeats. Slot build and axiom checks passed (propext, Classical.choice, Quot.sound). Coordinator on the two assemblies, C6 on exact parameter resampling. No headline closure claimed.

### 2026-12-25 17:11 UTC — Prove the posterior cube bound for Riesz flows

Part B, VarSup/PosteriorCube. varSup_posteriorCubeBound hk S D a t ha hS hD with the derivative, cube, spectral and rate parameters of PosteriorCubeData. The flow exponent is now arbitrary. Local 750000 heartbeats. Slot build and axiom checks passed (propext, Classical.choice, Quot.sound). Coordinator on the two assemblies, C6 on exact parameter resampling. No headline closure claimed.

### 2026-12-25 17:11 UTC — Prove joint measurability of the signed pulled-back generator

Part B, VarSup/FrameGenerator. varSupGenerator_meas hf hΦ hα for the clamped representative. varSupGenerator_eq hs x z removes the clamp on the profile interval. Default heartbeats. Slot build and axiom checks passed (propext, Classical.choice, Quot.sound). Coordinator on the two assemblies, C6 on exact parameter resampling. No headline closure claimed.

### 2026-12-25 17:11 UTC — Prove convergence and the Hilbert–Schmidt property under a square majorant

Part B, VarSup/SumHS. C2 proved varSup_sum_HS μ B hb G hg hfin hle. Default heartbeats. Slot build and axiom checks passed (propext, Classical.choice, Quot.sound). Coordinator on the two assemblies, C6 on exact parameter resampling. No headline closure claimed.

### 2026-12-25 17:11 UTC — Choose a smooth dyadic block above the encounter cutoff

Part B, VarSup/Block. varSup_block hα D m₀ and varSup_posterior_lower ha hb hm h combine the smooth amplitude and scale selection with the infimum on the doubled box. The lower bound on the information matrix still enters explicitly. Default heartbeats. Slot build and axiom checks passed (propext, Classical.choice, Quot.sound). Coordinator on the two assemblies, C6 on exact parameter resampling. No headline closure claimed.

### 2026-12-25 17:12 UTC — Sum the signed kernel expansion from degree two

Part B, VarSup/Remainder. varSup_remainder h hT A hm D hD hA hfin proves absolute summability almost everywhere and the Hilbert–Schmidt property of the sum under the explicit majorant bound. Slot build and axiom checks passed (propext, Classical.choice, Quot.sound). Default heartbeats. C4 and C5 on the reference-law comparison, C6 resampling done, coordinator on posterior and product assembly.

### 2026-12-25 17:12 UTC — Specialize the signed kernel series to the Vlasov frame

Part B, VarSup/FrameRemainder. varSup_frame_remainder hf hΦ hα has only the profile, frame and 2 < α < 3 as inputs. This is the kernel series. Its identification with the propagator remainder remains separate. Slot build and axiom checks passed (propext, Classical.choice, Quot.sound). Default heartbeats. C4 and C5 on the reference-law comparison, C6 resampling done, coordinator on posterior and product assembly.

### 2026-12-25 17:13 UTC — Prove the uniform large-N posterior estimate for Riesz flows

Part B, VarSup/PosteriorLarge. varSup_posterior_largeN (postα := α) c C Cstar hc hC hCs generalizes the two k regimes of PosteriorLargeN with all derivative, spectral, density, parameter and particle count hypotheses preserved. Local 750000 heartbeats. Slot build and axiom checks passed (propext, Classical.choice, Quot.sound). Next apply the posterior bound to one dyadic block, use the event comparison from C4 and C5 and apply the simultaneous selection proof. Regularity and the information lower bound remain outstanding.

### 2026-12-25 17:13 UTC — Extend the full posterior lemma to general Riesz exponents

Part B, VarSup/Posterior. varSup_posterior (postα := α) c C hc hC proves both branches of the posterior lemma with IsRieszParticleFlow α S in place of the Coulomb specialization. Adapted PosteriorHeadline without editing the frozen lemma. Local 550000 heartbeats. Slot build and axiom checks passed (propext, Classical.choice, Quot.sound). Next apply the posterior bound to one dyadic block, use the event comparison from C4 and C5 and apply the simultaneous selection proof. Regularity and the information lower bound remain outstanding.

### 2026-12-25 17:13 UTC — Resample one coordinate in the infinite parameter law

Part B, VarSup/Resample. C6 proved varSup_update μ j by finite cylinders. The background remains the full product space. Default heartbeats. Slot build and axiom checks passed (propext, Classical.choice, Quot.sound). Next apply the posterior bound to one dyadic block, use the event comparison from C4 and C5 and apply the simultaneous selection proof. Regularity and the information lower bound remain outstanding.

### 2026-12-25 17:14 UTC — Lift an active-block estimate to the fixed infinite law

Part B, VarSup/BlockLaw. varSup_law_bound ell D j F hF b h lifts a uniform conditional bound with a fixed background to the entire product law. varSup_law_box ell D gives simultaneous support. Slot build and axiom checks passed (propext, Classical.choice, Quot.sound). Default heartbeats. Next assemble the posterior, event comparison and selection for the given law. The analytic family is still a hypothesis.

### 2026-12-25 17:14 UTC — Prove absolute continuity and the volume affinity identity

Part B, VarSup/Domination. C4 proved varSup_domination hS hf hq hmf hmq t and varSup_product_affinity hS hf hq hmf hmq t for positive measurable probability densities and any Riesz flow. Slot build and axiom checks passed (propext, Classical.choice, Quot.sound). Default heartbeats. Next assemble the posterior, event comparison and selection for the given law. The analytic family is still a hypothesis.

### 2026-12-25 17:15 UTC — Compare log-likelihood events with the affinity

Part B, VarSup/Event. C5 proved varSup_event F Q hac u for probability laws with F absolutely continuous with respect to Q. Slot build and axiom checks passed (propext, Classical.choice, Quot.sound). Default heartbeats. Next assemble the posterior, event comparison and selection for the given law. The analytic family is still a hypothesis.

### 2026-12-25 17:16 UTC — Derive the supercritical mean affinity from block information

Part B, VarSup/Average. varSup_average S f q m₀ hα hT hc hC hb hCs hS hm hI gives 2 exp(−B exp(d L_N)) for fixed positive B,d, uniformly on [T/2,T]. hI is VarSupInformation: dimension, spectra, parameter derivatives, density hypotheses and the m^(2(α−2)) information lower bound on doubled boxes after resampling. hS and hm require Riesz flows and measurable affinity. No averaged affinity estimate assumed. Local 450000 heartbeats, slot and standard axiom checks passed (propext, Classical.choice, Quot.sound). Next selection and application to the frozen statement with the missing family explicit.

### 2026-12-25 17:16 UTC — Derive the uniform supercritical event bound for a single parameter

Part B, VarSup/Conclusion. varSup_conclusion S f q m₀ hα hT hc hC hb hCs hS hf hq hm hmod hI now gives the supremum over [T/2,T] with one parameter, one threshold N₀, one positive exponent and one prefactor for all reference choices. Explicit inputs are the analytic family, probability densities, flow, measurable affinity and its modulus, and VarSupInformation. No assumption on the mean affinity or the event bound. Default heartbeats, slot and axiom check passed (propext, Classical.choice, Quot.sound). Next check the exact frozen conclusion in a scratch copy of its definitions, then work on the information and regularity inputs. Node remains open.

### 2026-12-25 17:24 UTC — Compose represented Schur kernels

Part B, VarSup/Compose. C1 varSup_rep_comp under Schur and representation hypotheses. Conditional specialization of varSup_conclusion to the exact frozen target also compiled against a scratch copy of the definitions, pending extraction. It uses the smooth family, parameter measurability, time modulus and VarSupInformation, all still open. Slot build and axiom checks passed (propext, Classical.choice, Quot.sound). Default heartbeats. C1 degree representation, C2 counting measure, C3 norm series, coordinator time integral. C4–6 next frame and operator assembly. No node closure yet.

### 2026-12-25 17:24 UTC — Integrate represented operators by duality

Part B, VarSup/Integrate. Coordinator varSup_integral_rep assuming integrability, joint pairings and Schur or HS bound. Slot build and axiom checks passed (propext, Classical.choice, Quot.sound). Default heartbeats. C1 degree representation, C2 counting measure, C3 norm series, coordinator time integral. C4–6 next frame and operator assembly. No node closure yet.

### 2026-12-25 17:24 UTC — Identify the higher operator coefficients

Part B, VarSup/OperatorSeries. C3 varSupOpDegree_sum for absolutely convergent operator series. Slot build and axiom checks passed (propext, Classical.choice, Quot.sound). Default heartbeats. C1 degree representation, C2 counting measure, C3 norm series, coordinator time integral. C4–6 next frame and operator assembly. No node closure yet.

### 2026-12-25 17:24 UTC — Control rows and columns under kernel operations

Part B, VarSup/Uniform. C3 VarSupUniform.schur, flip, add, comp. Slot build and axiom checks passed (propext, Classical.choice, Quot.sound). Default heartbeats. C1 degree representation, C2 counting measure, C3 norm series, coordinator time integral. C4–6 next frame and operator assembly. No node closure yet.

### 2026-12-25 17:24 UTC — Bound joint kernel pairings by an integrable envelope

Part B, VarSup/Joint. C6 varSup_joint for Schur or HS majorants. Slot build and axiom checks passed (propext, Classical.choice, Quot.sound). Default heartbeats. C1 degree representation, C2 counting measure, C3 norm series, coordinator time integral. C4–6 next frame and operator assembly. No node closure yet.

### 2026-12-25 17:24 UTC — Identify the linearised flow and the first degree term

Part B, VarSup/OpFlow. C4 varSup_op_flow hf D and varSup_op_first with continuous extension. Slot build and axiom checks passed (propext, Classical.choice, Quot.sound). Default heartbeats. C1 degree representation, C2 counting measure, C3 norm series, coordinator time integral. C4–6 next frame and operator assembly. No node closure yet.

### 2026-12-25 17:26 UTC — Represent each covariance coefficient by its kernel

Part B, VarSup/DegreeRep. C1 varSup_degree_rep B A hu hr n. Slot build and axiom checks passed (propext, Classical.choice, Quot.sound). Default heartbeats. Inputs are represented coefficients with uniform Schur bounds, absolute norm convergence and square-integrable envelope as applicable. C4 generator representation, C5 operator sum, coordinator time integration, C1–3 and C6 next analytic estimates.

### 2026-12-25 17:26 UTC — Sum the norms of the covariance coefficients

Part B, VarSup/OpNorm. C3 varSupOpDegree_norm B hs. Slot build and axiom checks passed (propext, Classical.choice, Quot.sound). Default heartbeats. Inputs are represented coefficients with uniform Schur bounds, absolute norm convergence and square-integrable envelope as applicable. C4 generator representation, C5 operator sum, coordinator time integration, C1–3 and C6 next analytic estimates.

### 2026-12-25 17:26 UTC — Pass from absolute convergence to a represented operator sum

Part B, VarSup/CountRep. C2 varSup_count_rep A K ha hr hm G hg hfin hle. Slot build and axiom checks passed (propext, Classical.choice, Quot.sound). Default heartbeats. Inputs are represented coefficients with uniform Schur bounds, absolute norm convergence and square-integrable envelope as applicable. C4 generator representation, C5 operator sum, coordinator time integration, C1–3 and C6 next analytic estimates.

### 2026-12-25 17:28 UTC — Preserve uniform Schur control under time integration

Part B, VarSup/TimeRep. Coordinator varSup_time_rep A K ha hm ht h hr. Slot build and axiom checks passed (propext, Classical.choice, Quot.sound). Default heartbeats. C4 and coordinator specializing to the frame and propagator, C6 affinity measurability, C1–3 and C5 next time modulus.

### 2026-12-25 17:28 UTC — Represent the positive degree propagator terms

Part B, VarSup/DysonRep. Coordinator varSup_dyson_rep A K ha hm h n from a continuous family whose negative has a uniform kernel. Slot build and axiom checks passed (propext, Classical.choice, Quot.sound). Default heartbeats. C4 and coordinator specializing to the frame and propagator, C6 affinity measurability, C1–3 and C5 next time modulus.

### 2026-12-25 17:28 UTC — Transfer the square integrable kernel expansion to the operator

Part B, VarSup/SeriesHS. C5 varSup_series_HS h hT A hm D hD hA hfin B ha hu hr under the majorant and coefficient hypotheses. Slot build and axiom checks passed (propext, Classical.choice, Quot.sound). Default heartbeats. C4 and coordinator specializing to the frame and propagator, C6 affinity measurability, C1–3 and C5 next time modulus.

### 2026-12-25 17:31 UTC — Establish Schur control for the represented generator

Part B, VarSup/GeneratorRep. C4 varSup_generator_rep hf D hα A heq from the profile, propagator and continuous extension agreement. Slot build and axiom checks passed (propext, Classical.choice, Quot.sound). Default heartbeats. C5 and coordinator uniform norm, C1 and C2 time modulus, C3 C4 C6 next density and transport estimates. Smooth family and information estimates remain open.

### 2026-12-25 17:31 UTC — Identify the supercritical Hilbert–Schmidt covariance remainder

Part B, VarSup/OperatorHS. Coordinator varSup_operator_HS hf D hα. With BaseProfile, LinearisedPropagatorData and 2 < α < 3, U†U−1+J_t is Hilbert–Schmidt for every positive time up to a common δ. No extra coefficient or kernel inputs. Independent statement / build / axioms audit passed. Uniform norm estimate follows separately. Slot build and axiom checks passed (propext, Classical.choice, Quot.sound). Default heartbeats. C5 and coordinator uniform norm, C1 and C2 time modulus, C3 C4 C6 next density and transport estimates. Smooth family and information estimates remain open.

### 2026-12-25 17:31 UTC — Derive affinity measurability from joint density measurability

Part B, VarSup/ParamMeas. C6 varSup_affinity_meas S f q N i t hS hf hq hp assumes particle flow, joint measurability and nonnegative initial family. Slot build and axiom checks passed (propext, Classical.choice, Quot.sound). Default heartbeats. C5 and coordinator uniform norm, C1 and C2 time modulus, C3 C4 C6 next density and transport estimates. Smooth family and information estimates remain open.

### 2026-12-25 17:35 UTC — Control the selected basis sum by the kernel norm

Part B, VarSup/KernelBound. C5 varSup_kernel_bound hK hT ht. The preceding three commits were published via the connector during a CLI credential outage. The identical local and remote trees have been merged. Slot build and axiom checks passed (propext, Classical.choice, Quot.sound). Default heartbeats. Next C1–C6 and coordinator time modulus and information estimates. No closure of the frozen variant theorem yet.

### 2026-12-25 17:35 UTC — Bound every earlier propagator remainder by one endpoint kernel

Part B, VarSup/SeriesBound. Coordinator varSup_series_bound under the represented series and endpoint majorant hypotheses. Slot build and axiom checks passed (propext, Classical.choice, Quot.sound). Default heartbeats. Next C1–C6 and coordinator time modulus and information estimates. No closure of the frozen variant theorem yet.

### 2026-12-25 17:35 UTC — Prove a uniform bound for the supercritical covariance remainder

Part B, VarSup/OperatorBound. Coordinator varSup_operator_bound hf D hα. For any BaseProfile, LinearisedPropagatorData and 2 < α < 3 there are δ ∈ (0,T] and M ≥ 0 such that the squared Hilbert–Schmidt norm of U†U−I+J_t is at most M for all t ∈ [0,δ], including zero. Uses no extra kernel inputs. Not yet uniform over the family of profiles. Slot build and axiom checks passed (propext, Classical.choice, Quot.sound). Default heartbeats. Next C1–C6 and coordinator time modulus and information estimates. No closure of the frozen variant theorem yet.

### 2026-12-25 17:35 UTC — Integrate a pointwise density derivative in time and space

Part B, VarSup/TimeL1. C2 varSup_time_L1 assumes measurable derivative, pointwise FTC hypotheses and integrated derivative bound. Slot build and axiom checks passed (propext, Classical.choice, Quot.sound). Default heartbeats. Next C1–C6 and coordinator time modulus and information estimates. No closure of the frozen variant theorem yet.

### 2026-12-25 17:35 UTC — Bound the product density distance by the one particle distance

Part B, VarSup/TensorDist. C1 varSup_product_prob N hf hm and varSup_tensor_dist N hf hg hm hn under positive measurable probability densities. Slot build and axiom checks passed (propext, Classical.choice, Quot.sound). Default heartbeats. Next C1–C6 and coordinator time modulus and information estimates. No closure of the frozen variant theorem yet.

### 2026-12-25 17:38 UTC — Bound density transport using the initial directional derivative

Part B, VarSup/Transport. Coordinator varSup_transport hS F hf G hm he s t hst by volume preservation and FTC. Slot build and axiom checks passed (propext, Classical.choice, Quot.sound). Default heartbeats. Next C2 C4 pair and product bounds, coordinator time modulus, C1 C3 C5 C6 reference and information estimates. Independent uniform operator audit passed for a single profile.

### 2026-12-25 17:38 UTC — Control the variation of an affinity by square root distance

Part B, VarSup/Hellinger. C3 varSup_hellinger uses nonnegative integrable densities and unit mass for the common factor. Slot build and axiom checks passed (propext, Classical.choice, Quot.sound). Default heartbeats. Next C2 C4 pair and product bounds, coordinator time modulus, C1 C3 C5 C6 reference and information estimates. Independent uniform operator audit passed for a single profile.

### 2026-12-25 17:38 UTC — Express the affinity by the transported density

Part B, VarSup/AffinityFormula. C6 varSup_joint_prob and varSup_affinity_formula for measurable positive probability densities and a particle flow. Slot build and axiom checks passed (propext, Classical.choice, Quot.sound). Default heartbeats. Next C2 C4 pair and product bounds, coordinator time modulus, C1 C3 C5 C6 reference and information estimates. Independent uniform operator audit passed for a single profile.

### 2026-12-25 17:40 UTC — Integrate the weighted ordered pair sum under the product law

Part B, VarSup/PairRate. C2 varSup_pair_rate with measurable weights, uniform row bound and N ≥ 2. Slot build and axiom checks passed (propext, Classical.choice, Quot.sound). Default heartbeats. C1 product rate integration, coordinator reduction of the analytic inputs, auditor full SignedNodes, C2–6 next reference and information estimates.

### 2026-12-25 17:40 UTC — Differentiate the initial product density along the particle field

Part B, VarSup/ProductRate. C4 varSup_rate_le α hf hp Z assumes positive C¹ initial density. Slot build and axiom checks passed (propext, Classical.choice, Quot.sound). Default heartbeats. C1 product rate integration, coordinator reduction of the analytic inputs, auditor full SignedNodes, C2–6 next reference and information estimates.

### 2026-12-25 17:40 UTC — Deduce the square root time modulus from two integrated rates

Part B, VarSup/Modulus. Coordinator varSup_affinity_modulus hS hf hd hq hr hmq hmr hc hD hb t s hl, given initial integrated rate ≤ CN and one-particle reference L¹ distance ≤ D|t−s|. No time derivative of the transported singular measure is assumed. Slot build and axiom checks passed (propext, Classical.choice, Quot.sound). Default heartbeats. C1 product rate integration, coordinator reduction of the analytic inputs, auditor full SignedNodes, C2–6 next reference and information estimates.

### 2026-12-25 17:40 UTC — Close the frozen ordinary out_tests declaration

Closed ChaosF.S7.out_tests with the term
`ChaosF.Proofs.out_o_tests P hP Bs T pad Cf cf κ a χ hχ hκ ha`.
Only the public import of OutOFinal and the body of out_tests changed. No extra hypotheses, default heartbeats. Slot build of the entire SignedNodes file passed, 740/740 modules in the dependency run. Independent comparison to origin/main, whole-file build review and exact-type Lean check passed; #print axioms ChaosF.S7.out_tests gives [propext, Classical.choice, Quot.sound]. The separate hat_tests assembly remains with W2. All four markers and the four translated inputs are already pushed. C1 and C3 now work on the initial rate, coordinator on the reference rate, C2 C4 C5 C6 next family and information estimates. No closure claimed for Part B.

### 2026-12-25 17:43 UTC — Integrate the initial product rate against the singular field

Part B, VarSup/RateIntegral. C1 varSup_rate_integral hα hf hd N hN C hr, given positive C¹ density and spatial row control. Local 450000 heartbeats. Slot build and axiom checks passed (propext, Classical.choice, Quot.sound). Next C5 spatial row, coordinator time modulus assembly. C1–4 C6 next analytic family and information estimates. The independent translated assembly audit passed, separate from the W2 hat_tests node.

### 2026-12-25 17:43 UTC — Obtain a common product envelope from zeroth order decay

Part B, VarSup/DecayEnvelope. Coordinator varSup_decay_envelope C hC for all positive functions with the given decay constant. Default heartbeats. Slot build and axiom checks passed (propext, Classical.choice, Quot.sound). Next C5 spatial row, coordinator time modulus assembly. C1–4 C6 next analytic family and information estimates. The independent translated assembly audit passed, separate from the W2 hat_tests node.

### 2026-12-25 17:43 UTC — Derive integrability of the first derivative and velocity moment

Part B, VarSup/RapidMoment. C3 varSup_rapid_moment hf hc h from tenth-power decay of the first derivative. Default heartbeats. Slot build and axiom checks passed (propext, Classical.choice, Quot.sound). Next C5 spatial row, coordinator time modulus assembly. C1–4 C6 next analytic family and information estimates. The independent translated assembly audit passed, separate from the W2 hat_tests node.

### 2026-12-25 17:43 UTC — Control the time variation of the Vlasov density on the closed interval

Part B, VarSup/ReferenceRate. Coordinator varSup_reference_deriv and varSup_reference_dist use the classical equation, spatial derivative decay and a field bound. Default heartbeats. Slot build and axiom checks passed (propext, Classical.choice, Quot.sound). Next C5 spatial row, coordinator time modulus assembly. C1–4 C6 next analytic family and information estimates. The independent translated assembly audit passed, separate from the W2 hat_tests node.

### 2026-12-25 17:46 UTC — Control the field and spatial row by a common decay constant

Part B, VarSup/FieldRow. C5 varSup_field_row hα C hc for any positive measurable density obeying the chosen decay bound. Slot build and axiom checks passed (propext, Classical.choice, Quot.sound). Default heartbeats. C1–6 and coordinator next family and information gap. No closure of theorem_variant_supercritical.

### 2026-12-25 17:46 UTC — Choose the two integrated rate constants before the particle number

Part B, VarSup/UniformRates. Coordinator varSup_uniform_rates hα hf hd g hzero hT hreg he hp hdec from the initial datum, zero-cutoff classical equation, positive probability densities, uniform rapid decay. The scratch exact specialization to the VariantPower target now derives the time modulus and affinity measurability for both choices; all axioms standard. Still assumes a smooth family, measurable initial and profile densities (nonnegative initial family), and VarSupInformation on doubled boxes. Definitions remain in the frozen VariantPower and Fixed nodes; extraction still needed for a direct import. Slot build and axiom checks passed (propext, Classical.choice, Quot.sound). Default heartbeats. C1–6 and coordinator next family and information gap. No closure of theorem_variant_supercritical.

### 2026-12-25 17:49 UTC — Quantify the square moment bound for the majorant series

Part B, VarSup/CommonSeries. C3 varSupMajorant_bound under row smallness and a finite square moment. Default heartbeats. Slot build and axiom checks passed (propext, Classical.choice, Quot.sound). Part B next C1–C6 and coordinator family construction and information estimates. Full theorem still open.

### 2026-12-25 17:49 UTC — Choose the square bound before the probability measure

Part B, VarSup/CommonSquare. Coordinator varSup_common_square hα hT hR with shared two-edge and row bounds. Default heartbeats. Slot build and axiom checks passed (propext, Classical.choice, Quot.sound). Part B next C1–C6 and coordinator family construction and information estimates. Full theorem still open.

### 2026-12-25 17:49 UTC — Choose the endpoint majorant bound before the kernel

Part B, VarSup/CommonMajorant. Coordinator varSup_common_majorant hα hτ D R hD hR. Default heartbeats. Slot build and axiom checks passed (propext, Classical.choice, Quot.sound). Part B next C1–C6 and coordinator family construction and information estimates. Full theorem still open.

### 2026-12-25 17:49 UTC — Choose the generator bound before the Vlasov profile

Part B, VarSup/CommonGenerator. C5 varSup_common_generator hα E S hE hS from common field and score bounds. Default heartbeats. Slot build and axiom checks passed (propext, Classical.choice, Quot.sound). Part B next C1–C6 and coordinator family construction and information estimates. Full theorem still open.

### 2026-12-25 17:49 UTC — Choose the uniform row bound before the Vlasov frame

Part B, VarSup/CommonRows. C4 varSup_common_rows hα hT L C hL hC given common field Lipschitz and density decay bounds. Local 350000 and 480000 heartbeats. Slot build and axiom checks passed (propext, Classical.choice, Quot.sound). Part B next C1–C6 and coordinator family construction and information estimates. Full theorem still open.

### 2026-12-25 17:50 UTC — Bound the supercritical covariance remainder uniformly over profiles

Part B, VarSup/CommonOperator. Coordinator varSup_common_operator hα hT L H E S hL hH hE hS. δ and squared HS norm bound M are fixed before the profile, propagator and t ∈ [0,δ]. Assumes BaseProfile, LinearisedPropagatorData and the four common bounds (field Lipschitz, density decay, field size, score size). Default heartbeats. Slot build and axiom checks passed (propext, Classical.choice, Quot.sound). Part B next C1–C6 and coordinator family construction and information estimates. Full theorem still open.

### 2026-12-25 17:53 UTC — Derive a frame bound from the initial Gram matrix

Part B, VarSup/GramFrame. C6 varSup_gram_frame v B hb hv x. Slot build and axiom checks passed (propext, Classical.choice, Quot.sound). Default heartbeats. Remaining C1–6 and coordinator work is the smooth measurable family, parameter-score transport, derivative and spectral control, mixture error and encounters uniformly on doubled boxes.

### 2026-12-25 17:53 UTC — Separate the reference and covariance errors

Part B, VarSup/GramError. Coordinator varSup_gram_error v U J H K M hk hm compares the Fisher difference to the compression of −J. Slot build and axiom checks passed (propext, Classical.choice, Quot.sound). Default heartbeats. Remaining C1–6 and coordinator work is the smooth measurable family, parameter-score transport, derivative and spectral control, mixture error and encounters uniformly on doubled boxes.

### 2026-12-25 17:53 UTC — Compress a Hilbert–Schmidt operator without dimension loss

Part B, VarSup/Compression. C4 varSup_compression v B hb hv R hR, cost B² for the squared norm. Slot build and axiom checks passed (propext, Classical.choice, Quot.sound). Default heartbeats. Remaining C1–6 and coordinator work is the smooth measurable family, parameter-score transport, derivative and spectral control, mixture error and encounters uniformly on doubled boxes.

### 2026-12-25 17:53 UTC — Convert the smallest-scale entry bounds into the supercritical power

Part B, VarSup/ScaleGap. C2 varSup_scale_gap hα a b M ha hb with ≥ a m^10 entries of size ≥ b m^(α−7) and fixed squared error. Slot build and axiom checks passed (propext, Classical.choice, Quot.sound). Default heartbeats. Remaining C1–6 and coordinator work is the smooth measurable family, parameter-score transport, derivative and spectral control, mixture error and encounters uniformly on doubled boxes.

### 2026-12-25 17:53 UTC — Derive the full Fisher gap from the encounter and score estimates

Part B, VarSup/FisherGap. Coordinator varSup_fisher_gap hα hT L H E S hL hH hE hS a b B K ha hb hB. Shared δ and m₀ fixed before profiles and parameters. Under common operator profile bounds, initial score Gram identity with upper spectral bound, bounded reference Gram error and the explicit smallest-scale entries, obtains posteriorFullHSSq ≥ (a b²/4) m^(2(α−2)). These are hypotheses, not an unconditional information estimate. Slot build and axiom checks passed (propext, Classical.choice, Quot.sound). Default heartbeats. Remaining C1–6 and coordinator work is the smooth measurable family, parameter-score transport, derivative and spectral control, mixture error and encounters uniformly on doubled boxes.

### 2026-12-25 17:55 UTC — Choose the time window before the encounter constants

Part B, VarSup/FisherGap. Coordinator strengthened the quantifier order in varSup_gap_window hα hτ L H E S hL hH hE hS. The encounter constants a and b can now depend on the observation slab after δ is chosen. The original varSup_fisher_gap signature remains available. Same analytic and geometric inputs as reported before. Default heartbeats, slot build and axioms [propext, Classical.choice, Quot.sound]. Independent audit of the scale gap, Gram error and compression passed. Next coordinator information assembly; C1–6 family, derivative and encounter work still required.

### 2026-12-25 17:56 UTC — Deduce the uniform information bound on all doubled parameter boxes

Part B, VarSup/Information. Coordinator varSup_information_window hα hτ L H E S hL hH hE hS converts VarSupBlockData to VarSupInformation on every admissible dyadic block, raising the mesh threshold by max. The count and entry constants a,b may depend on the observation slab. One common gap coefficient a*b^2/4 works for all inactive parameters, doubled active parameters, times, N and reference choices. Default heartbeats. Aggregate slot import and #print axioms audit passed across 92 VarSup modules and 172 public declarations, only propext, Classical.choice, Quot.sound.

theorem_variant_supercritical remains OPEN. In a scratch overlay ending VariantPower just before the headline statements, both varSup_specialize and varSup_from_family compiled with the exact frozen conclusion and only the three standard axioms. Independent audit passed. The second combines this window, the uniform modulus, resampling, posterior, grid and final event. It requires a jointly measurable smooth family and common flow with VarSupBlockData. The analytic input includes uniform field, score and decay control for profiles and frames, and the actual score transport and mixture comparison. The geometric input is at least a*m^10 distinct entries of absolute size at least b*m^(α−7) on the smallest scale. Dimension, Fisher spectral, log-derivative and density hypotheses on doubled boxes also remain. No frozen statement changed. The request to extract definition-only modules for VariantPower and Fixed stands.

Remaining division for C1/C2 is the profile and score family, C3/C4 the encounters and C5/C6 the derivative and Fisher assumptions. W2 owns the separate hat_tests assembly. The four markers, four translated fields, and full ordinary out_tests have passed the independent checks.

### 2026-12-29 14:50 UTC — Bound the perturbed transverse Riesz encounter from below

Part B, VarSup/EncounterPoint. C1 varSup_encounter_point hα hr hθ ht e w A Y he hw hor ha hy gives separation and an explicit signed bound for 2 < α < 3. Requires perpendicular unit direction and speed-two velocity, and the stated score and trajectory tolerances. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. The supercritical node is open. C1–C2 handle the pointwise and integrated bounds, C3–C4 the flow and time packing, C5–C6 the volume and velocity balls. Coordinator assembles the estimates.

### 2026-12-29 14:50 UTC — Integrate the signed encounter bound on asymmetric time intervals

Part B, VarSup/EncounterIntegral. C2 varSup_encounter_integral hα hr ha hb hθ ht F hf hl gives r^(1−α)/4096 when both sides contain a length r, θ ≤ 10⁻⁸ and the continuous integrand satisfies the pointwise bound. The two tails are integrated separately. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). maxHeartbeats 300000. The supercritical node is open. C1–C2 handle the pointwise and integrated bounds, C3–C4 the flow and time packing, C5–C6 the volume and velocity balls. Coordinator assembles the estimates.

### 2026-12-29 14:51 UTC — Pack separated encounter times in the middle half of the observation window

Part B, VarSup/EncounterTimes. C4 varSup_encounter_times ht hr constructs at least t/(40r) times with spacing 20r for positive t and r. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). maxHeartbeats 100000. The supercritical node is open. C1–C2 handle the pointwise and integrated bounds, C3–C4 the flow and time packing, C5–C6 the volume and velocity balls. Coordinator assembles the estimates.

### 2026-12-29 14:51 UTC — Control the characteristic drift on the local observation interval

Part B, VarSup/EncounterFlow. C3 varSup_encounter_flow hX hE hb hs hσ z controls velocity error by E*t and position error by E*t*|s−σ|. Requires only the characteristic derivative and uniform field bound on [0,t]. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). maxHeartbeats 100000. The supercritical node is open. C1–C2 handle the pointwise and integrated bounds, C3–C4 the flow and time packing, C5–C6 the volume and velocity balls. Coordinator assembles the estimates.

### 2026-12-29 14:52 UTC — Compute the volume of a transverse crossing box

Part B, VarSup/EncounterVolume. C5 varSup_box_volume v v' e hδ hr gives the exact volume δ⁹ W⁴ r³. varSup_pair_lower hg hm hA hgA transfers a pointwise lower bound on the density to its product measure. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. The supercritical node is open. C1–C2 handle the pointwise and integrated bounds, C3–C4 the flow and time packing, C5–C6 the volume and velocity balls. Coordinator assembles the estimates.

### 2026-12-29 14:52 UTC — Derive the signed encounter bound for the integrated physical kernel

Part B, VarSup/EncounterKernel. Coordinator varSup_encounter_kernel hα hr ha hb hθ ht hL hE hsmall e w he hw hor z z' hF hS hc hA hY gives J_kernel ≥ L r^(1−α)/8192. Requires the normalized score and trajectory tolerances, continuity of the integrand, uniform field and score bounds, and t(2SE) ≤ L r^(1−α)/8192. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. The supercritical node is open. C1–C2 handle the pointwise and integrated bounds, C3–C4 the flow and time packing, C5–C6 the volume and velocity balls. Coordinator assembles the estimates.

### 2026-12-29 14:53 UTC — Choose velocity balls with opposite oscillatory score signs

Part B, VarSup/EncounterVelocity. C6 varSup_encounter_velocity hθ hθ' L₀ chooses a frequency above any threshold, a common positive velocity radius, and unit transverse and speed-two longitudinal directions with the stated cosine windows. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). maxHeartbeats 200000. The supercritical node is open. C1–C2 cover lattice and packing, C3–C4 stability and counting, C5–C6 pullback and score geometry. Coordinator assembles the physical estimates.

### 2026-12-29 14:53 UTC — Pull the crossing box back to the initial product law

Part B, VarSup/EncounterPullback. C5 varSup_crossing_volume hX hf hc hlow hv hv' he hd hr gives mass ≥ c² δ⁹ W⁴ r³ by preservation of both factors and a density lower bound on the radius-four ball. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. The supercritical node is open. C1–C2 cover lattice and packing, C3–C4 stability and counting, C5–C6 pullback and score geometry. Coordinator assembles the physical estimates.

### 2026-12-29 14:53 UTC — Control two trajectories and both velocity errors through a crossing

Part B, VarSup/EncounterStability. C3 varSup_encounter_stability hX hE hb hθ hδ hd hr hEt hσ z z' v v' e w hw hv hv' hy s hs gives the trajectory tolerance from the two crossing states and E*t ≤ δ. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). maxHeartbeats 100000. The supercritical node is open. C1–C2 cover lattice and packing, C3–C4 stability and counting, C5–C6 pullback and score geometry. Coordinator assembles the physical estimates.

### 2026-12-29 14:54 UTC — Sum the lower volume over a separated finite set of crossing times

Part B, VarSup/EncounterUnion. C2 varSup_crossing_union ht hprob hX hf hc hlow hv hv' he hd hr hdisj yields a measurable union of product mass ≥ c² δ⁹ W⁴ t r²/40. The time disjointness is an explicit hypothesis. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). maxHeartbeats 150000. The supercritical node is open. C1–C2 cover lattice and packing, C3–C4 stability and counting, C5–C6 pullback and score geometry. Coordinator assembles the physical estimates.

### 2026-12-29 14:54 UTC — Count intersecting centre pairs from the product mass

Part B, VarSup/EncounterCount. C4 varSup_count hm hR₀ hC hcov hUm hU hF0 hF hu bounds the mass by the cardinality times F² W⁴/m¹². Requires a finite initial measure, the displayed cover and a local density upper bound. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). maxHeartbeats 100000. The supercritical node is open. C1–C2 cover lattice and packing, C3–C4 stability and counting, C5–C6 pullback and score geometry. Coordinator assembles the physical estimates.

### 2026-12-29 14:54 UTC — Construct a separated covering lattice with explicit cardinality

Part B, VarSup/EncounterLattice. C1 varSup_lattice hR hm supplies a 1/m separated net of a phase ball, contained in the radius 2R+4 ball with at most (2R+5)⁶ m⁶ centres. The proof adapts TbGrid to the local imports. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. The supercritical node is open. C1–C2 cover lattice and packing, C3–C4 stability and counting, C5–C6 pullback and score geometry. Coordinator assembles the physical estimates.

### 2026-12-29 14:56 UTC — Prove disjointness of the pulled-back crossings

Part B, VarSup/EncounterSeparated. C3 varSup_crossing_disjoint hX hE hb hθ ht hδ hd hr hEt v v' e w hw hn verifies the time-disjointness hypothesis from bounded acceleration and velocity separation. No positivity of the kernel is used. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). maxHeartbeats 100000. The supercritical node is open. C1–C2 cover lattice and packing, C3–C4 stability and counting, C5–C6 pullback and score geometry. Coordinator assembles the physical estimates.

### 2026-12-29 14:56 UTC — Keep the normalized score difference in the transverse cone

Part B, VarSup/EncounterScore. C6 varSup_encounter_score he hcos hcos' hp hq hA combines the two cosine windows with a normalized score approximation. varSup_encounter_score_time transfers the initial approximation under the stated velocity and score drift bounds. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). maxHeartbeats 200000. The supercritical node is open. C1–C2 cover lattice and packing, C3–C4 stability and counting, C5–C6 pullback and score geometry. Coordinator assembles the physical estimates.

### 2026-12-29 14:56 UTC — Fix the common velocity geometry and recover initial compactness

Part B, VarSup/EncounterWindow. Coordinator varSup_directions L₀ chooses directions before the profile and mesh. Under the local VarSupWindow assumptions, VarSupWindow.back H hσ z hz bounds both pulled-back marks by 10 using only the field and time estimates. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. The supercritical node is open. C1–C2 cover lattice and packing, C3–C4 stability and counting, C5–C6 pullback and score geometry. Coordinator assembles the physical estimates.

### 2026-12-29 14:57 UTC — Control perturbations of both initial marks in a crossing

Part B, VarSup/EncounterPerturb. C3 varSup_crossing_perturb H hr hσ hε hp hz hz' gives the full trajectory and velocity tolerances throughout [0,t] for marks within ε of the witness, provided 2Bε ≤ δr. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). maxHeartbeats 100000. The supercritical theorem remains open. C1–C2 handle smooth bumps and weights, C3–C4 the buffered crossing and count, C5–C6 the local operator bounds. Coordinator assembles the entries and short-time reduction.

### 2026-12-29 14:57 UTC — Count the separated crossing pairs on a covering net

Part B, VarSup/EncounterMany. C4 varSup_crossing_many H hr hm hC hcov combines the pullback, disjointness and packing proofs for a VarSupWindow. The net covers the fixed initial ball of radius 10. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). maxHeartbeats 100000. The supercritical theorem remains open. C1–C2 handle smooth bumps and weights, C3–C4 the buffered crossing and count, C5–C6 the local operator bounds. Coordinator assembles the entries and short-time reduction.

### 2026-12-29 14:58 UTC — Obtain the signed integrated physical interaction from stable trajectories

Part B, VarSup/EncounterSigned. Coordinator varSup_crossing_signed hα H hr hr' hσ h proves the bound L r^(1−α)/8192. The pointwise separation proves noncollision and continuity on the full interval. The independent audit of the first 15 encounter modules found no sign, import or axiom issue. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. The supercritical theorem remains open. C1–C2 handle smooth bumps and weights, C3–C4 the buffered crossing and count, C5–C6 the local operator bounds. Coordinator assembles the entries and short-time reduction.

### 2026-12-29 14:59 UTC — Prove scaling and support estimates for the smooth grid bumps

Part B, VarSup/EncounterBump. C1 varSup_iteratedFDeriv_bumpAt m c k z, varSup_bump_dist hm hz and varSup_bump_eq hm hz give derivative scaling, support inside radius 1/(2m) and plateau m³ on the radius 1/(4m) ball. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. The supercritical theorem remains open. C1–C2 handle smooth bumps and weights, C3–C4 the buffered crossing and count, C5–C6 the local operator bounds. Coordinator assembles the entries and short-time reduction.

### 2026-12-29 14:59 UTC — Establish short-interval measurability for the clamped kernels

Part B, VarSup/LocalMeas. C5 varSup_local_frame_meas hT hΦ and varSup_local_generator_meas hT hΦ hscore hfield only require T+1 nonnegative. Field and score continuity are local inputs. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. The supercritical theorem remains open. C1–C2 handle smooth bumps and weights, C3–C4 the buffered crossing and count, C5–C6 the local operator bounds. Coordinator assembles the entries and short-time reduction.

### 2026-12-29 14:59 UTC — Derive the supercritical count and signed bound on whole pairs of balls

Part B, VarSup/EncounterPairs. Coordinator varSup_crossing_pairs hα d B c F T hB hc hF hT gives constants a,b and m₀ before the profile and mesh. At r=4B/(δm) there are at least a m¹⁰ distinct ordered pairs with J_kernel ≥ b m^(α−1) throughout both 1/m balls. Requires the site cover, t ≥ T/2 and VarSupWindow. Integrating against the bumps and identifying the operator entries remain. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. The supercritical theorem remains open. C1–C2 handle smooth bumps and weights, C3–C4 the buffered crossing and count, C5–C6 the local operator bounds. Coordinator assembles the entries and short-time reduction.

### 2026-12-29 14:59 UTC — Bound the two-edge rows on a genuinely short profile interval

Part B, VarSup/LocalRows. C6 varSup_local_rows hα hT L C hL hC allows any T+1 > 0. It needs a positive density, frame, field Lipschitz and eighth moment pointwise bounds. No full BaseProfile is required. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). maxHeartbeats 350000,maxHeartbeats 480000. The supercritical theorem remains open. C1–C2 handle smooth bumps and weights, C3–C4 the buffered crossing and count, C5–C6 the local operator bounds. Coordinator assembles the entries and short-time reduction.

### 2026-12-29 15:01 UTC — Dominate the local signed generator by the frame kernel

Part B, VarSup/LocalGenerator. C5 varSup_local_generator hα E S hE hS gives the uniform Schur estimate and the representation of the negative generator from local continuity, propagator data, row, field and score bounds. The exponent is retained for compatibility. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. The supercritical theorem remains open. C1–C2 handle smooth bumps and weights, C3–C4 the buffered crossing and count, C5–C6 the local operator bounds. Coordinator assembles the entries and short-time reduction.

### 2026-12-29 15:01 UTC — Bound the masses of the normalized bump functions from both sides

Part B, VarSup/EncounterMass. C2 varSup_mass_ge and varSup_mass_le under a finite initial measure and local lower and upper density bounds give both constants times m⁻³. The bounded bump integrability lemma works for every finite measure. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). maxHeartbeats 150000. The supercritical theorem remains open. C1–C2 handle smooth bumps and weights, C3–C4 the buffered crossing and count, C5–C6 the local operator bounds. Coordinator assembles the entries and short-time reduction.

### 2026-12-29 15:01 UTC — Represent the local characteristic operator by its Dyson series

Part B, VarSup/LocalFlow. C6 varSup_local_flow hT D and varSup_local_flow_solution hT D identify the actual propagator on [0,T+1] with the bounded extension and its series, assuming the local represented propagator data. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). maxHeartbeats 200000. The supercritical theorem remains open. C1–C2 handle smooth bumps and weights, C3–C4 the buffered crossing and count, C5–C6 the local operator bounds. Coordinator assembles the entries and short-time reduction.

### 2026-12-29 15:02 UTC — Identify centred grid directions and their exact covariance

Part B, VarSup/EncounterLp. C1 varSup_raw_coe and varSup_bump_coe identify both representatives. Under a probability law varSup_bumpLp_centred and varSup_bump_gram_entry give the centred integral and covariance identities. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. The supercritical theorem remains open. C1–C2 handle smooth bumps and weights, C3–C4 the buffered crossing and count, C5–C6 the local operator bounds. Coordinator assembles the entries and short-time reduction.

### 2026-12-29 15:02 UTC — Control the covariance remainder on an arbitrary positive lifetime

Part B, VarSup/LocalOperator. Coordinator varSup_local_operator hα hT L H E S hL hH hE hS selects one short δ and HS bound across the VarSupLocal class, also giving the uniform Schur estimates. The index τ−1 realizes [0,τ]. A continuous represented LinearisedPropagatorData remains an explicit input. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. The supercritical theorem remains open. C1–C2 handle smooth bumps and weights, C3–C4 the buffered crossing and count, C5–C6 the local operator bounds. Coordinator assembles the entries and short-time reduction.

### 2026-12-29 15:02 UTC — Identify the integrated operator pairing with its physical kernel integral

Part B, VarSup/LocalPairing. C3 varSup_J_test_pairing D ht hI hGφ hKψ derives the J pairing from the two representatives and joint integrability. The one-time Schur assumption comes from D. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). maxHeartbeats 100000. The supercritical theorem remains open. C1–C2 handle smooth bumps and weights, C3–C4 the buffered crossing and count, C5–C6 the local operator bounds. Coordinator assembles the entries and short-time reduction.

### 2026-12-29 15:03 UTC — Remove both centring constants from the local integrated pairing

Part B, VarSup/LocalCentring. C4 varSup_local_centring D ht x y a b uses the separately centred kernel and its Schur adjoint to remove both constants inside the time integral. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). maxHeartbeats 100000. The supercritical theorem remains open. C1–C2 handle smooth bumps and weights, C3–C4 the buffered crossing and count, C5–C6 the local operator bounds. Coordinator assembles the entries and short-time reduction.

### 2026-12-29 15:04 UTC — Prove joint and integrated kernel integrability under local Schur bounds

Part B, VarSup/LocalIntegrability. C5 varSup_local_integrable hf D ht hR controls the symmetrized kernel on time and both phase points. varSup_local_J_integrable hf D ht hR controls its time integral. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. The supercritical theorem remains open. C1–C2 handle smooth bumps and weights, C3–C4 the buffered crossing and count, C5–C6 the local operator bounds. Coordinator assembles the entries and short-time reduction.

### 2026-12-29 15:04 UTC — Integrate the crossing gain against the two bump functions

Part B, VarSup/EncounterEntry. C2 varSup_entry_lower hm hb hc hlow hx hy J hi hJ converts the 1/m neighbourhood bound to b(c W²/4⁶)² m^(α−7), using an integrable kernel and a positive initial density floor on the radius-25 ball. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). maxHeartbeats 150000. The supercritical theorem remains open. C1–C2 handle smooth bumps and weights, C3–C4 the buffered crossing and count, C5–C6 the local operator bounds. Coordinator assembles the entries and short-time reduction.

### 2026-12-29 15:05 UTC — Establish the centred operator entries at the smallest scale

Part B, VarSup/LocalEntry. Coordinator varSup_local_entries hα d B c F T hB hc hF hT proves ≥ a m¹⁰ actual centred J_t entries, each ≥ b m^(α−7). The hypotheses are local propagator and Schur control, VarSupWindow, the site net and an initial lower bound on radius 25. It uses the preceding integration and centring lemmas without any assumed entry bounds. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. The supercritical node is open. C1/C3 work on the two kernel means, C2/C4 on weights and entry assembly, C5/C6 on the local linearised generator. Coordinator connects the local entries and spectral gap.

### 2026-12-29 15:06 UTC — Obtain local pulled-back kernel measurability and row bounds before choosing the operator

Part B, VarSup/LocalBounds. C5 varSup_pulled_meas hbase hframe ht and varSup_pulled_bounds hbase hα hframe ht use local decay, field and score control, and the Vlasov frame. No operator existence input. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. The supercritical node is open. C1/C3 work on the two kernel means, C2/C4 on weights and entry assembly, C5/C6 on the local linearised generator. Coordinator connects the local entries and spectral gap.

### 2026-12-29 15:06 UTC — Prove norm continuity of the far-field approximations on the short interval

Part B, VarSup/LocalFar. C6 varSup_farT_tendsto and the underlying bounded far-kernel estimates adapt the cutoff argument to VarSupLocal and the given frame. No positive lower bound on the profile index. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). maxHeartbeats 240000. The supercritical node is open. C1/C3 work on the two kernel means, C2/C4 on weights and entry assembly, C5/C6 on the local linearised generator. Coordinator connects the local entries and spectral gap.

### 2026-12-29 15:06 UTC — Control the spatial marginal and its velocity slices from local decay

Part B, VarSup/LocalSpatial. C2 varSup_phase_spatial hbase hmeas, varSup_spatialDensity_bound hbase hmeas and varSup_spatialDensity_integrable establish marginal domination and pointwise bounds from decay on the local interval. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). maxHeartbeats 150000. The supercritical node is open. C1/C3 work on the two kernel means, C2/C4 on weights and entry assembly, C5/C6 on the local linearised generator. Coordinator connects the local entries and spectral gap.

### 2026-12-29 15:06 UTC — Prove norm continuity of the actual pulled-back operator on the local interval

Part B, VarSup/LocalContinuity. C6 varSup_pulled_continuous hbase hmeas hα hframe Tfam hrep derives continuity from local profile control, measurable slices, a Vlasov frame and the kernel representation. The small-core estimate tends to zero for α < 3. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). maxHeartbeats 200000. The supercritical node is open. C1/C3 work on the two kernel means, C2/C4 on weights and entry assembly, C5/C6 on the local linearised generator. Coordinator connects the local entries and spectral gap.

### 2026-12-29 15:07 UTC — Integrate out the local velocity score

Part B, VarSup/LocalVelocityMean. C1 varSup_velocity_mean h ht hC hC0 hD hGm hG gives the vanishing mean for a position-dependent coefficient from C² slices, decay of the first derivative and the weighted integrability bound. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. The supercritical node is open. C1/C3 work on the two kernel means, C2/C4 on weights and entry assembly, C5/C6 on the local linearised generator. Coordinator connects the local entries and spectral gap.

### 2026-12-29 15:08 UTC — Index the fixed lattice by the finite parameter coordinates

Part B, VarSup/EncounterIndex. C4 varSup_sites_spec hm and varSup_reindex s hs identify ordered site pairs with distinct pairs of finite indices without losing cardinality. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). maxHeartbeats 100000. The supercritical node is open. C1/C3 work on the two kernel means, C2/C4 on weights and entry assembly, C5/C6 on the local linearised generator. Coordinator connects the local entries and spectral gap.

### 2026-12-29 15:08 UTC — Establish the two local Riesz force identities for centring

Part B, VarSup/LocalForceMean. C3 varSup_force_mean h hα hmeas ht x gives integrability and zero mean after subtracting the field. varSup_force_weight h hα ht x supplies the weighted integrability for the velocity argument. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). maxHeartbeats 100000. The supercritical node is open. C1/C3 work on the two kernel means, C2/C4 on weights and entry assembly, C5/C6 on the local linearised generator. Coordinator connects the local entries and spectral gap.

### 2026-12-29 15:10 UTC — Construct a centred represented propagator on the original short-time frame

Part B, VarSup/LocalPropagator. C6 varSup_local_propagator h hα hframe hC hC0 hD proves existence on the specified frame from VarSupLocal, C² slices and weighted derivative control. It discharges the operator existence assumption without needing a continuation beyond the actual interval. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). maxHeartbeats 200000. The supercritical node is open. C1/C3 work on the two kernel means, C2/C4 on weights and entry assembly, C5/C6 on the local linearised generator. Coordinator connects the local entries and spectral gap.

### 2026-12-29 15:10 UTC — Bound each uncentred bump second moment uniformly in the mesh

Part B, VarSup/GridSquare. C2 varSup_grid_square hm hc hF hlow hu i gives lower c W²/4096 and upper F W² from the local lower density and global upper density bounds. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). maxHeartbeats 150000. The supercritical node is open. C1/C3 work on the two kernel means, C2/C4 on weights and entry assembly, C5/C6 on the local linearised generator. Coordinator connects the local entries and spectral gap.

### 2026-12-29 15:11 UTC — Bound the centred grid Gram matrix by diagonal moments and a mass reserve

Part B, VarSup/GridFrame. C1 varSup_grid_frame hm c C r hc hr hlo hup hmass yields spectral bounds (1−r)c and C by disjointness of the supports and weighted Cauchy–Schwarz. Requires the stated reserve bound. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. The supercritical node is open. C1/C3 work on the two kernel means, C2/C4 on weights and entry assembly, C5/C6 on the local linearised generator. Coordinator connects the local entries and spectral gap.

### 2026-12-29 15:11 UTC — Prove the supercritical gap on the local physical frame

Part B, VarSup/LocalGap. Coordinator varSup_local_gap hα hκ L H E S hL hH hE hS proves a uniform positive g m^(2(α−2)) lower bound on the squared matrix error on each observation slab, using the real grid and centred operator. Requires the local physical estimates, the initial spectral upper bound and bounded time Gram error. No assumption about counts or entries remains. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. The supercritical node is open. C1/C3 work on the two kernel means, C2/C4 on weights and entry assembly, C5/C6 on the local linearised generator. Coordinator connects the local entries and spectral gap.

### 2026-12-29 15:12 UTC — Reserve a positive mass outside all lattice bumps

Part B, VarSup/GridReserve. C4 varSup_grid_reserve hm hc hlow hpos bounds the sum of squared means over the diagonals by 1−c ((1/2)³ W)². It requires the positive lower density on the radius-27 ball and positive bump second moments. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). maxHeartbeats 100000. The supercritical node is open. C1/C3 work on the two kernel means, C2/C4 on weights and entry assembly, C5/C6 on the local linearised generator. Coordinator connects the local entries and spectral gap.

### 2026-12-29 15:14 UTC — Bound both actual grid Gram spectra by density and propagator control

Part B, VarSup/GridSpectral. C4 varSup_grid_spectral hm hc hF hlow hu U hU supplies the initial and evolved spectra from a uniform lower bound to radius 27, an upper bound and ‖U−1‖ ≤ 1/2. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). maxHeartbeats 100000. The supercritical node is open. C1/C3 work on the two kernel means, C2/C4 on weights and entry assembly, C5/C6 on the local linearised generator. Coordinator connects the local entries and spectral gap.

### 2026-12-29 15:14 UTC — Keep the actual propagator within one half of the identity uniformly

Part B, VarSup/LocalSmall. C5 varSup_local_small hα hT L H E S hL hH hE hS fixes a common short interval before the profile and D. The Schur bound controls the generator and summing the local Dyson series bounds ‖U−1‖. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. The supercritical node is open. C1/C3 work on the two kernel means, C2/C4 on weights and entry assembly, C5/C6 on the local linearised generator. Coordinator connects the local entries and spectral gap.

### 2026-12-29 15:16 UTC — Control the Fisher entry error under the reference mixture

Part B, VarSup/MixtureEntry. C2 varSup_mixture_fisher_entry bounds each entry difference by 2δB² for a positive normalized fixed reference and a positive varying probability density with differentiability, entry integrability and scores bounded by B. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). maxHeartbeats 150000. The supercritical node stays open. C1/C3 connect score evolution, C2/C4 work on reference mixtures and C5/C6 on parameter jets and physical bounds. Coordinator assembles both reference laws.

### 2026-12-29 15:16 UTC — Absorb entrywise mixture errors uniformly over all admissible meshes

Part B, VarSup/MixtureScale. C4 varSup_mixture_scale K C hK hC ε hε makes the squared matrix error at most ε when each entry costs C m¹⁸/N and the dimension is at most K m⁶. The eventual threshold precedes m. varSup_spectral_hs_stable gives the resulting spectral bounds. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). maxHeartbeats 100000. The supercritical node stays open. C1/C3 connect score evolution, C2/C4 work on reference mixtures and C5/C6 on parameter jets and physical bounds. Coordinator assembles both reference laws.

### 2026-12-29 15:17 UTC — Obtain both spectral bounds and the growing gap after a uniform entry error

Part B, VarSup/GridGap. Coordinator varSup_grid_gap hα hκ L H E S hL hH hE hS absorbs any Q m¹⁸/N entry error for all admissible meshes. The two-sided bounds and positive gap constants precede N and m. The time matrix still needs identification, with the indicated accuracy, in an actual parameter family. Independent audit passed for the local operator, reindexing and gap chain. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. The supercritical node stays open. C1/C3 connect score evolution, C2/C4 work on reference mixtures and C5/C6 on parameter jets and physical bounds. Coordinator assembles both reference laws.

### 2026-12-29 15:18 UTC — Bound the first three logarithmic derivatives of a positive mixture

Part B, VarSup/MixtureJets. C2 varSup_mix_jet_bound ha hD g hp hJ δ hδ W hW gives the uniform operator norm bound (6D)^j on all the doubled parameter box for j=1,2,3 from the pure density bound D^j. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). maxHeartbeats 200000. The supercritical node stays open. C1/C3 connect score evolution, C2/C4 work on reference mixtures and C5/C6 on parameter jets and physical bounds. Coordinator assembles both reference laws.

### 2026-12-29 15:18 UTC — Identify the score evolution with the represented propagator from scalar rows

Part B, VarSup/ScoreEvolution. C3 varSup_score_evolution_ae D u hu J hJ hRep hPoint lifts the scalar row equation to the L² integral equation and identifies D.Ufam. Requires L² continuity, joint measurability and actual row agreement. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). maxHeartbeats 150000. The supercritical node stays open. C1/C3 connect score evolution, C2/C4 work on reference mixtures and C5/C6 on parameter jets and physical bounds. Coordinator assembles both reference laws.

### 2026-12-29 15:19 UTC — Identify the two Fisher matrices from score representatives

Part B, VarSup/ScoreGram. C1 varSup_time_gram D ht hm hp g a η he hs v hv uses the actual frame pushforward and score representatives. varSup_initial_gram and varSup_initial_gram_density identify the centred grid for either form of the normalized bump means. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. The supercritical node stays open. C1/C3 connect score evolution, C2/C4 work on reference mixtures and C5/C6 on parameter jets and physical bounds. Coordinator assembles both reference laws.

### 2026-12-29 15:20 UTC — Differentiate the characteristic log identity at a vanishing field difference

Part B, VarSup/ScoreSlope. Coordinator varSup_log_parameter_slope uses dominated convergence with just continuity of the velocity score in the varying parameter. varSup_centered_parameter_row identifies the force derivative with the pulled-back row from its zero mass and integrability. Adapted the scalar and centring arguments from W1 to the uncut Riesz kernel. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. The supercritical node stays open. C1/C3 connect score evolution, C2/C4 work on reference mixtures and C5/C6 on parameter jets and physical bounds. Coordinator assembles both reference laws.

### 2026-12-29 15:20 UTC — Choose one encounter window uniformly over the local profiles

Part B, VarSup/LocalWindow. C6 varSup_local_window hκ d L H E S c F hL hE hS hc hF derives the flow Lipschitz bound 2 and the crossing budgets using local control and the given frame, density and normalized score bounds. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). maxHeartbeats 200000. The supercritical node stays open. C1/C3 connect score evolution, C2/C4 work on reference mixtures and C5/C6 on parameter jets and physical bounds. Coordinator assembles both reference laws.

### 2026-12-29 15:21 UTC — Lift continuous pulled-back scalar score rows to the local propagator

Part B, VarSup/ScoreRow. C3 varSup_score_row hf D u v hv hc hb heq identifies a bounded jointly continuous scalar row solution with the evolution of its initial L² representative. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). maxHeartbeats 150000. The supercritical node stays open. C1/C3 connect score evolution, C2/C4 work on reference mixtures and C5/C6 on parameter jets and physical bounds. Coordinator assembles both reference laws.

### 2026-12-29 15:21 UTC — Deduce posterior regularity and density assumptions for either reference

Part B, VarSup/MixturePosterior. C2 varSup_mix_posterior ha hD P t g W hW hmW δ hδ he h0 hp hm0 hm hj0 hj gives the common derivative bound (6D)³ and all density assumptions from positive normalized, jointly measurable input laws and parameter log jets. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). maxHeartbeats 150000,maxHeartbeats 200000. The supercritical node stays open. C1/C3 connect score evolution, C2/C4 work on reference mixtures and C5/C6 on parameter jets and physical bounds. Coordinator assembles both reference laws.

### 2026-12-29 15:22 UTC — Recover density derivatives on each open parameter line

Part B, VarSup/ScoreLine. Coordinator VarSupScoreLine.density_deriv h ha hs z gives the density derivative from the scalar log derivative, retaining the two actual measurable slices. The local regular family and its uniform bounds are explicit hypotheses. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. The supercritical node stays open. C1/C3 connect score evolution, C2/C4 work on reference mixtures and C5/C6 on parameter jets and physical bounds. Coordinator assembles both reference laws.

### 2026-12-29 15:22 UTC — Differentiate a second profile along the fixed reference characteristic

Part B, VarSup/ScoreCharacteristic. C6 varSup_log_characteristic hT hΦ hg hpos ht z hi derives the exact log increment from the classical Vlasov equation. The force difference is evaluated on the reference trajectory throughout the interval. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). maxHeartbeats 200000. The supercritical node stays open. C1/C3 connect score evolution, C2/C4 work on reference mixtures and C5/C6 on parameter jets and physical bounds. Coordinator assembles both reference laws.

### 2026-12-29 15:24 UTC — Differentiate the normalization along a parameter line

Part B, VarSup/ScoreDensity. C1 varSup_density_dom h ha hs z gives the common weighted derivative envelope. varSup_density_zero h ha hs hI uses it to obtain integrability and zero mass of the density derivative. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. The supercritical node stays open. C1/C3 connect score evolution, C2/C4 work on reference mixtures and C5/C6 on parameter jets and physical bounds. Coordinator assembles both reference laws.

### 2026-12-29 15:24 UTC — Control the singular parameter derivative envelope uniformly in position

Part B, VarSup/ScoreMajorant. C5 varSup_kernel_envelope hα gives integrability and a uniform bound for ⟨z⟩⁻⁸ times the Riesz kernel norm. varSup_envelope_integrable also covers the scalar mass derivative. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. The supercritical node stays open. C1/C3 connect score evolution, C2/C4 work on reference mixtures and C5/C6 on parameter jets and physical bounds. Coordinator assembles both reference laws.

### 2026-12-29 15:24 UTC — Differentiate the log density along the actual reference trajectory

Part B, VarSup/ScoreVariation. Coordinator varSup_score_variation h hκ hΦ V M hM hd ht z differentiates the nonlinear characteristic equation at the base parameter. The bounded field derivative controls the time difference quotient, requiring only parameter continuity of the velocity score. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. The supercritical node stays open. C1/C3 connect score evolution, C2/C4 work on reference mixtures and C5/C6 on parameter jets and physical bounds. Coordinator assembles both reference laws.

### 2026-12-29 15:24 UTC — Pass the derivative through the uncut singular field

Part B, VarSup/ScoreForce. C6 varSup_force_deriv h ha hs x hI proves integrability of the differentiated convolution, the exact field derivative and its uniform envelope estimate. The proof uses phase-space Fubini and the actual local line, with no cutoff. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). maxHeartbeats 200000. The supercritical node stays open. C1/C3 connect score evolution, C2/C4 work on reference mixtures and C5/C6 on parameter jets and physical bounds. Coordinator assembles both reference laws.

### 2026-12-29 15:25 UTC — Identify a nonlinear parameter derivative with the true short-time propagator

Part B, VarSup/ScoreTransport. Coordinator varSup_score_pointwise hα hκ h hΦ ht z derives the scalar integral equation and varSup_score_transport hα hκ h hf D v hv lifts it to L². The inputs are a classical positive parameter line with the listed bounds, continuity and log derivatives, local control, D and the initial representative. No linearised equation for the variation is assumed. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. The supercritical node stays open. C1/C3 connect score evolution, C2/C4 work on reference mixtures and C5/C6 on parameter jets and physical bounds. Coordinator assembles both reference laws.

### 2026-12-29 15:28 UTC — Prove joint continuity of the directional parameter score

Part B, VarSup/ScoreDirection. C1 varSup_directional_score_continuous ha hD g η v hr hη hp hc hJ uses uniform differences from log jets on an enlarged box and continuous positive profiles. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. The supercritical node stays open. C1/C3 connect score evolution, C2/C4 work on reference mixtures and C5/C6 on parameter jets and physical bounds. Coordinator assembles both reference laws.

### 2026-12-29 15:28 UTC — Restrict logarithmic derivatives to the posterior box

Part B, VarSup/ScoreRestrict. C2 varSup_jet_restrict and varSup_fisher_score_ordinary from jets on a larger box. varSup_parameter_line ha hlt hη v supplies a centred line in its interior. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). maxHeartbeats 150000. The supercritical node stays open. C1/C3 connect score evolution, C2/C4 work on reference mixtures and C5/C6 on parameter jets and physical bounds. Coordinator assembles both reference laws.

### 2026-12-29 15:29 UTC — Bound both reference errors with uniform posterior constants

Part B, VarSup/ScoreErrors. C4 varSup_reference_error ha hD P t g W hW hmW δ hδ hN hδN he h0 hp hm0 hm hj0 hj gives the posterior assumptions and Fisher error ≤ 2*((6*D)^3)^2*m^18/N for δ≤1/N. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). maxHeartbeats 100000. The supercritical node stays open. C1/C3 connect score evolution, C2/C4 work on reference mixtures and C5/C6 on parameter jets and physical bounds. Coordinator assembles both reference laws.

### 2026-12-29 15:29 UTC — Separate uniform physical control from posterior measurability

Part B, VarSup/ActiveFamily. VarSupPhysical.propagator h hα and varSup_joint_of_jets hj hp hm derive the propagator and joint measurability for each resampled family. VarSupActiveFamily still needs physical estimates, velocity continuity in parameters, log jets and initial score identity. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. The supercritical node stays open. C1/C3 connect score evolution, C2/C4 work on reference mixtures and C5/C6 on parameter jets and physical bounds. Coordinator assembles both reference laws.

### 2026-12-29 15:30 UTC — Obtain regular score lines from enlarged parameter boxes

Part B, VarSup/ActiveLine. C3 varSup_active_line h ha hD hH hS hη i proves the line hypotheses, including joint score continuity, for each coordinate of a VarSupActiveFamily. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). maxHeartbeats 150000. The supercritical node stays open. C1 and C2 work on initial data, C3 and C4 on the Fisher and posterior transfer, C5 and C6 on smooth perturbations. Coordinator assembles uniform estimates.

### 2026-12-29 15:31 UTC — Sum all polynomially weighted smooth amplitudes

Part B, VarSup/SmoothScale. C5 varSup_summable_amplitude D k and varSup_amplitude_small D M for every exponent and regularity order by eventual geometric comparison. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. The supercritical node stays open. C1 and C2 work on initial data, C3 and C4 on the Fisher and posterior transfer, C5 and C6 on smooth perturbations. Coordinator assembles uniform estimates.

### 2026-12-29 15:31 UTC — Bound the sum of rescaled bump derivatives at every phase point

Part B, VarSup/SmoothBumps. C6 varSup_bumps_sum r bounds the sum by C_r*m^(3+r), using vanishing on the support boundary and grid separation. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). maxHeartbeats 200000. The supercritical node stays open. C1 and C2 work on initial data, C3 and C4 on the Fisher and posterior transfer, C5 and C6 on smooth perturbations. Coordinator assembles uniform estimates.

### 2026-12-29 15:31 UTC — Deduce reference regularity and error from the enlarged family

Part B, VarSup/ActiveReference. varSup_active_reference h ha hD P h0 hN ht W hW hmW δ hδ hδN he obtains posterior assumptions and uniform entry estimates. No additional density regularity hypothesis on the resampled profiles. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. The supercritical node stays open. C1 and C2 work on initial data, C3 and C4 on the Fisher and posterior transfer, C5 and C6 on smooth perturbations. Coordinator assembles uniform estimates.

### 2026-12-29 15:32 UTC — Define the common dyadic series and its normalised tilted datum

Part B, VarSup/SmoothData. varSup_mesh_smooth j i on the actual indexed meshes. Defines varSupLayer, varSupSeries and the frozen varSupBackground by updating one coordinate to zero. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. The supercritical node stays open. C1 and C2 work on initial data, C3 and C4 on the Fisher and posterior transfer, C5 and C6 on smooth perturbations. Coordinator assembles uniform estimates.

### 2026-12-29 15:32 UTC — Identify both nonlinear Fisher matrices with the propagated grid

Part B, VarSup/ActiveGram. C3 varSup_active_gram hα hκ h ha hD hH hS hη U ht uses regularity and the centred initial score only. No time-evolved Gram identity is assumed. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). maxHeartbeats 100000,maxHeartbeats 150000. The supercritical node stays open. C1 and C2 work on initial data, C3 and C4 on the Fisher and posterior transfer, C5 and C6 on smooth perturbations. Coordinator assembles uniform estimates.

### 2026-12-29 15:33 UTC — Construct regular lines independently of the initial score formula

Part B, VarSup/ActiveLine. varSup_regular_line phys vel jets ha hD hH hS hη i before identifying the initial tilt. This lets mass differentiation supply zero mean independently. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). maxHeartbeats 150000. The supercritical node stays open. C1 and C2 work on initial data, C3 and C4 on the Fisher and posterior transfer, C5 and C6 on smooth perturbations. Coordinator assembles uniform estimates.

### 2026-12-29 15:34 UTC — Normalise the oscillatory datum with two-sided exponential bounds

Part B, VarSup/TiltMass. C1 varSup_tilt_mass L hc hb and varSup_datum_sandwich C uniform in the velocity frequency given a continuous perturbation bounded by C. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. The supercritical node stays open. C1 and C2 work on initial data, C3 and C4 on the Fisher and posterior transfer, C5 and C6 on smooth perturbations. Coordinator assembles uniform estimates.

### 2026-12-29 15:34 UTC — Prove uniform smoothness of the infinite dyadic perturbation

Part B, VarSup/SmoothSeries. C5 varSup_series_smooth hp, varSup_series_bound D r and varSup_layer_summable hp z via summation of each derivative order with constants uniform over the full box. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. The supercritical node stays open. C1 and C2 work on initial data, C3 and C4 on the Fisher and posterior transfer, C5 and C6 on smooth perturbations. Coordinator assembles uniform estimates.

### 2026-12-29 15:34 UTC — Derive the full posterior gap from a family of nonlinear profiles

Part B, VarSup/ActiveGap. varSup_active_gap hα hκ L H E S c F D d hL hH hE hS hc hF hD gives one T, both spectra, derivative/density bounds and b*m^(2*(α-2)) for each actual posterior matrix pair. Assumes VarSupActiveFamily, no extra Gram or information hypothesis. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. The supercritical node stays open. C1 and C2 work on initial data, C3 and C4 on the Fisher and posterior transfer, C5 and C6 on smooth perturbations. Coordinator assembles uniform estimates.

### 2026-12-29 15:34 UTC — Cancel the normaliser in the initial log score

Part B, VarSup/TiltScore. C2 varSup_tilt_score ha hD hj hp hz b k he η hη i z for a tilted law with log jets and zero score mean, by comparing two phase points. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). maxHeartbeats 250000. The supercritical node stays open. C1 and C2 work on initial data, C3 and C4 on the Fisher and posterior transfer, C5 and C6 on smooth perturbations. Coordinator assembles uniform estimates.

### 2026-12-29 15:35 UTC — Derive the active score formula from the initial tilt and profile jets

Part B, VarSup/TiltFamily. C2 varSup_tilt_family phys vel jets ha hD hH hS hκ b he deduces the centred bump identity from initial values, with zero score mean proved by differentiating unit mass. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). maxHeartbeats 150000. The supercritical node stays open. C1 and C2 work on initial data, C3 and C4 on the Fisher and posterior transfer, C5 and C6 on smooth perturbations. Coordinator assembles uniform estimates.

### 2026-12-29 15:35 UTC — Freeze inactive layers of the infinite tilt exactly

Part B, VarSup/SmoothSplit. C6 varSup_background_box hp j and varSup_series_split hp j η identify the updated datum even for active values outside the original box. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). maxHeartbeats 150000. The supercritical node stays open. C1 and C2 work on initial data, C3 and C4 on the Fisher and posterior transfer, C5 and C6 on smooth perturbations. Coordinator assembles uniform estimates.

### 2026-12-29 15:36 UTC — Prove joint measurability of the normalised product family

Part B, VarSup/SmoothMeas. C4 varSup_series_meas, varSup_datum_meas L and varSup_datum_nonneg L p z on the total parameter space, including off-box points. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). maxHeartbeats 100000. The supercritical node stays open. C1 and C2 work on initial data, C3 and C4 on the Fisher and posterior transfer, C5 and C6 on smooth perturbations. Coordinator assembles uniform estimates.

### 2026-12-29 15:36 UTC — Disambiguate smooth series and operator series in the joint import

Part B, VarSup/SmoothSeries. The dyadic bound is named varSup_smooth_series_bound D r to avoid a name collision with the propagator estimate. Statement unchanged. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. The supercritical node stays open. C1 and C2 work on initial data, C3 and C4 on the Fisher and posterior transfer, C5 and C6 on smooth perturbations. Coordinator assembles uniform estimates.

### 2026-12-29 15:37 UTC — Obtain posterior information on a fixed infinite parameter space

Part B, VarSup/ActiveInformation. varSup_active_information hα hκ L H E S c F D d hL hH hE hS hc hF hD hf W hW hmW δ hδ gives VarSupInformation for both choices. Remaining hf is VarSupSlices for the true nonlinear solution of the infinite initial tilt, with uniform physical estimates, velocity-score continuity and parameter jets. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. The supercritical node stays open. C1 and C2 work on initial data, C3 and C4 on the Fisher and posterior transfer, C5 and C6 on smooth perturbations. Coordinator assembles uniform estimates.

### 2026-12-29 15:40 UTC — Use the actual short-time characteristic flow as a Vlasov frame

Part B, VarSup/PicardFrame. C4 varSup_picard_frame hκ hφ hm hc htr hf hh hforward hbackward from measure preservation, characteristic transport, field Lipschitz control and joint C¹ in both directions. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). maxHeartbeats 100000. The supercritical node stays open. C1 and C4 handle field and frame estimates, C2 and C5 smooth inputs, C3 and C6 jet bounds. Coordinator adapts the Picard iteration to fixed uncut α.

### 2026-12-29 15:40 UTC — Bound the translated weighted kernel for the uncut exponent

Part B, VarSup/PicardKernel. C1 varSup_picard_weighted_kernel_integral hα and varSup_picard_kernel_measurable α by a unit-ball split. Constants may depend on the fixed exponent in (2,3). Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. The supercritical node stays open. C1 and C4 handle field and frame estimates, C2 and C5 smooth inputs, C3 and C6 jet bounds. Coordinator adapts the Picard iteration to fixed uncut α.

### 2026-12-29 15:41 UTC — Bound the log gradient and initial density on enlarged block boxes

Part B, VarSup/PicardInput. VarSupPicard.perturb_log_bounds, perturb_log_deriv and perturb_contDiff for PerturbInput, adapted from the InfoData initial estimates without the locked datum types. No cutoff or Vlasov assumption. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. The supercritical node stays open. C1 and C4 handle field and frame estimates, C2 and C5 smooth inputs, C3 and C6 jet bounds. Coordinator adapts the Picard iteration to fixed uncut α.

### 2026-12-29 15:41 UTC — Control weighted jets of linear maps and pointwise products

Part B, VarSup/PicardJet. VarSupPicard.jet_prod and jet_drop with weighted Hölder control for the later augmented characteristic system. Kernel-independent estimates adapted from InfoData. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. The supercritical node stays open. C1 and C4 handle field and frame estimates, C2 and C5 smooth inputs, C3 and C6 jet bounds. Coordinator adapts the Picard iteration to fixed uncut α.

### 2026-12-29 15:42 UTC — Derive higher characteristic derivatives via the augmented system

Part B, VarSup/PicardFlowJet. VarSupPicard.flow_jet provides higher derivative bounds for the global time-dependent Lipschitz flow on bounded time windows, assuming field regularity. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. The supercritical node stays open. C1 and C4 handle field and frame estimates, C2 and C5 smooth inputs, C3 and C6 jet bounds. Coordinator adapts the Picard iteration to fixed uncut α.

### 2026-12-29 15:42 UTC — Integrate timed parameter derivatives against velocity

Part B, VarSup/PicardDensity. VarSupPicard.timed_density_jet from joint derivatives through order r with phase weight ten. Constants separate the spatial and velocity tails. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. The supercritical node stays open. C1 and C4 handle field and frame estimates, C2 and C5 smooth inputs, C3 and C6 jet bounds. Coordinator adapts the Picard iteration to fixed uncut α.

### 2026-12-29 15:43 UTC — Obtain polynomially weighted bounds on initial derivatives

Part B, VarSup/PicardInitial. VarSupPicard.perturb_initial_rapid_decay for arbitrary weights under PerturbInput. Includes comparison of the Euclidean phase bracket with the product norm. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. The supercritical node stays open. C1 and C4 handle field and frame estimates, C2 and C5 smooth inputs, C3 and C6 jet bounds. Coordinator adapts the Picard iteration to fixed uncut α.

### 2026-12-29 15:43 UTC — Supply the perturbation hypotheses on every sufficiently fine mesh

Part B, VarSup/PicardMesh. C5 varSup_mesh_input D M hM and varSup_mesh_datum L hp j η supply uniform perturbation data on the enlarged box, with arbitrary regularity M≥6. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. The supercritical node stays open. C1 and C4 handle field and frame estimates, C2 and C5 smooth inputs, C3 and C6 jet bounds. Coordinator adapts the Picard iteration to fixed uncut α.

### 2026-12-29 15:44 UTC — Differentiate the Riesz convolution on parameter and phase space

Part B, VarSup/PicardConvolution. C1 VarSupPicard.uncut_kernel_jets_uniform hα r and uncut_timed_kernel_jet keep all derivatives on the density, with the weighted kernel constant at fixed 2<α<3. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). maxHeartbeats 350000. The supercritical node stays open. C1 and C4 handle field and frame estimates, C2 and C5 smooth inputs, C3 and C6 jet bounds. Coordinator adapts the Picard iteration to fixed uncut α.

### 2026-12-29 15:44 UTC — Deduce the short-time frame from first derivatives of the field

Part B, VarSup/PicardFrameSmooth. C4 varSup_picard_frame_smooth hκ hφ hm hc htr hf hh he hed hec derives both time-phase C¹ assertions using the global clamped field. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). maxHeartbeats 100000. The supercritical node stays open. C1 and C4 handle field and frame estimates, C2 and C5 smooth inputs, C3 and C6 jet bounds. Coordinator adapts the Picard iteration to fixed uncut α.

### 2026-12-29 15:44 UTC — Control Volterra recurrences for successive derivative bounds

Part B, VarSup/PicardRecursion. VarSupPicard.picard_uniform_gronwall and backward_integral_gronwall for nonnegative scalar bounds over the common finite interval. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. The supercritical node stays open. C1 and C4 handle field and frame estimates, C2 and C5 smooth inputs, C3 and C6 jet bounds. Coordinator adapts the Picard iteration to fixed uncut α.

### 2026-12-29 15:44 UTC — Control timed compositions and inverse characteristic weights

Part B, VarSup/PicardLinear. VarSupPicard.timed_linear_jets and uniform_inverse_bracket under the bounded force hypothesis. Constants are uniform on both time directions. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. The supercritical node stays open. C1 and C4 handle field and frame estimates, C2 and C5 smooth inputs, C3 and C6 jet bounds. Coordinator adapts the Picard iteration to fixed uncut α.

### 2026-12-29 15:44 UTC — Differentiate the normalising partition function in all parameter orders

Part B, VarSup/PicardAffine. VarSupPicard.partition_taylor_all and relative logarithmic estimates for a resampled exponential tilt. The active bumps have bounded total derivative norms. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. The supercritical node stays open. C1 and C4 handle field and frame estimates, C2 and C5 smooth inputs, C3 and C6 jet bounds. Coordinator adapts the Picard iteration to fixed uncut α.

### 2026-12-29 15:45 UTC — Transfer joint density estimates to the uncut self-field

Part B, VarSup/PicardField. C1 VarSupPicard.uncut_phase_field hα r, uncut_timed_selfField_jets and uncut_selfField_each_time at 2<α<3, with common constants over the parameter domain. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). maxHeartbeats 500000. The supercritical node stays open. C1 and C4 handle field and frame estimates, C2 and C5 smooth inputs, C3 and C6 jet bounds. Coordinator adapts the Picard iteration to fixed uncut α.

### 2026-12-29 15:45 UTC — Extend data to open parameter boxes before differentiating the flow

Part B, VarSup/PicardReserve. VarSupPicard.reserve_open, reserve_antitone and the saturation and top-order composition estimates for the inverse flow. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. The supercritical node stays open. C1 and C4 handle field and frame estimates, C2 and C5 smooth inputs, C3 and C6 jet bounds. Coordinator adapts the Picard iteration to fixed uncut α.

### 2026-12-29 15:46 UTC — Derive joint flow regularity on open parameter domains

Part B, VarSup/PicardReg. VarSupPicard.joint_flow_regularity and joint_flow_window under time-continuous jets and uniform Lipschitz assumptions on the augmented field. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. The supercritical node stays open. C1 and C4 handle field and frame estimates, C2 and C5 smooth inputs, C3 and C6 jet bounds. Coordinator adapts the Picard iteration to fixed uncut α.

### 2026-12-29 15:46 UTC — Control the Euclidean bracket and affine bump covectors

Part B, VarSup/PicardBracket. VarSupPicard.bracket_positive_jets and potential_positive_jets on the weighted phase space for resampled tilts. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. The supercritical node stays open. C1 and C4 handle field and frame estimates, C2 and C5 smooth inputs, C3 and C6 jet bounds. Coordinator adapts the Picard iteration to fixed uncut α.

### 2026-12-29 15:46 UTC — Differentiate the characteristic integral identity on a parameter domain

Part B, VarSup/PicardODE. VarSupPicard.backward_jet_actual and backward_flow_integral for the augmented characteristic field. Derivatives are taken through the integral under the joint flow bounds. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. The supercritical node stays open. C1 and C4 handle field and frame estimates, C2 and C5 smooth inputs, C3 and C6 jet bounds. Coordinator adapts the Picard iteration to fixed uncut α.

### 2026-12-29 15:47 UTC — Obtain the logarithmic parameter derivatives from inverse flow derivatives

Part B, VarSup/PicardLog. VarSupPicard.param_log_from_inverse_jets and perturb_joint_log_jets with the m^9 parameter rescaling, from inverse jets and PerturbInput. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. The supercritical node stays open. C1 and C4 handle field and frame estimates, C2 and C5 smooth inputs, C3 and C6 jet bounds. Coordinator adapts the Picard iteration to fixed uncut α.

### 2026-12-29 15:47 UTC — Bound the full rescaled initial jets uniformly in the mesh

Part B, VarSup/PicardJointInitial. VarSupPicard.perturb_joint_initial_jets M C L from the perturbation input, including mixed phase and four parameter derivatives. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. The supercritical node stays open. C1 and C4 handle field and frame estimates, C2 and C5 smooth inputs, C3 and C6 jet bounds. Coordinator adapts the Picard iteration to fixed uncut α.

### 2026-12-29 15:47 UTC — Pass derivatives to the actual inverse flow limit on the reserve box

Part B, VarSup/PicardLimit. VarSupPicard.actual_picard_limit and rescaled_jet_extract with uniform convergence and higher-derivative estimates, allowing one derivative of loss. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. The supercritical node stays open. C1 and C4 handle field and frame estimates, C2 and C5 smooth inputs, C3 and C6 jet bounds. Coordinator adapts the Picard iteration to fixed uncut α.

### 2026-12-29 15:47 UTC — Estimate the first projected derivatives at signed times

Part B, VarSup/PicardODEFirst. VarSupPicard.signed_actual_first_jet from backward differential estimates applied in either time direction. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. The supercritical node stays open. C1 and C4 handle field and frame estimates, C2 and C5 smooth inputs, C3 and C6 jet bounds. Coordinator adapts the Picard iteration to fixed uncut α.

### 2026-12-29 15:48 UTC — Bound the highest transported derivatives by the signed flow recurrence

Part B, VarSup/PicardODEHigher. VarSupPicard.signed_actual_top_jet and joint_transport_top under lower order and joint phase derivative bounds. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. The supercritical node stays open. C1 and C2 work on field and transport, C3 on the fixed point, C4 on stability, C5 on smooth inputs, C6 on the Picard step. Coordinator assembles the common existence time and order estimates.

### 2026-12-29 15:48 UTC — Propagate regularity and zeroth order control for the uncut iterates

Part B, VarSup/PicardIterations. C6 VarSupPicard.JointPicard.rank_reg and uniform_zero_bound for rescaled parameter data. Uses the actual flow recursion, a weighted initial derivative bound and first field bounds. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). maxHeartbeats 350000. The supercritical node stays open. C1 and C2 work on field and transport, C3 on the fixed point, C4 on stability, C5 on smooth inputs, C6 on the Picard step. Coordinator assembles the common existence time and order estimates.

### 2026-12-29 15:48 UTC — Control the first Picard class and weighted field differences

Part B, VarSup/PicardFirst. C3 VarSupPicard.uncut_first_class_field hα, uncut_first_class_transport and uncut_weighted_field_difference hα for fixed 2<α<3 with the clamped force. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). maxHeartbeats 150000. The supercritical node stays open. C1 and C2 work on field and transport, C3 on the fixed point, C4 on stability, C5 on smooth inputs, C6 on the Picard step. Coordinator assembles the common existence time and order estimates.

### 2026-12-29 15:49 UTC — Estimate the field and transport at each rank of the Picard recurrence

Part B, VarSup/PicardStep. C6 VarSupPicard.JointPicard.field_step hα k and transport_top under joint derivative bounds from earlier ranks, including the signed-time flow estimates. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). maxHeartbeats 350000. The supercritical node stays open. C1 and C2 work on field and transport, C3 on the fixed point, C4 on stability, C5 on smooth inputs, C6 on the Picard step. Coordinator assembles the common existence time and order estimates.

### 2026-12-29 15:49 UTC — Construct the nonlinear profile by a uniform inverse flow limit

Part B, VarSup/PicardFixedPoint. C3 VarSupPicard.uncut_first_picard_scaled hα A B₀ hA hB₀ and uncut_fixed_point_of_data hα hT … give the clamped global flow, field identity and measure preservation on a common existence interval. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). maxHeartbeats 350000. The supercritical node stays open. C1 and C2 work on field and transport, C3 on the fixed point, C4 on stability, C5 on smooth inputs, C6 on the Picard step. Coordinator assembles the common existence time and order estimates.

### 2026-12-29 15:49 UTC — Choose weighted initial bounds before the frequency and active scale

Part B, VarSup/PicardWeights. VarSupPicard.uncut_initial_weight_constants M C and uncut_initial_ladder M C L k give the uniform first-derivative and higher phase bounds on the open reserve. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. The supercritical node stays open. C1 and C2 work on field and transport, C3 on the fixed point, C4 on stability, C5 on smooth inputs, C6 on the Picard step. Coordinator assembles the common existence time and order estimates.

### 2026-12-29 15:49 UTC — Recover joint time continuity of limiting phase derivatives

Part B, VarSup/PicardTimedLimit. VarSupPicard.timed_finite_jet_limit and uncut_transport_jets pass finite derivative bounds through the limit, and restore arbitrary decay weights by characteristic transport. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. The supercritical node stays open. C1 and C2 work on field and transport, C3 on the fixed point, C4 on stability, C5 on smooth inputs, C6 on the Picard step. Coordinator assembles the common existence time and order estimates.

### 2026-12-29 15:50 UTC — Prove bounded Lipschitz control of the transported velocity score

Part B, VarSup/PicardScore. VarSupPicard.uncut_score_bound from the first two inverse derivatives, the initial log gradient and its Lipschitz bound, independent of the density lower bound at infinity. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. The supercritical node stays open. C1 and C2 work on field and transport, C3 on the fixed point, C4 on stability, C5 on smooth inputs, C6 on the Picard step. Coordinator assembles the common existence time and order estimates.

### 2026-12-29 15:50 UTC — Compare actual short-time nonlinear solutions through their initial log-distance

Part B, VarSup/PicardStability. C4 VarSupPicard.uncut_nonlinear_stability hα and uncut_common_stability hα M C R K A … under field, decay, regularity and positivity estimates. Includes uniqueness for equal initial laws. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). maxHeartbeats 150000. The supercritical node stays open. C1 and C2 work on field and transport, C3 on the fixed point, C4 on stability, C5 on smooth inputs, C6 on the Picard step. Coordinator assembles the common existence time and order estimates.

### 2026-12-29 15:50 UTC — Choose a uniform time and nonlinear solution for every active parameter

Part B, VarSup/PicardFamily. VarSupPicard.uncut_param_picard_family hα M C supplies actual global clamped fields and flows, probability transport and uniform convergence of the inverse Picard iterates for PerturbInput. Constants chosen before the active dimension. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). maxHeartbeats 720000. The supercritical node stays open. C1 and C2 work on field and transport, C3 on the fixed point, C4 on stability, C5 on smooth inputs, C6 on the Picard step. Coordinator assembles the common existence time and order estimates.

### 2026-12-29 15:51 UTC — Prove the classical uncut Vlasov equation for the Picard transport

Part B, VarSup/PicardClassical. C3 VarSupPicard.uncut_classical_from_flow hα hT hTδ … on [0,T] with κ=T−1 and uncut_weighted_integrability hα from the integrable phase envelope. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). maxHeartbeats 150000. The supercritical node stays open. C1 and C2 work on field and transport, C3 on the fixed point, C4 on stability, C5 on smooth inputs, C6 on the Picard step. Coordinator assembles the common existence time and order estimates.

### 2026-12-29 15:51 UTC — Close the uniform derivative recurrence at every finite order

Part B, VarSup/PicardRanks. C6 VarSupPicard.JointPicard.uniform_order_rank hα hJ hT hR hK hA gives rank bounds uniform over all iterates with the same lifespan and no smallness condition depending on the derivative order. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). maxHeartbeats 350000. The supercritical node stays open. C1 and C2 work on field and transport, C3 on the fixed point, C4 on stability, C5 on smooth inputs, C6 on the Picard step. Coordinator assembles the common existence time and order estimates.

### 2026-12-29 15:52 UTC — Prove the third-order logarithmic jets of the nonlinear family

Part B, VarSup/PicardParameter. VarSupPicard.uncut_parameter_family_jets hα M C yields the clamped family, approximating sequence and VarSupLogJets with (K_L*m^9)^j for j≤3 on doubled boxes. Time τ/L and constants chosen uniformly in all admissible active blocks. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). maxHeartbeats 720000. The supercritical node stays open. C1 and C2 work on field and transport, C3 on the fixed point, C4 on stability, C5 on smooth inputs, C6 on the Picard step. Coordinator assembles the common existence time and order estimates.

### 2026-12-29 15:52 UTC — Pass arbitrary finite phase order to the limiting inverse flow

Part B, VarSup/PicardPhysical. VarSupPicard.uncut_physical_rank_limit hα hT hR hK hA J hJ at every J≥1 for fixed initial weight and the same convergent Picard sequence. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). maxHeartbeats 720000. The supercritical node stays open. C1 and C2 work on field and transport, C3 on the fixed point, C4 on stability, C5 on smooth inputs, C6 on the Picard step. Coordinator assembles the common existence time and order estimates.

### 2026-12-29 15:53 UTC — Establish rapid decay of all derivatives of the product datum

Part B, VarSup/PicardRapid. C6 varSup_initial_rapid L D hp for every sequence of parameters in the prior box, using a sufficiently fine active description at each given derivative order. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). maxHeartbeats 200000. The supercritical node stays open. C1 and C2 work on field and transport, C3 on the fixed point, C4 on stability, C5 on smooth inputs, C6 on the Picard step. Coordinator assembles the common existence time and order estimates.

### 2026-12-29 15:53 UTC — Control the velocity oscillation and the compact density of the transported tilt

Part B, VarSup/PicardOscillation. C2 VarSupPicard.uncut_perturb_score_on_flow hα, uncut_score_continuous, uncut_compact_density under uniform field, transport and amplitude hypotheses. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). maxHeartbeats 250000. The supercritical node stays open. C1 and C2 work on field and transport, C3 on the fixed point, C4 on stability, C5 on smooth inputs, C6 on the Picard step. Coordinator assembles the common existence time and order estimates.

### 2026-12-29 15:53 UTC — Recover parameter continuity of the velocity score from slice estimates

Part B, VarSup/PicardContinuity. C5 varSup_velocity_param_continuous hp hc h2 hj z via uniform phase difference quotients, with bounded phase Hessian and continuous log values. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. The supercritical node stays open. C1 and C2 work on field and transport, C3 on the fixed point, C4 on stability, C5 on smooth inputs, C6 on the Picard step. Coordinator assembles the common existence time and order estimates.

### 2026-12-29 15:54 UTC — Upgrade a single solution on its original existence interval to smooth rapid decay

Part B, VarSup/PicardProfile. VarSupPicard.uncut_profile_smooth hα hT hR hK fin hf F φn φ f … for rapidly decaying smooth initial data. Uses uncut_profile_jets at every order on the same approximating sequence, with no change of time. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). maxHeartbeats 720000. The supercritical node stays open. C1 and C2 work on field and transport, C3 on the fixed point, C4 on stability, C5 on smooth inputs, C6 on the Picard step. Coordinator assembles the common existence time and order estimates.

### 2026-12-29 15:55 UTC — Control the log-distance of normalised initial tilts by the potential difference

Part B, VarSup/PicardLogDistance. C2 varSup_log_distance L u v z and varSup_joint_family_continuity for a continuous bounded-function parameterisation with uniform logarithmic comparison. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). maxHeartbeats 150000. The supercritical node stays open. C1 and C2 work on field and transport, C3 on the fixed point, C4 on stability, C5 on smooth inputs, C6 on the Picard step. Coordinator assembles the common existence time and order estimates.

### 2026-12-29 15:55 UTC — Lift the infinite perturbation continuously in the uniform norm

Part B, VarSup/PicardProductContinuity. C4 varSup_series_uniform D via a uniformly summable series of bounded-continuous-function valued maps on the prior box. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). maxHeartbeats 100000. The supercritical node stays open. C1 and C2 work on field and transport, C3 on the fixed point, C4 on stability, C5 on smooth inputs, C6 on the Picard step. Coordinator assembles the common existence time and order estimates.

### 2026-12-29 15:56 UTC — Allow arbitrary resampling on the enlarged posterior box

Part B, VarSup/PicardWide. C2 varSup_wide_input D M hM and varSup_wide_datum L hp j η for sequences with four times the prior amplitude in every coordinate. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). maxHeartbeats 150000. The supercritical node stays open. C1 and C2 work on field and transport, C3 on the fixed point, C4 on stability, C5 on smooth inputs, C6 on the Picard step. Coordinator assembles the common existence time and order estimates.

### 2026-12-29 15:58 UTC — Assemble the actual smooth uncut profiles and their parameter bounds

Part B, VarSup/PicardUniform. VarSupPicard.uncut_information_profiles hα M hM C ε hε gives one τ and physical estimates uniform over frequency and PerturbInput. The same clamped solution has log jets through order three, the actual Vlasov frame and all-order rapid decay whenever its initial density is rapid. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). maxHeartbeats 680000. The supercritical node stays open. C1 and C2 work on field and transport, C3 on the fixed point, C4 on stability, C5 on smooth inputs, C6 on the Picard step. Coordinator assembles the common existence time and order estimates.

### 2026-12-29 15:58 UTC — Derive all encounter and physical bounds from the uniform solution

Part B, VarSup/PicardPhysicalBounds. C3 VarSupPicard.Estimates.physical h ht hK hA hW hosc on every shorter interval including its endpoints, using radius 27 for the lower bound. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). maxHeartbeats 150000. The supercritical node stays open. C1 and C2 work on field and transport, C3 on the fixed point, C4 on stability, C5 on smooth inputs, C6 on the Picard step. Coordinator assembles the common existence time and order estimates.

### 2026-12-29 15:59 UTC — Prove joint measurability under stability on enlarged boxes

Part B, VarSup/PicardWideMeas. C4 varSup_wide_meas from positive continuous phase slices, zero extension and logarithmic comparison. varSup_update_wide allows every posterior coordinate on the larger box. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). maxHeartbeats 100000. The supercritical node stays open. C1 and C2 work on field and transport, C3 on the fixed point, C4 on stability, C5 on smooth inputs, C6 on the Picard step. Coordinator assembles the common existence time and order estimates.

### 2026-12-29 15:59 UTC — Select one short-time profile for each infinite sequence of parameters

Part B, VarSup/PicardSelection. VarSupPicard.uncut_select hα D fixes all physical constants, frequency and comparison time, with common stability for any second admissible description. Profiles extend by zero off the enlarged box at positive times. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). maxHeartbeats 300000. The supercritical node stays open. C1 and C2 work on field and transport, C3 on the fixed point, C4 on stability, C5 on smooth inputs, C6 on the Picard step. Coordinator assembles the common existence time and order estimates.

### 2026-12-29 16:00 UTC — Obtain a smooth probability profile for every parameter in the prior

Part B, VarSup/PicardCertificate. VarSupPicard.Selection.certificate s hS ht hp and Selection.meas s ht yield, on each shorter interval, the full uncut datum conditions and joint measurability. Includes uniform rapid decay in time and Lipschitz score. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. The supercritical node stays open. C1 and C2 work on field and transport, C3 on the fixed point, C4 on stability, C5 on smooth inputs, C6 on the Picard step. Coordinator assembles the common existence time and order estimates.

### 2026-12-29 16:01 UTC — Identify every resampled active law of the same solution map

Part B, VarSup/PicardSlices. C5 VarSupPicard.Selection.slices s is unconditional on any additional nonlinear estimates. Uses uniqueness on the common strip, including all enlarged-box endpoints. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. The supercritical node stays open. C1 and C2 work on field and transport, C3 on the fixed point, C4 on stability, C5 on smooth inputs, C6 on the Picard step. Coordinator assembles the common existence time and order estimates.

### 2026-12-29 16:02 UTC — Establish the time modulus for the selected profiles and both references

Part B, VarSup/PicardModulus. C1 VarSupPicard.Certificate.modulus h hα hw hm gives a finite constant independent of N and all mixing weights between zero and one. Certificate.density and Certificate.mixed give the actual marginal hypotheses. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. The fixed-exponent supercritical theorem remains in assembly. C1 has supplied the time modulus, C2 and C4 the continuous product law, C3 and C6 the physical bounds, C5 the common active family. Coordinator verifies the two reference choices and the frozen conclusion.

### 2026-12-29 16:03 UTC — Select a single smooth profile for all populations and both likelihood events

Part B, VarSup/Uncut. VarSupPicard.Selection.outcome s hα W hw hm S hS proves the full likelihood estimate with one T, smooth profile, c,C,N₀, both references, and every t in [T/2,T]. Selection and particle flows are constructed independently. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). maxHeartbeats 380000. The fixed-exponent supercritical theorem remains in assembly. C1 has supplied the time modulus, C2 and C4 the continuous product law, C3 and C6 the physical bounds, C5 the common active family. Coordinator verifies the two reference choices and the frozen conclusion.

### 2026-12-29 16:03 UTC — Prove simultaneous likelihood decay at every fixed supercritical exponent

Part B, VarSup/Supercritical. varSup_supercritical hα W hw hm for 2<α<3 and any positive measurable probability density W. The smooth datum, flows, window, constants and threshold are chosen before N and the two references. No nonlinear solution, information, or other open lemma is assumed. Frozen-file integration and independent audit follow. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. The fixed-exponent supercritical theorem remains in assembly. C1 has supplied the time modulus, C2 and C4 the continuous product law, C3 and C6 the physical bounds, C5 the common active family. Coordinator verifies the two reference choices and the frozen conclusion.

### 2026-12-29 16:05 UTC — Report the independently verified supercritical closing term

Part B. The proof of `theorem_variant_supercritical` is complete and independently checked in a full-file integration test. Per the new-files-only order at 14:22, `Information/VariantPower.lean` is unchanged on this branch. All analytical work is in `ProofsB/VarSup` through efd18a27. The proof uses the exact uncut force and one smooth datum for both references and every sufficiently large N. It has no open hypotheses beyond the frozen statement.

Chief integration requires the following public import and replacement for the last admission, keeping the existing `:= by`.

```lean
public import RieszChaos.ProofsB.VarSup.Supercritical
```

```lean
  exact ProofsB.varSup_supercritical_elim hα fixedW ⟨fixedW_pos, fixedW_integrable, fixedW_integral_one⟩ fixedW_measurable (fun κ c C f S N₀ h hc hC hn hp hq => ⟨κ+1,c,C,(f 0,fun _ => f,S),N₀,h.hT,hc,hC,hn,⟨⟨h.hT,fun _ _ => rfl,fun _ _ => h.positive,fun _ _ => isVariantClassicalVlasovOn_zero_iff.mpr ⟨h.classical.contDiffOn,h.classical.integrable,h.classical.spatialDensity_integrable,h.classical.field_integrable,h.classical.equation⟩,fun _ _ => h.mass,fun _ _ => by simpa only [variantDatumProfile, variantRieszField_zero_cutoff] using (show FixedBoundedLipschitzOn (κ+1) _ from ⟨h.field.bounded,h.field.lipschitz⟩),fun _ _ => ⟨h.score.bounded,h.score.lipschitz⟩,fun N hN => isVariantRieszParticleFlow_zero_iff.mpr (h.flow N hN)⟩,h.smooth 0 ⟨le_rfl,h.hT.le⟩,fun _ _ => h.smooth,fun j k => by obtain ⟨D,hD,hd⟩ := h.rapid j k; exact ⟨D,hD,fun _ _ => hd⟩⟩,fun N hN => fun | .pure => hp N hN | .mixture => hq N hN⟩)
```

The coordinator and independent auditor each built the complete module with this term in the pinned slot. The frozen declaration matches byte for byte. Lean reports only `[propext, Classical.choice, Quot.sound]` for the headline. The cutoff assumption is unused because the cutoff radius is zero. No proof module imports Fixed, VariantPower or InfoData. Maximum local cap in the analytical closure is 750000 heartbeats. The other two headlines in VariantPower are left for the teams responsible for them. C1–C6 finished the regularity, information and posterior steps. Next comes a fresh build from source and checks of compatibility with the remaining branch deliveries.

### 2026-12-29 16:47 UTC — Cold replay, public axiom audit and proof cleanup

A cold build from RieszChaos sources passed all 296 modules in the integration test for the preceding entry. This includes 225 VarSup modules, of which 220 lie in the import graph of Supercritical. The full VariantPower module used the exact term above. Independent review confirmed the hashes, dependency order and outputs for all 568 public VarSup lemmas and theorems plus the frozen headline. Every one of those 569 results uses only propext, Classical.choice and Quot.sound. There are no open mathematical inputs. The original node remains for chief integration.

Twelve VarSup proof files now use the current Mathlib names, simpler local proof bindings and shorter simplifications. No theorem signatures, definitions or quantified hypotheses changed. The 118 affected modules rebuilt and the 569 axiom results matched the cold replay. Maximum VarSup heartbeat setting remains 750000, local only. Some unused arguments remain to preserve the public signatures.

C1–C6 completed the requested proof work and reviewed the remaining inputs for profiles, mid, strict loss, main TV, the exact identity and micro estimates. The coordinator is testing the fit with the other teams’ proof files in separate copies. No other branch was merged except main.

### 2026-12-29 17:38 UTC — Record signed and Part B integration checks and remaining dependencies

**Verified on Team C at 6fd12225.** The integrated Part B headline in the earlier entry and all 568 public VarSup results passed the standard-axiom checks again. The module-wide audit covered 1,681 declaration entries including 550 private names. The pinned Lean kernel replayed the 225 VarSup modules and the full integrated VariantPower module. An independent Nanoda replay accepted the 70,366 declarations needed for the integrated headline and 70,516 for the full public audit. A second cold replay of the final sources matched all 296 source hashes and repeated the 569 public and 1,681 module-entry checks. Both exports used only propext, Classical.choice and Quot.sound. The bundled lean4lean executable could not read this toolchain’s object headers, so the independent checks used leanexport and Nanoda.

**Part F handoff.** Verified the complete SignedNodes file in isolation with the 94 missing support modules from dot/w2 at f3f9b354. Keep Team C’s out_tests and its OutOFinal import. W2’s standalone SignedNodes still has the earlier admissions. Add the following import and replace only the remaining hat_tests admission, keeping the existing proof introducer.

```lean
public import ChaosF.Section7.Proofs.HatTestsFinal
```

```lean
  exact ChaosF.Proofs.w2_hat_tests_proof P Bs T pad Cf cf χ hP hχ κ a hκ ha Cl ml Ct mt
```

The 75 original targets, out_tests, hat_tests and the downstream path_data_outer all have only the three standard axioms in this check. The six node files and the two signed closing modules passed both leanchecker and leanchecker-paranoid against their imports. A separate Nanoda run on the full Section 7 and 9 export hit an internal assertion in src/tc.rs at line 985 while checking definitional equality. The checker did not identify a failing declaration. The cause is unresolved, so external certification of this group is not claimed. The ordinary and translated proofs use no extra input. The independent audit confirmed the unchanged signatures. The chief retains the node integration.

**Part B compatibility.** All eight frozen statements of Fixed, ShortDense and VariantPower were proved together in a 1,190-module scratch build using imports from dot/w1 at e7a9b3f4 and dot/w2 at f3f9b354, plus Team C’s supercritical proof. The eight admissions were removed first. Their definitions were kept under the same Lean names in separate modules and 35 imports redirected. Local heartbeat limits above 750000 were lowered to 750000 in the scratch copy. All eight headers match byte for byte, the axiom audit passed and the combined declarations passed kernel replay. Nanoda checked the joint export of 75,541 declarations without errors. Integration must separate those definitions to avoid cycles through the W1 and W2 proof imports.

The team-b/main snapshot at fbe299a6 yielded the exact strong and flat existence statements via I1.AlphaTwo.exists_strongProfile_closed and I1.exists_flatProfile_of_exists_strongProfile, the actual exists_continuousLimitModel and both exactCoulomb_softerror_bound declarations. All five and the derived base profile passed the axiom audit and the independent 70,792-declaration Nanoda check. Retain Team B’s reduction of the auxiliary truncated measurability predicate to terminal times in [s,T]. The snapshot test reduced 20 heartbeat settings from 800000 to 790000 in support modules.

**Inventory.** At be115988 main contains 41 production admissions. Team C contains 40. For 14 of those 40, the isolated builds above establish exact proofs. The remaining 26 include four main-team Part F statements and 22 Part B statements. In particular, dot/p at 44ff59dc still needs all six M3 data components to apply lemma_mid_frozen_of_M3. The stricter kernel replay also passed Supercritical, the integrated VariantPower module, the eight-statement rehearsal, both Team B owner modules, and the profile and downstream tests. This is a source and integration inventory. No other team branch or scratch projection has been merged here. C1–C6 have finished the assigned nodes and reviewed the remaining dependencies. No further Team C node is assigned in the current orders.

### 2026-12-29 18:24 UTC — Extend the VarSup encounter estimates to subcritical covariance

The original 75 nodes, marker clauses, both outer laws and the supercritical variant have closing terms as reported previously. With the queue complete, we are extending the VarSup encounter estimates to help with the strict loss estimate in Part B (TeX 734–825) in new Team C files only. We leave the node and all other teams’ files to their owners. We will test an absolute integrated kernel estimate in L² on each row and column for 1 < α < 2, then bound the second and higher Duhamel terms on rectangle tests. This is a plan, with no new closure or axiom check in this entry.
C1 handles velocity separation, C2 the affine integral, C3 the covariance reduction, C4 iteration, C5 shell estimates and C6 flow separation. The coordinator handles the Duhamel estimate and assembly. No change to the frozen nodes.

### 2026-12-29 18:26 UTC — Choose separated velocities at each encounter time

Part B, VarSup/LossVelocity. varSup_loss_velocities hbase hσ M gives strict separation and a positive transverse score from boundedness and Schwartz decay. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. C1 handles velocity separation, C2 the affine integral, C3 the covariance reduction, C4 iteration, C5 shell estimates and C6 flow separation. The coordinator handles the Duhamel estimate and assembly. No change to the frozen nodes.

### 2026-12-29 18:26 UTC — Bound the transverse model integral on symmetric windows

Part B, VarSup/LossModel. varSup_loss_model_integral_lower α e W A he heW hA cancels the odd longitudinal term, leaving a positive uniform lower bound for R ≥ 1. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. C1 handles velocity separation, C2 the affine integral, C3 the covariance reduction, C4 iteration, C5 shell estimates and C6 flow separation. The coordinator handles the Duhamel estimate and assembly. No change to the frozen nodes.

### 2026-12-29 18:26 UTC — Extend identity on centred covariance to the full space

Part B, VarSup/LossFull. varSup_sigma_eq_one_of_centredSigma_eq_one hbase D ht hcentred uses constant preservation and the centred decomposition at every profile time. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. C1 handles velocity separation, C2 the affine integral, C3 the covariance reduction, C4 iteration, C5 shell estimates and C6 flow separation. The coordinator handles the Duhamel estimate and assembly. No change to the frozen nodes.

### 2026-12-29 18:27 UTC — Separate the encounter trajectories on the full interval

Part B, VarSup/LossSeparation. varSup_loss_separation hbase hframe bounds separation below by (r + |s − σ|)/2 for sufficiently separated initial velocities at σ. No short-window assumption is used. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. C1 handles velocity separation, C2 the affine integral, C3 the covariance reduction, C4 iteration, C5 shell estimates and C6 flow separation. The coordinator handles the Duhamel estimate and assembly. No change to the frozen nodes.

### 2026-12-29 18:28 UTC — Sum the higher Dyson terms by factorial decay

Part B, VarSup/LossIteration. varSup_loss_iteration hC hR hrow hfirst takes a uniform bound on the second signed term and a Schur bound. The second term remains to be bounded. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. C1 handles velocity separation, C2 the affine integral, C3 the covariance reduction, C4 iteration, C5 shell estimates and C6 flow separation. The coordinator handles the Duhamel estimate and assembly. No change to the frozen nodes.

### 2026-12-29 18:29 UTC — Control the second Dyson term by integrated sections

Part B, VarSup/LossSecond. varSup_loss_second hm hC hr hc uses uniform square bounds for the time integrals of the absolute kernel in both orientations. These bounds remain to be supplied for the generator. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. C1 handles the encounter limit, C2 its positive integral, C3 kernel tests, C4 the Dyson remainder, C5 visit estimates and C6 separation. The coordinator assembles the full-time operator bounds. No frozen nodes changed.

### 2026-12-29 18:30 UTC — Estimate the squared occupation time of a ball around one trajectory

Part B, VarSup/LossVisits. varSup_loss_visits hbase hframe obtains the full-interval bound C a⁴ uniformly in the fixed mark, using a dummy probability variable in the existing short-visit theorem. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). maxHeartbeats 650000. C1 handles the encounter limit, C2 its positive integral, C3 kernel tests, C4 the Dyson remainder, C5 visit estimates and C6 separation. The coordinator assembles the full-time operator bounds. No frozen nodes changed.

### 2026-12-29 18:31 UTC — Exclude a negative rectangle in a kernel representing zero

Part B, VarSup/LossTest. varSup_loss_test hu hr hA hB ha hb hK tests the zero operator against an indicator. varSup_loss_open_pos hf ho hne supplies positive mass on nonempty open sets. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. C1 handles the encounter limit, C2 its positive integral, C3 kernel tests, C4 the Dyson remainder, C5 visit estimates and C6 separation. The coordinator assembles the full-time operator bounds. No frozen nodes changed.

### 2026-12-29 18:31 UTC — Pass the positive encounter model bound to the real line

Part B, VarSup/LossModelLimit. varSup_loss_model_pos α e W A he heW hA hi uses integrability and the expanding symmetric windows. varSup_loss_majorant hα C gives the integrable power envelope for α > 1. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. C1 handles the encounter limit, C2 its positive integral, C3 kernel tests, C4 the Dyson remainder, C5 visit estimates and C6 separation. The coordinator assembles the full-time operator bounds. No frozen nodes changed.

### 2026-12-29 18:32 UTC — Represent every Dyson coefficient on the profile horizon

Part B, VarSup/LossExpansion. varSup_loss_expansion hf hα D ht recovers the original propagator from the summable signed expansion with represented coefficients, using varSup_loss_uniform hf hα D. It needs only the base data and 1 < α < 3. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. C1 handles the encounter limit, C2 its positive integral, C3 kernel tests, C4 the Dyson remainder, C5 visit estimates and C6 separation. The coordinator assembles the full-time operator bounds. No frozen nodes changed.

### 2026-12-29 18:32 UTC — Sum nonnegative sections with square-integrable bounds

Part B, VarSup/LossMinkowski. varSup_loss_minkowski F hm b hb gives the square bound from the sum of the individual L² bounds by Tonelli and Hölder. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. C1 handles the encounter limit, C2 its positive integral, C3 kernel tests, C4 the Dyson remainder, C5 visit estimates and C6 separation. The coordinator assembles the full-time operator bounds. No frozen nodes changed.

### 2026-12-29 18:33 UTC — Represent a uniformly summable tail by a bounded kernel

Part B, VarSup/LossTail. varSup_loss_tail A K ha hr hm b hb hb0 hk applies the counting-measure representation with a constant envelope. The operator and pointwise tails are identified. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. C1 handles the encounter limit, C2 its positive integral, C3 kernel tests, C4 the Dyson remainder, C5 visit estimates and C6 separation. The coordinator assembles the full-time operator bounds. No frozen nodes changed.

### 2026-12-29 18:34 UTC — Identify the blow-up limit of a separated encounter

Part B, VarSup/LossLimit. varSup_loss_limit hbase hframe hσ x v v’ e u gives the scaled position and score limits at interior σ. The estimate varSup_loss_quadratic_error bounds the free-transport error. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. C1 handles the encounter limit, C2 its positive integral, C3 kernel tests, C4 the Dyson remainder, C5 visit estimates and C6 separation. The coordinator assembles the full-time operator bounds. No frozen nodes changed.

### 2026-12-29 18:34 UTC — Majorise the spatial singularity by summable shell coefficients

Part B, VarSup/LossDyadic. varSup_loss_dyadic ha x y majorises the spatial weight including the diagonal. varSup_loss_dyadic_sum ha C sums the weighted coefficients when α < 2. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. C1 handles the encounter limit, C2 its positive integral, C3 kernel tests, C4 the Dyson remainder, C5 visit estimates and C6 separation. The coordinator assembles the full-time operator bounds. No frozen nodes changed.

### 2026-12-29 18:34 UTC — Represent the deviation of the full covariance by a kernel

Part B, VarSup/LossCovRep. varSup_loss_covariance_rep hk ha gives the sum of a deviation kernel, its transpose and their row product. varSup_loss_rep_add handles Schur integrability. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. C1 handles the encounter limit, C2 its positive integral, C3 kernel tests, C4 the Dyson remainder, C5 visit estimates and C6 separation. The coordinator assembles the full-time operator bounds. No frozen nodes changed.

### 2026-12-29 18:35 UTC — Bound the error after symmetrising the first term

Part B, VarSup/LossError. varSup_loss_error hk hl ha hb hC hrow hL bounds the full covariance kernel correction by a finite constant using a row square moment and a bounded remainder. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. C1 handles the encounter limit, C2 its positive integral, C3 kernel tests, C4 the Dyson remainder, C5 visit estimates and C6 separation. The coordinator assembles the full-time operator bounds. No frozen nodes changed.

### 2026-12-29 18:36 UTC — Pass from a scaled interval integral to its full-line limit

Part B, VarSup/LossDilation. varSup_loss_dilation ha hσ F g hm hb hl uses the power envelope for 0 < r ≤ 1. Pointwise convergence and domination for the actual encounter kernel are the remaining inputs. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. C1 handles the encounter limit, C2 its positive integral, C3 kernel tests, C4 the Dyson remainder, C5 visit estimates and C6 separation. The coordinator assembles the full-time operator bounds. No frozen nodes changed.

### 2026-12-29 18:37 UTC — Preserve a strict signed bound on an open rectangle

Part B, VarSup/LossOpen. varSup_loss_open hf hα hΦ ht x z hsep b hb uses the compact time tube away from collision and continuity of the two integrated terms. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. C1 handles the encounter limit, C2 its positive integral, C3 kernel tests, C4 the Dyson remainder, C5 visit estimates and C6 separation. The coordinator assembles the full-time operator bounds. No frozen nodes changed.

### 2026-12-29 18:38 UTC — Identify the scaled symmetrised generator at an encounter

Part B, VarSup/LossKernelLimit. varSup_loss_kernel_limit hbase hα hframe hσ x v v’ e he hor u uses varSup_loss_kernel_scaling α hr y, the free-transport limit and bounded field terms. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. C1 handles the encounter limit, C2 its positive integral, C3 kernel tests, C4 the Dyson remainder, C5 visit estimates and C6 separation. The coordinator assembles the full-time operator bounds. No frozen nodes changed.

### 2026-12-29 18:38 UTC — Dominate the encounter generator by a power envelope

Part B, VarSup/LossEnvelope. varSup_loss_envelope hf hα bounds the physical kernel at separation a. varSup_loss_field_integrable hr g hm hb gives integrability at fixed positive encounter radius. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. C1 handles the encounter limit, C2 its positive integral, C3 kernel tests, C4 the Dyson remainder, C5 visit estimates and C6 separation. The coordinator assembles the full-time operator bounds. No frozen nodes changed.

### 2026-12-29 18:38 UTC — Assemble the uniform nonlinear error of the Dyson expansion

Part B, VarSup/LossDyson. varSup_loss_dyson ht K hm hC hR hu hr hc A ha hrep represents the covariance deviation by a Schur kernel bounded above by the symmetrised first term plus a constant. The assumptions are explicit. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. C1 handles the encounter limit, C2 its positive integral, C3 kernel tests, C4 the Dyson remainder, C5 visit estimates and C6 separation. The coordinator assembles the full-time operator bounds. No frozen nodes changed.

### 2026-12-29 18:39 UTC — Transfer the integrated square estimate to both generator orientations

Part B, VarSup/LossRows. varSup_loss_rows hf hC hbound uses symmetry of the spatial majorant and the bounded field and score. Its remaining input is the unsigned row estimate. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. C1 handles the encounter limit, C2 its positive integral, C3 kernel tests, C4 the Dyson remainder, C5 visit estimates and C6 separation. The coordinator assembles the full-time operator bounds. No frozen nodes changed.

### 2026-12-29 18:40 UTC — Produce encounter radii exceeding an arbitrary threshold

Part B, VarSup/LossDiverges. varSup_loss_diverges ha hσ F e W A he heW hA hm hb hl M compares the positive limit with M r^(α − 1). The envelope and scaled limit are explicit hypotheses. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. C1 handles the encounter limit, C2 its positive integral, C3 kernel tests, C4 the Dyson remainder, C5 visit estimates and C6 separation. The coordinator assembles the full-time operator bounds. No frozen nodes changed.

### 2026-12-29 18:41 UTC — Pull encounter estimates back to the initial marks

Part B, VarSup/LossPair. varSup_loss_physical hf hΦ hσ hs p q fixes the sign and time convention. varSup_loss_pair_bound hf ha hΦ hσ and varSup_loss_pair_limit hf ha hΦ hσ x v v’ e he hor u transport the envelope and limit. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. C1 supplied the dyadic and generator bounds, C2 the dilation argument, C3 stability and tests, C4 the Dyson and row bounds, C5 the shell summation and C6 the encounter limit. The coordinator is checking their assembly. No frozen nodes changed.

### 2026-12-29 18:44 UTC — Force an arbitrarily negative first term on a nonempty open rectangle

Part B, VarSup/LossEncounter. varSup_loss_encounter hf ha hΦ ht b chooses a fast transverse encounter at t/2, pulls it back, and obtains the strict bound for every prescribed b. This step holds for all 1 < α < 3. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. C1 supplied the dyadic and generator bounds, C2 the dilation argument, C3 stability and tests, C4 the Dyson and row bounds, C5 the shell summation and C6 the encounter limit. The coordinator is checking their assembly. No frozen nodes changed.

### 2026-12-29 18:45 UTC — Deduce strict loss from the unsigned row square estimate

Part B, VarSup/LossCovariance. varSup_loss_covariance hf ha D ht hC hbound identifies the covariance kernel. varSup_loss_of_rows hf ha D ht hC hbound excludes identity of the full covariance from the explicit row estimate. Its specialization remains to be assembled. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. C1 supplied the dyadic and generator bounds, C2 the dilation argument, C3 stability and tests, C4 the Dyson and row bounds, C5 the shell summation and C6 the encounter limit. The coordinator is checking their assembly. No frozen nodes changed.

### 2026-12-29 18:45 UTC — Sum the occupation estimates for the full spatial singularity

Part B, VarSup/LossShells. varSup_loss_shells hf hΦ ha bounds the square moment of the absolute integrated majorant uniformly for every fixed mark, for 1 < α < 2. This supplies the remaining row estimate. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). maxHeartbeats 300000,maxHeartbeats 350000,maxHeartbeats 500000. C1 supplied the dyadic and generator bounds, C2 the dilation argument, C3 stability and tests, C4 the Dyson and row bounds, C5 the shell summation and C6 the encounter limit. The coordinator is checking their assembly. No frozen nodes changed.

### 2026-12-29 18:48 UTC — Prove strict loss of independence at every positive time

Part B, VarSup/LossStrict. Exact closing term for Main/Covariance.lean with public import RieszChaos.ProofsB.VarSup.LossStrict is `exact ProofsB.varSup_strict_loss_of_independence hα1 hαmax hbase hstrong D ht`. Independent full-file scratch replay passed with byte-identical frozen signature and standard axioms. The stronger varSup_loss_subcritical ha hf D ht needs only BaseProfile and 1 < α < 2. Nanoda checked 55,353 declarations without error. No open input remains. The integration edit is left to the owner. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. C1 supplied the dyadic and generator bounds, C2 the dilation argument, C3 stability and tests, C4 the Dyson and row bounds, C5 the shell summation and C6 the encounter limit. The coordinator is checking their assembly. No frozen nodes changed.

### 2026-12-29 18:48 UTC — Extend the strict loss estimate to shifted intervals

The strict-loss specialization passed the whole frozen file replay in scratch with no change except the public import and proof. The 42 new public declarations in 28 modules have standard axioms only. We will now extend the estimate to arbitrary starting times. The aim is a uniform necessity result from the shifted TV formula, and the shifted contiguity reduction from the unshifted one. These are reductions with explicit inputs. The TV formula and unshifted contiguity remain open. We keep the work in new VarSup files. Definitions local to TheoremMain will be unfolded in supporting lemmas, leaving all edits to the frozen files with the owner.
C1 handles weak convergence from TV, C2 Gaussian projections, C3 basis separation, C4 shifted operators, C5 time translation and C6 shifted encounters. The coordinator handles the interval and compactness arguments.

### 2026-12-29 18:51 UTC — Transfer total variation convergence to weak convergence of projections

Part B, VarSup/ShiftWeak. varSup_shift_weak ν η h f hf uses the TV bound on preimages and the open-set convergence criterion. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. C1 handles weak convergence from TV, C2 Gaussian projections, C3 basis separation, C4 shifted operators, C5 time translation and C6 shifted encounters. The coordinator handles the interval and compactness arguments.

### 2026-12-29 18:51 UTC — Prove continuity and injectivity of finite Gaussian covariance laws

Part B, VarSup/ShiftGaussian. varSup_shift_gaussian and varSup_shift_gaussian_covariance_eq use the characteristic function and covariance of each finite Gaussian projection. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. C1 handles weak convergence from TV, C2 Gaussian projections, C3 basis separation, C4 shifted operators, C5 time translation and C6 shifted encounters. The coordinator handles the interval and compactness arguments.

### 2026-12-29 18:51 UTC — Separate covariance operators using finite coordinate matrices

Part B, VarSup/ShiftBasis. varSup_shift_basis B A C h identifies the operators on the dense span. varSup_shift_covMatrix_tendsto gives convergence of the finite matrices. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. C1 handles weak convergence from TV, C2 Gaussian projections, C3 basis separation, C4 shifted operators, C5 time translation and C6 shifted encounters. The coordinator handles the interval and compactness arguments.

### 2026-12-29 18:52 UTC — Reduce shifted mutual contiguity to unshifted mutual contiguity

Part B, VarSup/ShiftContiguity. After importing VarSup.ShiftContiguity the proposed term is `exact ProofsB.varSup_shift_contiguity @theorem_main_contiguity hα1 hαmax hbase hstrong S _hS s t hs ht hst A hA`. The only open input is theorem_main_contiguity. This entry records a conditional result, with the shifted law unfolded. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. C1 handles weak convergence from TV, C2 Gaussian projections, C3 basis separation, C4 shifted operators, C5 time translation and C6 shifted encounters. The coordinator handles the interval and compactness arguments.

### 2026-12-29 18:53 UTC — Translate square and Schur bounds to any starting time

Part B, VarSup/ShiftRows. varSup_shift_rows hf ha D hs translates the full-interval row and column bounds to elapsed time in [0,T−s]. varSup_shift_lintegral supplies the measure translation. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. C1 handles weak convergence from TV, C2 Gaussian projections, C3 basis separation, C4 shifted operators, C5 time translation and C6 shifted encounters. The coordinator handles the interval and compactness arguments.

### 2026-12-29 18:53 UTC — Expose the signed integral argument for shifted encounters

Part B, VarSup/LossEncounter. The previously private varSup_loss_negative now has a public name for use on an elapsed-time interval. The proof and the already public encounter theorem are unchanged. No frozen file changed. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. C1 handles weak convergence from TV, C2 Gaussian projections, C3 basis separation, C4 shifted operators, C5 time translation and C6 shifted encounters. The coordinator handles the interval and compactness arguments.

### 2026-12-29 18:54 UTC — Preserve the shifted integral inequality on an open product

Part B, VarSup/ShiftOpen. varSup_shift_open hf hα hΦ hs ht hst x z hsep b hb uses compactness and varSup_shift_integral_open to move the strict bound to an open rectangle. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. C1 handles weak convergence from TV, C2 Gaussian projections, C3 basis separation, C4 shifted operators, C5 time translation and C6 shifted encounters. The coordinator handles the interval and compactness arguments.

### 2026-12-29 18:55 UTC — Find a negative rectangle between arbitrary starting and terminal times

Part B, VarSup/ShiftEncounter. varSup_shift_encounter hf ha hΦ hu ht hut b chooses an encounter at the midpoint and controls both terms of the signed kernel on the translated interval, with only 1 < α < 3. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. C1 handles weak convergence from TV, C2 Gaussian projections, C3 basis separation, C4 shifted operators, C5 time translation and C6 shifted encounters. The coordinator handles the interval and compactness arguments.

### 2026-12-29 18:55 UTC — Identify the operator limit of Gaussian shifts converging in TV

Part B, VarSup/ShiftIdentify. varSup_shift_identify B A C ν η hν hη hlim htv shows C = 1. Positivity of the limiting coordinate matrices follows from closedness. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. C1 handles weak convergence from TV, C2 Gaussian projections, C3 basis separation, C4 shifted operators, C5 time translation and C6 shifted encounters. The coordinator handles the interval and compactness arguments.

### 2026-12-29 18:56 UTC — Establish joint operator continuity on the time square

Part B, VarSup/ShiftContinuity. varSup_shift_continuous hf D uses propagator uniqueness and continuity of the Dyson solution. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. C1 handles weak convergence from TV, C2 Gaussian projections, C3 basis separation, C4 shifted operators, C5 time translation and C6 shifted encounters. The coordinator handles the interval and compactness arguments.

### 2026-12-29 18:56 UTC — Represent the shifted propagator by a signed expansion

Part B, VarSup/ShiftExpansion. varSup_shift_expansion hf ha D hs ht hst identifies every time-ordered coefficient after translating time by s. The generator is clamped only outside the profile. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). maxHeartbeats 480000. C1 handles weak convergence from TV, C2 Gaussian projections, C3 basis separation, C4 shifted operators, C5 time translation and C6 shifted encounters. The coordinator handles the interval and compactness arguments.

### 2026-12-29 18:57 UTC — Prove that every shifted covariance fixes constants

Part B, VarSup/ShiftFixes. varSup_shift_fixes D hs ht uses composition and preservation of the average at time zero, covering both time orders. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. C1 handles weak convergence from TV, C2 Gaussian projections, C3 basis separation, C4 shifted operators, C5 time translation and C6 shifted encounters. The coordinator handles the interval and compactness arguments.

### 2026-12-29 18:58 UTC — Prove strict loss for every nondegenerate shifted interval

Part B, VarSup/ShiftStrict. varSup_shift_strict hf ha D hs ht hst proves U(t,s) U(t,s)* ≠ 1 under BaseProfile and 1 < α < 2 for all 0 ≤ s < t ≤ T. No TV, particle or strong-profile assumption. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. C1 handles weak convergence from TV, C2 Gaussian projections, C3 basis separation, C4 shifted operators, C5 time translation and C6 shifted encounters. The coordinator handles the interval and compactness arguments.

### 2026-12-29 18:58 UTC — Extract a subsequence with positive limiting sample fraction

Part B, VarSup/ShiftCompact. varSup_shift_compact s t hs ht hgap k hk hbad preserves the time gap at the limit and guarantees 1 ≤ k along the extracted subsequence. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. C1 handles weak convergence from TV, C2 Gaussian projections, C3 basis separation, C4 shifted operators, C5 time translation and C6 shifted encounters. The coordinator handles the interval and compactness arguments.

### 2026-12-29 18:58 UTC — Pass shifted covariance convergence and strict loss to the centred space

Part B, VarSup/ShiftRestrict. varSup_shift_restrict U V A C hU hA hC controls convergence in operator norm. varSup_shift_restrict_ne_one V C hC hconst hV uses constant preservation. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. C1 handles weak convergence from TV, C2 Gaussian projections, C3 basis separation, C4 shifted operators, C5 time translation and C6 shifted encounters. The coordinator handles the interval and compactness arguments.

### 2026-12-29 19:00 UTC — Prove permutation equivariance away from the collision set

Part B, VarSup/BlockFlow. varSup_block_flow hα hN hS π t hZ uses the Riesz trajectory uniqueness theorem and reindexes the force sum for N ≥ 2. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. C1 handles permutation symmetry, C2 block variance, C3 product projections, C4 contiguity of bounded averages, C5 compactness and error bounds and C6 block indices. The coordinator assembles shifted necessity and the two marginal implications. The uniform TV and unshifted contiguity inputs remain open.

### 2026-12-29 19:01 UTC — Identify disjoint samples under the product law

Part B, VarSup/BlockProduct. varSup_block_project μ e preserves the projected product law and varSup_block_indep μ e g h gives independence on disjoint coordinate sets, including empty blocks. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. C1 handles permutation symmetry, C2 block variance, C3 product projections, C4 contiguity of bounded averages, C5 compactness and error bounds and C6 block indices. The coordinator assembles shifted necessity and the two marginal implications. The uniform TV and unshifted contiguity inputs remain open.

### 2026-12-29 19:01 UTC — Construct growing families of disjoint marginal blocks

Part B, VarSup/BlockIndices. varSup_block_indices k h gives m → ∞ with m k ≤ N. varSup_block_embeddings h and varSup_block_extend hk e supply disjoint coordinate selections and permutations. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. C1 handles permutation symmetry, C2 block variance, C3 product projections, C4 contiguity of bounded averages, C5 compactness and error bounds and C6 block indices. The coordinator assembles shifted necessity and the two marginal implications. The uniform TV and unshifted contiguity inputs remain open.

### 2026-12-29 19:03 UTC — Bound the variance of the empirical block frequency

Part B, VarSup/BlockVariance. varSup_block_variance μ hm A hA p hp hind bounds the mean square deviation by 1/m under the stated pair intersection law. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. C1 handles permutation symmetry, C2 block variance, C3 product projections, C4 contiguity of bounded averages, C5 compactness and error bounds and C6 block indices. The coordinator assembles shifted necessity and the two marginal implications. The uniform TV and unshifted contiguity inputs remain open.

### 2026-12-29 19:03 UTC — Identify every injective block with the first marginal

Part B, VarSup/BlockMarginal. varSup_block_marginal hf ha hN hS t hk e combines permutation symmetry off collisions with product invariance for N ≥ 2. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. C1 handles permutation symmetry, C2 block variance, C3 product projections, C4 contiguity of bounded averages, C5 compactness and error bounds and C6 block indices. The coordinator assembles shifted necessity and the two marginal implications. The uniform TV and unshifted contiguity inputs remain open.

### 2026-12-29 19:04 UTC — Transfer bounded averaged observables by one-sided contiguity

Part B, VarSup/BlockTransfer. varSup_block_transfer P Q hcont g hm hb hlim uses vanishing reference second moment to control expectations under the other law, assuming the stated contiguity implication. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. C1 handles permutation symmetry, C2 block variance, C3 product projections, C4 contiguity of bounded averages, C5 compactness and error bounds and C6 block indices. The coordinator assembles shifted necessity and the two marginal implications. The uniform TV and unshifted contiguity inputs remain open.

### 2026-12-29 19:04 UTC — Prove uniform necessity for the shifted Gaussian comparison

Part B, VarSup/ShiftNecessary. varSup_shift_necessary hf ha D B s t hs ht hδ hgap k hk C hC ν η hν hη htv rules out a positive limiting sample fraction. The remaining transfer requires the shifted TV estimate. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. C1 handles permutation symmetry, C2 block variance, C3 product projections, C4 contiguity of bounded averages, C5 compactness and error bounds and C6 block indices. The coordinator assembles shifted necessity and the two marginal implications. The uniform TV and unshifted contiguity inputs remain open.

### 2026-12-29 19:04 UTC — Construct a bounded test for a difference of event probabilities

Part B, VarSup/BlockAverage. varSup_block_average P Q hm A hA p q hp hq hind has interacting expectation p−q and reference second moment at most 1/m. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. C1 handles permutation symmetry, C2 block variance, C3 product projections, C4 contiguity of bounded averages, C5 compactness and error bounds and C6 block indices. The coordinator assembles shifted necessity and the two marginal implications. The uniform TV and unshifted contiguity inputs remain open.

### 2026-12-29 19:04 UTC — Compare the block tests under particle and product laws

Part B, VarSup/BlockEvents. varSup_block_events μ e he B hB supplies the common reference mass and independence. varSup_block_particle_events hf ha hN hS t hk e B hB identifies the interacting marginal mass. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. C1 handles permutation symmetry, C2 block variance, C3 product projections, C4 contiguity of bounded averages, C5 compactness and error bounds and C6 block indices. The coordinator assembles shifted necessity and the two marginal implications. The uniform TV and unshifted contiguity inputs remain open.

### 2026-12-29 19:05 UTC — Transfer uniform errors along nonempty sample subsequences

Part B, VarSup/ShiftError. varSup_shift_error_sup p q E k hp hE hbounded hb extracts each positive-sample error from its supremum, then applies varSup_shift_error. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. C1 handles permutation symmetry, C2 block variance, C3 product projections, C4 contiguity of bounded averages, C5 compactness and error bounds and C6 block indices. The coordinator assembles shifted necessity and the two marginal implications. The uniform TV and unshifted contiguity inputs remain open.

### 2026-12-29 19:06 UTC — Realize marginal TV as an expectation of a bounded block test

Part B, VarSup/BlockWitness. varSup_block_witness hf ha hN hS t hprob hk hm hle gives a measurable test bounded by one with product second moment at most 1/m and absolute particle expectation equal to the marginal TV distance. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. C1 handles permutation symmetry, C2 block variance, C3 product projections, C4 contiguity of bounded averages, C5 compactness and error bounds and C6 block indices. The coordinator assembles shifted necessity and the two marginal implications. The uniform TV and unshifted contiguity inputs remain open.

### 2026-12-29 19:06 UTC — Conclude convergence from eventually available marginal witnesses

Part B, VarSup/BlockConclude. varSup_block_conclude P Q hcont m hm d h uses arbitrary test values at finitely many missing indices. Its only distributional assumption is one-sided contiguity. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. C1 handles permutation symmetry, C2 block variance, C3 product projections, C4 contiguity of bounded averages, C5 compactness and error bounds and C6 block indices. The coordinator assembles shifted necessity and the two marginal implications. The uniform TV and unshifted contiguity inputs remain open.

### 2026-12-29 19:09 UTC — Derive sublinear marginal convergence from one-sided contiguity

Part B, VarSup/BlockSuffices. Under the explicit full-law event hypothesis, disjoint-block averages yield the sufficiency implication for arbitrary time sequences in [0,T], including empty marginals. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. C1 handles permutation symmetry, C2 block variance, C3 product projections, C4 contiguity of bounded averages, C5 compactness and error bounds and C6 block indices. The coordinator assembles shifted necessity and the two marginal implications. The uniform TV and unshifted contiguity inputs remain open.

### 2026-12-29 19:09 UTC — Transport base and strong profiles to shifted time intervals

Part B, VarSup/ShiftProfile. The translated PDE uses the identity derivative. Vlasov mass preservation at s gives the required normalization at the shifted origin. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. C1 handles permutation symmetry, C2 block variance, C3 product projections, C4 contiguity of bounded averages, C5 compactness and error bounds and C6 block indices. The coordinator assembles shifted necessity and the two marginal implications. The uniform TV and unshifted contiguity inputs remain open.

### 2026-12-29 19:10 UTC — Deduce fixed shifted necessity from the unshifted dichotomy

Part B, VarSup/ShiftFixed. The explicit premise is theorem_main_dichotomy. The reduction at t-s uses the translated base and strong profiles. Neither the premise nor the shifted statement is claimed unconditionally. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. C1 handles permutation symmetry, C2 block variance, C3 product projections, C4 contiguity of bounded averages, C5 compactness and error bounds and C6 block indices. The coordinator assembles shifted necessity and the two marginal implications. The uniform TV and unshifted contiguity inputs remain open.

### 2026-12-29 19:11 UTC — Exclude positive limiting fractions at fixed time

Part B, VarSup/BlockNecessary. The explicit premise is convergence of the Gaussian comparison distances on nonempty subsequences. The proof uses constant endpoints and the unconditional strict-loss estimate. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. C1 handles permutation symmetry, C2 block variance, C3 product projections, C4 contiguity of bounded averages, C5 compactness and error bounds and C6 block indices. The coordinator assembles shifted necessity and the two marginal implications. The uniform TV and unshifted contiguity inputs remain open.

### 2026-12-29 19:12 UTC — Prove joint independence for orthonormal isonormal coordinates

Part B, VarSup/LaplaceIndep. The finite laws are jointly Gaussian. Pairwise zero covariances then give joint independence on the full index set. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. C1 handles the scalar Gaussian integral, C2 independence of orthonormal coordinates, C3 shifted profiles, C4 bounded test convergence, C5 spectral summability and C6 likelihood estimates. The coordinator assembles the dichotomy in isolation and checks the probabilistic implications. Main TV, shifted TV and process convergence remain open.

### 2026-12-29 19:12 UTC — Evaluate the one-dimensional centred Gaussian Laplace transform

Part B, VarSup/LaplaceScalar. For every a > -1 the exponential of -a(X²-1)/2 is integrable with mean exp((a-log(1+a))/2). Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. C1 handles the scalar Gaussian integral, C2 independence of orthonormal coordinates, C3 shifted profiles, C4 bounded test convergence, C5 spectral summability and C6 likelihood estimates. The coordinator assembles the dichotomy in isolation and checks the probabilistic implications. Main TV, shifted TV and process convergence remain open.

### 2026-12-29 19:12 UTC — Find a common exponent above one for spectral truncations

Part B, VarSup/LaplaceExponent. The negative spectral edge stays strictly above -1 after a single rescaling by p > 1. The resulting logarithmic series remains summable by quadratic domination. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. C1 handles the scalar Gaussian integral, C2 independence of orthonormal coordinates, C3 shifted profiles, C4 bounded test convergence, C5 spectral summability and C6 likelihood estimates. The coordinator assembles the dichotomy in isolation and checks the probabilistic implications. Main TV, shifted TV and process convergence remain open.

### 2026-12-29 19:14 UTC — Compute the Laplace transform of every finite spectral sum

Part B, VarSup/LaplaceFinite. Independence and the scalar Gaussian transform give integrability and an exact product formula for every admissible exponent p. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. C1 handles the scalar Gaussian integral, C2 independence of orthonormal coordinates, C3 shifted profiles, C4 bounded test convergence, C5 spectral summability and C6 likelihood estimates. The coordinator assembles the dichotomy in isolation and checks the probabilistic implications. Main TV, shifted TV and process convergence remain open.

### 2026-12-29 19:14 UTC — Identify the transported likelihood-weighted initial measure

Part B, VarSup/LikelihoodLaw. Positivity gives the exact reciprocal density ratio. Global volume preservation transports the reweighted initial measure to the product law for any profile time. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. C1 handles the scalar Gaussian integral, C2 independence of orthonormal coordinates, C3 shifted profiles, C4 bounded test convergence, C5 spectral summability and C6 likelihood estimates. The coordinator assembles the dichotomy in isolation and checks the probabilistic implications. Main TV, shifted TV and process convergence remain open.

### 2026-12-29 19:14 UTC — Pass bounded likelihood tests through moving evaluation times

Part B, VarSup/LikelihoodTests. Pairing path laws with the deterministic Dirac times proves weak convergence of the evaluations on arbitrary varying sample spaces. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. C1 handles the scalar Gaussian integral, C2 independence of orthonormal coordinates, C3 shifted profiles, C4 bounded test convergence, C5 spectral summability and C6 likelihood estimates. The coordinator assembles the dichotomy in isolation and checks the probabilistic implications. Main TV, shifted TV and process convergence remain open.

### 2026-12-29 19:15 UTC — Derive two event bounds from a normalized likelihood

Part B, VarSup/LikelihoodIneq. Truncating the density at K in one direction and K times the density at one in the other isolates the bounded continuous tests needed for contiguity. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. C1 handles the scalar Gaussian integral, C2 independence of orthonormal coordinates, C3 shifted profiles, C4 bounded test convergence, C5 spectral summability and C6 likelihood estimates. The coordinator assembles the dichotomy in isolation and checks the probabilistic implications. Main TV, shifted TV and process convergence remain open.

### 2026-12-29 19:16 UTC — Preserve exponential means through bounded truncations

Part B, VarSup/LaplaceTail. An exponential moment at any p > 1 bounds the omitted expectation above exp(t) by C exp((1-p)t). Thus convergence for all bounded cuts and convergence of the means to one give arbitrarily large truncated means up to one. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. C1 handles the scalar Gaussian integral, C2 independence of orthonormal coordinates, C3 shifted profiles, C4 bounded test convergence, C5 spectral summability and C6 likelihood estimates. The coordinator assembles the dichotomy in isolation and checks the probabilistic implications. Main TV, shifted TV and process convergence remain open.

### 2026-12-29 19:16 UTC — Record independent replay of four conditional marginal and shift results

Independent audit of 30 Shift and Block modules, 43 public support results, standard axioms only. Four conditional proofs passed in an isolated copy of the entire TheoremMain module. An independent second replay confirmed the four frozen signatures verbatim and the exact statements of the open inputs. Printed axioms for each explicit-hypothesis version were propext, Classical.choice and Quot.sound only. The production versions still inherit sorryAx from their open inputs. No new unconditional node claimed. No changes to the chief’s files.

* theorem_main_dichotomy follows from theorem_main_tv (necessity by compactness and strict loss) and theorem_main_contiguity (sufficiency by block averages). The isolated replay moved the latter declaration before the dichotomy for scope.
* remark_timeShift_contiguity uses `exact ProofsB.varSup_shift_contiguity @theorem_main_contiguity hα1 hαmax hbase hstrong S _hS s t hs ht hst A hA`.
* remark_timeShift_necessity uses `exact ProofsB.varSup_shift_fixed @theorem_main_dichotomy hα1 hαmax hbase hstrong S _hS hs ht hst k hk`.
* remark_timeShift_necessity_uniform follows from remark_timeShift_tv alone. The compactness argument excludes a positive limit for k/N using a nonidentity covariance on every positive interval. The wrappers for this and the dichotomy need the error and Gaussian definitions currently in TheoremMain and Covariance.

C1–C2 Gaussian likelihood, C3 and C6 particle-law change of measure, C4 moving-time weak convergence, C5 spectral approximation. Coordinator combines these to reduce main contiguity to the process inputs.

### 2026-12-29 19:16 UTC — Pass finite chaos truncations to every bounded likelihood test

Part B, VarSup/LaplaceSequence. A single sequence approximates the trace-log sum and the second chaos together. Convergence in distribution then controls every bounded continuous exponential cut. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. C1 handles the scalar Gaussian integral, C2 independence of orthonormal coordinates, C3 shifted profiles, C4 bounded test convergence, C5 spectral summability and C6 likelihood estimates. The coordinator assembles the dichotomy in isolation and checks the probabilistic implications. Main TV, shifted TV and process convergence remain open.

### 2026-12-29 19:17 UTC — Bound product and interacting probabilities through bounded tests

Part B, VarSup/LikelihoodParticle. Pullback of the event under the flow and normalization of the weighted law give both probability inequalities at every profile time. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. C1 handles the scalar Gaussian integral, C2 independence of orthonormal coordinates, C3 shifted profiles, C4 bounded test convergence, C5 spectral summability and C6 likelihood estimates. The coordinator assembles the dichotomy in isolation and checks the probabilistic implications. Main TV, shifted TV and process convergence remain open.

### 2026-12-29 19:18 UTC — Deduce event convergence from moving-time bounded tests

Part B, VarSup/LikelihoodCompact. Compactness allows the choice of a single cutoff at any subsequential limiting time, with no uniform rate of path convergence required. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. C1 handles the scalar Gaussian integral, C2 independence of orthonormal coordinates, C3 shifted profiles, C4 bounded test convergence, C5 spectral summability and C6 likelihood estimates. The coordinator assembles the dichotomy in isolation and checks the probabilistic implications. Main TV, shifted TV and process convergence remain open.

### 2026-12-29 19:18 UTC — Control the reverse likelihood cutoff by dominated convergence

Part B, VarSup/LikelihoodReverse. For every almost-everywhere measurable finite log-likelihood, the cuts min(K exp(-Y),1) have expectations arbitrarily close to one. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. C1 handles the scalar Gaussian integral, C2 independence of orthonormal coordinates, C3 shifted profiles, C4 bounded test convergence, C5 spectral summability and C6 likelihood estimates. The coordinator assembles the dichotomy in isolation and checks the probabilistic implications. Main TV, shifted TV and process convergence remain open.

### 2026-12-29 19:18 UTC — Recover the untruncated exponential mean from the cuts

Part B, VarSup/LaplaceMean. Increasing bounded cuts yield integrability by monotone convergence, and upper and lower estimates for the cuts give mean one. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. C1 handles the scalar Gaussian integral, C2 independence of orthonormal coordinates, C3 shifted profiles, C4 bounded test convergence, C5 spectral summability and C6 likelihood estimates. The coordinator assembles the dichotomy in isolation and checks the probabilistic implications. Main TV, shifted TV and process convergence remain open.

### 2026-12-29 19:19 UTC — Normalize the full Gaussian quadratic likelihood

Part B, VarSup/LaplaceLimit. Theorem varSup_laplace_normalized proves integrability and exact mean one of exp(-(I₂/2 + m(A))) for every spectral resolution and isonormal field. No particle limit or open process theorem is used. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. C1 handles the scalar Gaussian integral, C2 independence of orthonormal coordinates, C3 shifted profiles, C4 bounded test convergence, C5 spectral summability and C6 likelihood estimates. The coordinator assembles the dichotomy in isolation and checks the probabilistic implications. Main TV, shifted TV and process convergence remain open.

### 2026-12-29 19:20 UTC — Transfer null events in both directions along moving times

Part B, VarSup/LikelihoodConclude. The two bounded tests and compact subsequences give mutual contiguity from weak path convergence and a one-time lower bound on the truncated means. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. C1 handles the scalar Gaussian integral, C2 independence of orthonormal coordinates, C3 shifted profiles, C4 bounded test convergence, C5 spectral summability and C6 likelihood estimates. The coordinator assembles the dichotomy in isolation and checks the probabilistic implications. Main TV, shifted TV and process convergence remain open.

### 2026-12-29 19:21 UTC — Derive mutual contiguity from empty-test likelihood-path convergence

Part B, VarSup/LikelihoodContiguity. The reduction needs only weak convergence of the log-likelihood paths with the indicated Gaussian evaluations and the on-trajectory identity off collisions. The full theorem_process and continuous limit model remain open. No additional integrability input is required. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. C1 handles the scalar Gaussian integral, C2 independence of orthonormal coordinates, C3 shifted profiles, C4 bounded test convergence, C5 spectral summability and C6 likelihood estimates. The coordinator assembles the dichotomy in isolation and checks the probabilistic implications. Main TV, shifted TV and process convergence remain open.

### 2026-12-29 19:24 UTC — Control projected total variation by a signed density approximation

Part B, VarSup/ProjectionExcess. The variational estimate is valid even for signed unnormalized approximations, provided the set-integral error is uniformly bounded. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. C1–C2 handle multivariate product limits and scaling, C3 the retained and discarded blocks, C4 continuity of the projected tests, C5 the density comparison and C6 the variational TV estimates. The coordinator handles likelihood approximation and the passage to the Gaussian model. The main, shifted TV and process inputs remain open.

### 2026-12-29 19:25 UTC — Prove weak continuity of the projected finite-dimensional excess

Part B, VarSup/ProjectionContinuous. The discarded-block integral and its averaged positive excess are jointly continuous under weak convergence. Pairing Dirac laws with the weakly converging factors allows both laws to vary. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. C1–C2 handle multivariate product limits and scaling, C3 the retained and discarded blocks, C4 continuity of the projected tests, C5 the density comparison and C6 the variational TV estimates. The coordinator handles likelihood approximation and the passage to the Gaussian model. The main, shifted TV and process inputs remain open.

### 2026-12-29 19:26 UTC — Project a cylindrical weight through an independent remainder

Part B, VarSup/ProjectionPair. The identity uses the joint pushforward under the reference law, so the same test applies to partial particle sums and to Gaussian projections. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. C1–C2 handle multivariate product limits and scaling, C3 the retained and discarded blocks, C4 continuity of the projected tests, C5 the density comparison and C6 the variational TV estimates. The coordinator handles likelihood approximation and the passage to the Gaussian model. The main, shifted TV and process inputs remain open.

### 2026-12-29 19:26 UTC — Pass to the Gaussian scale for arbitrary retained counts

Part B, VarSup/FractionScale. Weak convergence of the rescaled sample laws includes bounded subsequences of counts, which necessarily have limiting fraction zero. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. C1–C2 handle multivariate product limits and scaling, C3 the retained and discarded blocks, C4 continuity of the projected tests, C5 the density comparison and C6 the variational TV estimates. The coordinator handles likelihood approximation and the passage to the Gaussian model. The main, shifted TV and process inputs remain open.

### 2026-12-29 19:27 UTC — Control projected event errors by the full likelihood overlap

Part B, VarSup/ProjectionRatio. A signed integrable reference test has event error bounded by one plus its expectation minus twice the likelihood overlap. This leaves only bounded continuous tests for nonnegative bounded weights. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. C1–C2 handle multivariate product limits and scaling, C3 the retained and discarded blocks, C4 continuity of the projected tests, C5 the density comparison and C6 the variational TV estimates. The coordinator handles likelihood approximation and the passage to the Gaussian model. The main, shifted TV and process inputs remain open.

### 2026-12-29 19:27 UTC — Prove the vector central limit theorem for finite configuration laws

Part B, VarSup/FractionCLT. The infinite iid central limit theorem transfers to the literal N-fold product by the measure-preserving finite prefix. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. C1–C2 handle multivariate product limits and scaling, C3 the retained and discarded blocks, C4 continuity of the projected tests, C5 the density comparison and C6 the variational TV estimates. The coordinator handles likelihood approximation and the passage to the Gaussian model. The main, shifted TV and process inputs remain open.

### 2026-12-29 19:27 UTC — Audit likelihood contiguity conditional on the process results

The fifth conditional reduction, theorem_main_contiguity, passed independent whole-file and explicit-premise replay. It instantiates theorem_process and exists_continuousLimitModel with an empty test family. Its support result is `ProofsB.varSup_likelihood_contiguity hbase ha S _hS D W res X Y hx hy h t ht A hA`, where h is the weak likelihood-path limit and hx, hy identify the evaluations. There is no dependence on the empirical residual. The model result from the separate Team B snapshot was not used here. The theorem_process input is open.

The 17 Laplace and Likelihood results in 16 modules independently passed the standard-axiom check, as did all five explicit-premise proof terms. The full scratch replay preserves all five frozen signatures and leaves only the direct TV comparisons as placeholders in TheoremMain. Production versions of the five conditional results still inherit sorryAx from open inputs. No edits to frozen modules. C1–C6 now address the projection step of the TV comparison (TeX 677–731).

### 2026-12-29 19:29 UTC — Transport the finite product law through backward characteristics

Part B, VarSup/FractionTransport. Every partial sum of a measurable vector observable has the fixed initial product distribution after pullback, even along varying observation times. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. C1–C2 handle multivariate product limits and scaling, C3 the retained and discarded blocks, C4 continuity of the projected tests, C5 the density comparison and C6 the variational TV estimates. The coordinator handles likelihood approximation and the passage to the Gaussian model. The main, shifted TV and process inputs remain open.

### 2026-12-29 19:29 UTC — Prove the partial-sample central limit theorem at the full scale

Part B, VarSup/FractionPartial. The scaled empirical sum converges to the square-root-fraction multiple of the target Gaussian for all limiting fractions, including zero. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. C1–C2 handle multivariate product limits and scaling, C3 the retained and discarded blocks, C4 continuity of the projected tests, C5 the density comparison and C6 the variational TV estimates. The coordinator handles likelihood approximation and the passage to the Gaussian model. The main, shifted TV and process inputs remain open.

### 2026-12-29 19:29 UTC — Split product configurations into two independent blocks

Part B, VarSup/FractionSplit. The split preserves the product probability and decomposes every additive observable, including at the endpoints k=0 and k=N. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. C1–C2 handle multivariate product limits and scaling, C3 the retained and discarded blocks, C4 continuity of the projected tests, C5 the density comparison and C6 the variational TV estimates. The coordinator handles likelihood approximation and the passage to the Gaussian model. The main, shifted TV and process inputs remain open.

### 2026-12-29 19:29 UTC — Prove the projected total-variation comparison for a common bounded test

Part B, VarSup/ProjectionBound. The measured data can live in any measurable space. The conditional average over an independent reference remainder determines the projected positive excess, up to the full likelihood overlap error. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. C1–C2 handle multivariate product limits and scaling, C3 the retained and discarded blocks, C4 continuity of the projected tests, C5 the density comparison and C6 the variational TV estimates. The coordinator handles likelihood approximation and the passage to the Gaussian model. The main, shifted TV and process inputs remain open.

### 2026-12-29 19:30 UTC — Identify the retained configuration and independent discarded observation

Part B, VarSup/FractionPair. The product identity is stable under measure-preserving precomposition, including transport under the reweighted particle law. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. C1–C2 handle multivariate product limits and scaling, C3 the retained and discarded blocks, C4 continuity of the projected tests, C5 the density comparison and C6 the variational TV estimates. The coordinator handles likelihood approximation and the passage to the Gaussian model. The main, shifted TV and process inputs remain open.

### 2026-12-29 19:31 UTC — Pass bounded tests through the full empirical Gaussian limit

Part B, VarSup/FractionFull. Backward characteristic transport handles varying evaluation times under the reference product laws, with all moment hypotheses at time zero. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. C1–C2 handle multivariate product limits and scaling, C3 the retained and discarded blocks, C4 continuity of the projected tests, C5 the density comparison and C6 the variational TV estimates. The coordinator handles likelihood approximation and the passage to the Gaussian model. The main, shifted TV and process inputs remain open.

### 2026-12-29 19:31 UTC — Match the projected block limits for both models

Part B, VarSup/FractionLimit. With k/N tending to p, the positive excess of the empirical two-block test and of the varying Gaussian version converge to the same value. Both endpoints are included. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. C1–C2 handle multivariate product limits and scaling, C3 the retained and discarded blocks, C4 continuity of the projected tests, C5 the density comparison and C6 the variational TV estimates. The coordinator handles likelihood approximation and the passage to the Gaussian model. The main, shifted TV and process inputs remain open.

### 2026-12-29 19:31 UTC — Write the shifted overlap using two endpoint densities

Part B, VarSup/ProjectionBridge. Two positive densities on a common space give a reference change by their quotient. The overlap then uses both likelihoods without division. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. C1–C2 handle multivariate product limits and scaling, C3 the retained and discarded blocks, C4 continuity of the projected tests, C5 the density comparison and C6 the variational TV estimates. The coordinator handles likelihood approximation and the passage to the Gaussian model. The main, shifted TV and process inputs remain open.

### 2026-12-29 19:31 UTC — Give the common projected TV estimate for two endpoint densities

Part B, VarSup/ProjectionTwo. Under the target reference law the retained observation and the discarded term are independent. The same overlap inequality treats varying initial and final times. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. C1–C2 handle multivariate product limits and scaling, C3 the retained and discarded blocks, C4 continuity of the projected tests, C5 the density comparison and C6 the variational TV estimates. The coordinator handles likelihood approximation and the passage to the Gaussian model. The main, shifted TV and process inputs remain open.

### 2026-12-29 19:32 UTC — Pass bounded two-time process tests to the limit

Part B, VarSup/ProjectionMoving. Both likelihood evaluations and the final empirical vector can be tested jointly at varying deterministic endpoints, with heterogeneous sample spaces. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. C1–C2 handle multivariate product limits and scaling, C3 the retained and discarded blocks, C4 continuity of the projected tests, C5 the density comparison and C6 the variational TV estimates. The coordinator handles likelihood approximation and the passage to the Gaussian model. The main, shifted TV and process inputs remain open.

### 2026-12-29 19:33 UTC — Identify the shifted marginal under the starting-time density

Part B, VarSup/ProjectionFlow. Flow composition away from collisions gives the exact shifted law. The Vlasov frame supplies normalization of the weighted measure. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. C1–C2 handle multivariate product limits and scaling, C3 the retained and discarded blocks, C4 continuity of the projected tests, C5 the density comparison and C6 the variational TV estimates. The coordinator handles likelihood approximation and the passage to the Gaussian model. The main, shifted TV and process inputs remain open.

### 2026-12-29 19:33 UTC — Control the likelihood overlap by bounded cuts

Part B, VarSup/ProjectionCut. Positive cuts approach any integrable nonnegative variable in first moment. A measurable second argument suffices for the overlap lower bound. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. C1–C2 handle multivariate product limits and scaling, C3 the retained and discarded blocks, C4 continuity of the projected tests, C5 the density comparison and C6 the variational TV estimates. The coordinator handles likelihood approximation and the passage to the Gaussian model. The main, shifted TV and process inputs remain open.

### 2026-12-29 19:34 UTC — Pass bounded one- and two-time likelihood overlaps to the limit

Part B, VarSup/ProjectionTest. Nonnegative bounded continuous tests give continuous bounded cuts for the one-time tilted law and for the two-time density overlap. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. C1–C2 handle multivariate product limits and scaling, C3 the retained and discarded blocks, C4 continuity of the projected tests, C5 the density comparison and C6 the variational TV estimates. The coordinator handles likelihood approximation and the passage to the Gaussian model. The main, shifted TV and process inputs remain open.

### 2026-12-29 19:34 UTC — Approximate every centred coordinate by bounded smooth tests

Part B, VarSup/CylinderDense. Subtracting the mean from a compactly supported approximation preserves bounded first derivatives. The probability-space L² estimate controls the cost of centring. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. C1–C2 handle multivariate product limits and scaling, C3 the retained and discarded blocks, C4 continuity of the projected tests, C5 the density comparison and C6 the variational TV estimates. The coordinator handles likelihood approximation and the passage to the Gaussian model. The main, shifted TV and process inputs remain open.

### 2026-12-29 19:35 UTC — Estimate shifted marginal TV by two independent initial-law blocks

Part B, VarSup/ProjectionParticle. The estimate uses arbitrary measurable vector observations, all k from zero to N, and any two process endpoints. Flow transport and splitting remove all time dependence from the three reference expectations. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. C1–C2 handle multivariate product limits and scaling, C3 the retained and discarded blocks, C4 continuity of the projected tests, C5 the density comparison and C6 the variational TV estimates. The coordinator handles likelihood approximation and the passage to the Gaussian model. The main, shifted TV and process inputs remain open.

### 2026-12-29 19:36 UTC — Specify the constant-test part of joint convergence

Part B, VarSup/CylinderData. The auxiliary experiment records only given data. Joint is the explicit process-convergence predicate used below. No limit is assumed in the data themselves. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. C1 handles the test-vector moments, C2 isonormal laws, C3 the process interface, C4 joint convergence of bounded tests, C5 normalization and C6 density of the observation family. The coordinator works on the Gaussian likelihood identification. Process convergence is still open.

### 2026-12-29 19:37 UTC — Compute the vector test moments and covariance

Part B, VarSup/CylinderMoments. The smooth centred test family has finite second moments and covariance given by the Gram matrix of its L² classes. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. C1 handles the test-vector moments, C2 isonormal laws, C3 the process interface, C4 joint convergence of bounded tests, C5 normalization and C6 density of the observation family. The coordinator works on the Gaussian likelihood identification. Process convergence is still open.

### 2026-12-29 19:37 UTC — Normalize the endpoint Gaussian change of measure

Part B, VarSup/CylinderTilt. The endpoint density is integrable, the tilted law is a probability and all bounded continuous statistics satisfy the density identity. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. C1 handles the test-vector moments, C2 isonormal laws, C3 the process interface, C4 joint convergence of bounded tests, C5 normalization and C6 density of the observation family. The coordinator works on the Gaussian likelihood identification. Process convergence is still open.

### 2026-12-29 19:38 UTC — Identify the limiting law by one-sided bounded tests

Part B, VarSup/CylinderOrder. Both signs follow by subtracting from a constant and using equal mass. Positive cuts suffice to prove the one-sided bound. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. C1 handles the test-vector moments, C2 isonormal laws, C3 the process interface, C4 joint convergence of bounded tests, C5 normalization and C6 density of the observation family. The coordinator works on the Gaussian likelihood identification. Process convergence is still open.

### 2026-12-29 19:38 UTC — Convert static smooth tests to frozen process tests

Part B, VarSup/CylinderProcess. Time derivatives vanish, the field evaluation is definitional, and the empirical sums agree at every sample size including zero. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. C1 handles the test-vector moments, C2 isonormal laws, C3 the process interface, C4 joint convergence of bounded tests, C5 normalization and C6 density of the observation family. The coordinator works on the Gaussian likelihood identification. Process convergence is still open.

### 2026-12-29 19:39 UTC — Pass clipped endpoint overlaps through the weak path limit

Part B, VarSup/CylinderOverlap. Assuming the explicit Joint predicate, the clipped overlaps for any fixed smooth vector converge along simultaneous time and sample-size sequences. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. C1 handles the test-vector moments, C2 isonormal laws, C3 the process interface, C4 joint convergence of bounded tests, C5 normalization and C6 density of the observation family. The coordinator works on the Gaussian likelihood identification. Process convergence is still open.

### 2026-12-29 19:39 UTC — Bound clipped particle weights by the reference product expectation

Part B, VarSup/CylinderParticle. The exact density and transport identities give an upper bound for every bounded test and every cutoff. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. C1 handles the test-vector moments, C2 isonormal laws, C3 the process interface, C4 joint convergence of bounded tests, C5 normalization and C6 density of the observation family. The coordinator works on the Gaussian likelihood identification. Process convergence is still open.

### 2026-12-29 19:40 UTC — Pass isonormal coordinates to limits in probability

Part B, VarSup/CylinderContinuity. Continuity in the Hilbert norm gives convergence in measure and a strictly increasing subsequence converging almost everywhere. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. C1 handles the test-vector moments, C2 isonormal laws, C3 the process interface, C4 joint convergence of bounded tests, C5 normalization and C6 density of the observation family. The coordinator works on the Gaussian likelihood identification. Process convergence is still open.

### 2026-12-29 19:41 UTC — Identify the tilted Gaussian field on smooth centred tests

Part B, VarSup/CylinderSmooth. Under Joint, the exact clipped likelihood bound and product central limit theorem give one-sided domination of the tilted smooth field by the Gaussian law. Normalization yields equality of the measures. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. C1 handles the test-vector moments, C2 isonormal laws, C3 the process interface, C4 joint convergence of bounded tests, C5 normalization and C6 density of the observation family. The coordinator works on the Gaussian likelihood identification. Process convergence is still open.

### 2026-12-29 19:42 UTC — Prove almost-sure linearity of isonormal coordinates

Part B, VarSup/GaussianLinear. Finite linear combinations follow from the L² isometry of the coordinate classes. The identities are almost sure for each specified pair or finite family. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. C1 handles the test-vector moments, C2 isonormal laws, C3 the process interface, C4 joint convergence of bounded tests, C5 normalization and C6 density of the observation family. The coordinator works on the Gaussian likelihood identification. Process convergence is still open.

### 2026-12-29 19:43 UTC — Extend finite Gaussian identities to limits of the test directions

Part B, VarSup/CylinderExtend. On the common probability space, almost-sure subsequences of the isonormal coordinates remain valid under the absolutely continuous tilted law. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. C1 handles the test-vector moments, C2 isonormal laws, C3 the process interface, C4 joint convergence of bounded tests, C5 normalization and C6 density of the observation family. The coordinator works on the Gaussian likelihood identification. Process convergence is still open.

### 2026-12-29 19:43 UTC — Recover the countable Gaussian law from isonormal covariances

Part B, VarSup/GaussianSequence. Finite restrictions are identified by reindexing and characteristic functions. Projective uniqueness gives the whole sequence law. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. C1 handles the test-vector moments, C2 isonormal laws, C3 the process interface, C4 joint convergence of bounded tests, C5 normalization and C6 density of the observation family. The coordinator works on the Gaussian likelihood identification. Process convergence is still open.

### 2026-12-29 19:44 UTC — Combine independent isonormal fields on the Hilbert direct sum

Part B, VarSup/GaussianProduct. Independence factors the characteristic function and the two Gram matrices add under the product inner product. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. C1 handles the test-vector moments, C2 isonormal laws, C3 the process interface, C4 joint convergence of bounded tests, C5 normalization and C6 density of the observation family. The coordinator works on the Gaussian likelihood identification. Process convergence is still open.

### 2026-12-29 19:44 UTC — Recover white noise under the Gaussian endpoint density

Part B, VarSup/CylinderWhite. The conditional law identity now holds on the entire centred Hilbert space. The smooth approximants converge simultaneously in each finite family and absolute continuity preserves the almost-sure limits. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. C1 handles the test-vector moments, C2 isonormal laws, C3 the process interface, C4 joint convergence of bounded tests, C5 normalization and C6 density of the observation family. The coordinator works on the Gaussian likelihood identification. Process convergence is still open.

### 2026-12-29 19:44 UTC — Derive independence of orthogonal Gaussian coordinate families

Part B, VarSup/GaussianOrthogonal. The result applies in particular to the entire countable observed basis and a finite unobserved vector. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. C1 handles the test-vector moments, C2 isonormal laws, C3 the process interface, C4 joint convergence of bounded tests, C5 normalization and C6 density of the observation family. The coordinator works on the Gaussian likelihood identification. Process convergence is still open.

### 2026-12-29 19:45 UTC — Combine approximations by continuous functions of finite observations

Part B, VarSup/CylinderApprox. Concatenating two finite lists of observations proves closure under any continuous binary operation, including addition and subtraction of the endpoint likelihoods. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. C1 handles the test-vector moments, C2 isonormal laws, C3 the process interface, C4 joint convergence of bounded tests, C5 normalization and C6 density of the observation family. The coordinator works on the Gaussian likelihood identification. Process convergence is still open.

### 2026-12-29 19:46 UTC — Close continuous cylinder approximation under almost-sure limits

Part B, VarSup/CylinderDiagonal. Diagonal approximants with summable error probabilities converge almost surely by Borel–Cantelli. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. C1 handles the test-vector moments, C2 isonormal laws, C3 the process interface, C4 joint convergence of bounded tests, C5 normalization and C6 density of the observation family. The coordinator works on the Gaussian likelihood identification. Process convergence is still open.

### 2026-12-29 19:47 UTC — Recover arbitrary observed directions measurably from a countable basis

Part B, VarSup/GaussianRecover. Finite linear combinations admit measurable representatives. The Hilbert space approximation then provides a common observable by an almost-sure subsequence. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. C1 handles the test-vector moments, C2 isonormal laws, C3 the process interface, C4 joint convergence of bounded tests, C5 normalization and C6 density of the observation family. The coordinator works on the Gaussian likelihood identification. Process convergence is still open.

### 2026-12-29 19:47 UTC — Approximate centred isonormal directions by final-time tests

Part B, VarSup/CylinderDirection. The inverse adjoint propagator preserves the centred subspace. Smooth approximation and the isonormal isometry give the requisite almost-sure convergence. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. C1 handles the test-vector moments, C2 isonormal laws, C3 the process interface, C4 joint convergence of bounded tests, C5 normalization and C6 density of the observation family. The coordinator works on the Gaussian likelihood identification. Process convergence is still open.

### 2026-12-29 19:49 UTC — Approximate quadratic Gaussian chaos by finite continuous tests

Part B, VarSup/CylinderChaos. The closure argument for finite spectral sums uses only directions with nonzero eigenvalue. Threshold truncations converge along a subsequence almost surely. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. C1 handles the test-vector moments, C2 isonormal laws, C3 the process interface, C4 joint convergence of bounded tests, C5 normalization and C6 density of the observation family. The coordinator works on the Gaussian likelihood identification. Process convergence is still open.

### 2026-12-29 19:49 UTC — Rotate observed and residual Gaussian directions in the direct sum

Part B, VarSup/GaussianRotation. The two isometries have mutually orthogonal ranges, and their weighted sum recovers the first input, including at fractions zero and one. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. C1 handles the test-vector moments, C2 isonormal laws, C3 the process interface, C4 joint convergence of bounded tests, C5 normalization and C6 density of the observation family. The coordinator works on the Gaussian likelihood identification. Process convergence is still open.

### 2026-12-29 19:49 UTC — Centre all contributing directions of the spectral expansion

Part B, VarSup/CylinderEigen. Conservation of the average forces each nonzero eigenvalue direction to have zero average. Hence its coordinate is approximable by smooth tests at any other endpoint. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. C1 handles the test-vector moments, C2 isonormal laws, C3 the process interface, C4 joint convergence of bounded tests, C5 normalization and C6 density of the observation family. The coordinator works on the Gaussian likelihood identification. Process convergence is still open.

### 2026-12-29 19:50 UTC — Recover a finite scaled Gaussian vector from observed coordinates

Part B, VarSup/GaussianVector. The measurable reconstruction agrees almost surely, and its target law is the exact scaled multivariate Gaussian associated with the Gram matrix. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. C1 handles the test-vector moments, C2 isonormal laws, C3 the process interface, C4 joint convergence of bounded tests, C5 normalization and C6 density of the observation family. The coordinator works on the Gaussian likelihood identification. Process convergence is still open.

### 2026-12-29 19:50 UTC — Approximate the two-endpoint density ratio at the terminal time

Part B, VarSup/CylinderRatio. Every quadratic log-likelihood is approximable by continuous functions of smooth terminal observations. The exponentiated log-ratio is integrable under the terminal Gaussian tilt. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. C1 handles the test-vector moments, C2 isonormal laws, C3 the process interface, C4 joint convergence of bounded tests, C5 normalization and C6 density of the observation family. The coordinator works on the Gaussian likelihood identification. Process convergence is still open.

### 2026-12-29 19:50 UTC — Approximate exponential likelihoods in first moment by bounded cylinders

Part B, VarSup/CylinderDensity. A positive cutoff and dominated convergence give an arbitrarily accurate bounded nonnegative continuous cylinder with no extra moment assumption. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. C1 handles the test-vector moments, C2 isonormal laws, C3 the process interface, C4 joint convergence of bounded tests, C5 normalization and C6 density of the observation family. The coordinator works on the Gaussian likelihood identification. Process convergence is still open.

### 2026-12-29 19:53 UTC — Identify the joint law of observed and residual Gaussian coordinates

Part B, VarSup/GaussianRotationPair. The second component uses the complementary fraction and is independent of the observed countable sequence. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. C1 handles Gaussian decomposition, C2 numerical bounds, C3 particle projection, C4 moving endpoints, C5 product densities and C6 the common approximation. The coordinator works on the Gaussian projection. Process convergence remains an explicit input.

### 2026-12-29 19:53 UTC — Compute the approximation error by the two endpoint masses and overlap

Part B, VarSup/CylinderError. Assumes joint convergence in the explicit P.Joint hypothesis. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. C1 handles Gaussian decomposition, C2 numerical bounds, C3 particle projection, C4 moving endpoints, C5 product densities and C6 the common approximation. The coordinator works on the Gaussian projection. Process convergence remains an explicit input.

### 2026-12-29 19:53 UTC — Split the Gaussian field into measurable observed and independent residual parts

Part B, VarSup/GaussianSplit. The formula includes fractions zero and one. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. C1 handles Gaussian decomposition, C2 numerical bounds, C3 particle projection, C4 moving endpoints, C5 product densities and C6 the common approximation. The coordinator works on the Gaussian projection. Process convergence remains an explicit input.

### 2026-12-29 19:53 UTC — Choose one bounded cylinder and cutoff for the limiting pair

Part B, VarSup/CylinderChoose. The error can be made arbitrarily small under the explicit joint path assumption P.Joint. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. C1 handles Gaussian decomposition, C2 numerical bounds, C3 particle projection, C4 moving endpoints, C5 product densities and C6 the common approximation. The coordinator works on the Gaussian projection. Process convergence remains an explicit input.

### 2026-12-29 19:54 UTC — Pass clipped Gaussian overlaps to the limit at moving endpoints

Part B, VarSup/CylinderMovingLimit. Uses the path representation from P.Joint. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. C1 handles Gaussian decomposition, C2 numerical bounds, C3 particle projection, C4 moving endpoints, C5 product densities and C6 the common approximation. The coordinator works on the Gaussian projection. Process convergence remains an explicit input.

### 2026-12-29 19:54 UTC — Reduce the uniform projection limit to convergent sequences

Part B, VarSup/ProjectionComparison. Includes a numerical comparison with a common limiting error. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. C1 handles Gaussian decomposition, C2 numerical bounds, C3 particle projection, C4 moving endpoints, C5 product densities and C6 the common approximation. The coordinator works on the Gaussian projection. Process convergence remains an explicit input.

### 2026-12-29 19:54 UTC — Pull a density through an independent product

Part B, VarSup/ProjectionProd. The auxiliary component has probability mass one. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. C1 handles Gaussian decomposition, C2 numerical bounds, C3 particle projection, C4 moving endpoints, C5 product densities and C6 the common approximation. The coordinator works on the Gaussian projection. Process convergence remains an explicit input.

### 2026-12-29 19:55 UTC — Construct the two-copy isonormal field at each endpoint

Part B, VarSup/GaussianField. The whitened tilted field and independent original noise use P.Joint. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. C1 handles Gaussian decomposition, C2 numerical bounds, C3 particle projection, C4 moving endpoints, C5 product densities and C6 the common approximation. The coordinator works on the Gaussian projection. Process convergence remains an explicit input.

### 2026-12-29 19:55 UTC — Bound the shifted particle projection using a clipped overlap

Part B, VarSup/ProjectionParticleCut. This finite-sample estimate applies without a process limit. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. C1 handles Gaussian decomposition, C2 numerical bounds, C3 particle projection, C4 moving endpoints, C5 product densities and C6 the common approximation. The coordinator works on the Gaussian projection. Process convergence remains an explicit input.

### 2026-12-29 19:56 UTC — Pass the empirical cylinder excess and mass to their Gaussian limits

Part B, VarSup/FractionCylinder. Applies to all varying fractions including both endpoints. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. C1 handles Gaussian decomposition, C2 numerical bounds, C3 particle projection, C4 moving endpoints, C5 product densities and C6 the common approximation. The coordinator works on the Gaussian projection. Process convergence remains an explicit input.

### 2026-12-29 19:56 UTC — Recover the terminal cylinder from the rotated Gaussian coordinates

Part B, VarSup/GaussianEndpoint. The product construction and P.Joint give the joint law at every fraction. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. C1 handles Gaussian decomposition, C2 numerical bounds, C3 particle projection, C4 moving endpoints, C5 product densities and C6 the common approximation. The coordinator works on the Gaussian projection. Process convergence remains an explicit input.

### 2026-12-29 19:58 UTC — Reduce uniform convergence on varying index sets to compact subsequences

Part B, VarSup/ProjectionSup. The real supremum of the empty set is handled explicitly. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. C1 handles Gaussian decomposition, C2 numerical bounds, C3 particle projection, C4 moving endpoints, C5 product densities and C6 the common approximation. The coordinator works on the Gaussian projection. Process convergence remains an explicit input.

### 2026-12-29 19:58 UTC — Compute the terminal observation law under the starting tilt

Part B, VarSup/GaussianShiftLaw. The coordinate covariance is the identity plus the fraction times the shifted covariance defect, assuming P.Joint. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. C1 handles Gaussian decomposition, C2 numerical bounds, C3 particle projection, C4 moving endpoints, C5 product densities and C6 the common approximation. The coordinator works on the Gaussian projection. Process convergence remains an explicit input.

### 2026-12-29 19:59 UTC — Bound Gaussian TV by the same clipped overlap as for particles

Part B, VarSup/ProjectionGaussianCut. For any sampling fraction and both endpoints, assuming P.Joint and the given coordinate laws. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. C1 handles Gaussian decomposition, C2 numerical bounds, C3 particle projection, C4 moving endpoints, C5 product densities and C6 the common approximation. The coordinator works on the Gaussian projection. Process convergence remains an explicit input.

### 2026-12-29 19:59 UTC — Pass to the TV limit for varying sample sizes and both endpoints

Part B, VarSup/ProjectionSequence. A common clipped cylinder bounds both distances. The limiting error is arbitrary. Assumes P.Joint, the compressed covariance maps and their Gaussian laws. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. C1 handles Gaussian decomposition, C2 numerical bounds, C3 particle projection, C4 moving endpoints, C5 product densities and C6 the common approximation. The coordinator works on the Gaussian projection. Process convergence remains an explicit input.

### 2026-12-29 19:59 UTC — Prove the uniform Gaussian approximation from joint convergence

Part B, VarSup/UniformTV. varSup_uniform_tv P h s t k hk B A hA ρ ν hρ hν applies to arbitrary size-dependent index sets and both time parameters. The joint convergence hypothesis and Gaussian coordinate laws are explicit. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. C1 handles Gaussian decomposition, C2 numerical bounds, C3 particle projection, C4 moving endpoints, C5 product densities and C6 the common approximation. The coordinator works on the Gaussian projection. Process convergence remains an explicit input.

### 2026-12-29 20:04 UTC — Prove measurability of the moving terminal supremum

Part B, VarSup/ECWindow. Uses continuous terminal paths and measurable representatives at fixed terminals inside the window. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. C1 handles measurable suprema, C2 the discarded quadratic term, C3 free transport, C4 the kernel pairing, C5 the stopping event, C6 the force term. The coordinator works on a stopped bound requiring measurability only in the profile interval.

### 2026-12-29 20:05 UTC — Isolate decay of the five error terms after stopping

Part B, VarSup/ECRate. Uses the rate calculation of ECGlobalStopped with the exact time factor T and positive threshold. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. C1 handles measurable suprema, C2 the discarded quadratic term, C3 free transport, C4 the kernel pairing, C5 the stopping event, C6 the force term. The coordinator works on a stopped bound requiring measurability only in the profile interval.

### 2026-12-29 20:05 UTC — Localize the stopped remainder estimate to the profile interval

Part B, VarSup/ECStopped. Adapts ECGlobalStopped to the actual time-restricted integrand. All analytic inputs remain explicit, in particular integral control of backward errors and measurability on the interval. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. C1 handles measurable suprema, C2 the discarded quadratic term, C3 free transport, C4 the kernel pairing, C5 the stopping event, C6 the force term. The coordinator works on a stopped bound requiring measurability only in the profile interval.

### 2026-12-29 20:06 UTC — Record independent conditional verification of the seven main reductions

No frozen files changed. The support ending at `8015d687` suffices for all seven analytic conclusions of Main/TheoremMain conditional on two declarations of Main/TheoremProcess. A scratch replay of the whole consumer with the seven proofs inserted passed. The independent audit checked each frozen signature byte for byte, replayed the full file and proved the seven conclusions together from the exact types of `theorem_process` and `exists_continuousLimitModel` with only propext, Classical.choice and Quot.sound. The current checkout still has both process admissions. The unabstracted staged module inherits sorryAx from these inputs. Team B has a separately checked model proof.

The new estimate is `ProofsB.varSup_uniform_tv P h s t k hk B A hA ρ (gaussianIdentityLaw B) (fun _ _ => gaussianLaw_spec B _ _) (gaussianLaw_spec B _ isCovarianceOperator_id)`. P packages S, the flow proof, D, chosen noise and spectral resolutions. The joint convergence h follows from the first process conclusion on fixed families of smooth centred tests. The shifted application uses the process triangle and the compressed shifted covariance A. For main TV take s = 0 and simplify by sub_zero. Both include k = N and the empty supremum for N = 0. The 62 additional support modules of the TV argument have 96 audited public lemmas with the three standard axioms and default heartbeats.

All six writers and coordinator are working on the exact-Coulomb identity in separate support files. The global measurability hypothesis of ecv_identity_of_path_inputs goes beyond the time interval on which the profile is controlled. The localized stopped estimate requires measurability of the actual time-restricted integrand only.

### 2026-12-29 20:07 UTC — Prove joint continuity of the free transport term

Part B, VarSup/ECFree. The clamped initial time ranges up to the fixed terminal, including both endpoints. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. C1 handles measurable suprema, C2 the discarded quadratic term, C3 free transport, C4 the kernel pairing, C5 the stopping event, C6 the force term. The coordinator works on a stopped bound requiring measurability only in the profile interval.

### 2026-12-29 20:08 UTC — Confirm all 78 Section 7 and 9 results in an independent kernel replay

The supplemental external checker now accepts the combined Section 7 and 9 export. The previous assertion was isolated to the dependencies of propagation, suffix_compare and suffix_inner. The scratch cache had the earlier h² expression in the propagation scale where the source now has τh. I rebuilt RestartDefs, PthPropScale, PthPropEstimate, PthPropApply, PthPropAlong, PthPropagation and PathNodes from current source in a separate directory. The three-target export passed on 56,088 declarations. The 75 original results plus out_tests and hat_tests passed together on 91,372 declarations. Adding path_data_outer passed on 93,484 declarations. The full 78-target run uses the W2 hat_tests scratch integration as before. The Lean axiom scan reports only propext, Classical.choice and Quot.sound. No changes to the frozen nodes, definitions or toolchain. C1–C6 continue the work on the exact-Coulomb identity.

### 2026-12-29 20:08 UTC — Reduce the exact identity to estimates on the profile interval

Part B, VarSup/ECReduction. Uses the existing quadratic path integration and flow modification. Remaining hypotheses are the four E4 estimates, pathwise integrability and localized measurability. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. C1 handles measurable suprema, C2 the discarded quadratic term, C3 free transport, C4 the kernel pairing, C5 the stopping event, C6 the force term. The coordinator works on a stopped bound requiring measurability only in the profile interval.

### 2026-12-29 20:08 UTC — Obtain measurable discarded and continuous truncated quadratic averages

Part B, VarSup/ECQuad. Joint in clamped starting time and configuration at each fixed terminal. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. C1 handles measurable suprema, C2 the discarded quadratic term, C3 free transport, C4 the kernel pairing, C5 the stopping event, C6 the force term. The coordinator works on a stopped bound requiring measurability only in the profile interval.

### 2026-12-29 20:10 UTC — Prove continuity of the truncated kernel pairing in starting time

Part B, VarSup/ECPairing. Uses uniform domination on the clamped time interval. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. C1 handles measurable suprema, C2 the discarded quadratic term, C3 free transport, C4 the kernel pairing, C5 the stopping event, C6 the force term. The coordinator works on a stopped bound requiring measurability only in the profile interval.

### 2026-12-29 20:10 UTC — Control spatial derivatives and the truncated force contribution

Part B, VarSup/ECForce. Joint continuity with the time clamped at the terminal. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. C1 handles measurable suprema, C2 the discarded quadratic term, C3 free transport, C4 the kernel pairing, C5 the stopping event, C6 the force term. The coordinator works on a stopped bound requiring measurability only in the profile interval.

### 2026-12-29 20:11 UTC — Show joint measurability of the likelihood level and one-particle contribution

Part B, VarSup/ECLevel. Uses the modified flow on the collision set and a clamped profile time. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. C1 handles measurable suprema, C2 the discarded quadratic term, C3 free transport, C4 the kernel pairing, C5 the stopping event, C6 the force term. The coordinator works on a stopped bound requiring measurability only in the profile interval.

### 2026-12-29 20:12 UTC — Prove joint measurability of the modified transport derivative

Part B, VarSup/ECTransport. Covers both collision-free and frozen collision configurations. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. C1 handles measurable suprema, C2 the discarded quadratic term, C3 free transport, C4 the kernel pairing, C5 the stopping event, C6 the force term. The coordinator works on a stopped bound requiring measurability only in the profile interval.

### 2026-12-29 20:12 UTC — Prove measurability and integrability of the discarded pairing

Part B, VarSup/ECDiscPair. Composes the physical kernel difference with the forward frame and integrates successively in both phase variables. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. C1 handles measurable suprema, C2 the discarded quadratic term, C3 free transport, C4 the kernel pairing, C5 the stopping event, C6 the force term. The coordinator works on a stopped bound requiring measurability only in the profile interval.

### 2026-12-29 20:13 UTC — Obtain a measurable representative of both quadratic suprema

Part B, VarSup/ECQuadSup. Holds jointly in starting time and configuration for the whole integration window. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. C1 handles measurable suprema, C2 the discarded quadratic term, C3 free transport, C4 the kernel pairing, C5 the stopping event, C6 the force term. The coordinator works on a stopped bound requiring measurability only in the profile interval.

### 2026-12-29 20:13 UTC — Combine the three parts of the discarded backward error

Part B, VarSup/ECDiscarded. Shows joint measurability on all configurations with the modified particle flow. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. C1 handles measurable suprema, C2 the discarded quadratic term, C3 free transport, C4 the kernel pairing, C5 the stopping event, C6 the force term. The coordinator works on a stopped bound requiring measurability only in the profile interval.

### 2026-12-29 20:14 UTC — Control the truncated backward error on fixed-terminal paths

Part B, VarSup/ECTruncated. Combines continuity in starting time and configuration with interval integrability for each collision-free initial state. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. C1 handles measurable suprema, C2 the discarded quadratic term, C3 free transport, C4 the kernel pairing, C5 the stopping event, C6 the force term. The coordinator works on a stopped bound requiring measurability only in the profile interval.

### 2026-12-29 20:15 UTC — Prove interval integrability of all four backward error terms

Part B, VarSup/ECPath. Holds for every positive terminal time and collision-free starting configuration under the modified flow. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. C1 handles measurable suprema, C2 the discarded quadratic term, C3 free transport, C4 the kernel pairing, C5 the stopping event, C6 the force term. The coordinator works on a stopped bound requiring measurability only in the profile interval.

### 2026-12-29 20:15 UTC — Prove joint measurability of the stopped five-term envelope

Part B, VarSup/ECEnvelope. The integrand is extended by zero off the integration interval. No hypothesis on the profile outside the interval is used. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. C1 handles measurable suprema, C2 the discarded quadratic term, C3 free transport, C4 the kernel pairing, C5 the stopping event, C6 the force term. The coordinator works on a stopped bound requiring measurability only in the profile interval.

### 2026-12-29 20:15 UTC — Derive the exact stopped identity from the four quantitative estimates

Part B, VarSup/ECIdentity. The only inputs beyond the frozen data are the truncated increment, discarded non-pairing and two quadratic supremum bounds. The path and localized measurability hypotheses are discharged here. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. C1 handles measurable suprema, C2 the discarded quadratic term, C3 free transport, C4 the kernel pairing, C5 the stopping event, C6 the force term. The coordinator works on a stopped bound requiring measurability only in the profile interval.

### 2026-12-29 20:18 UTC — Separate the Coulomb overlap quantities from the microscopic node

Part B, VarSup/OverlapData. The correction and weight are measurable at all profile times. The transport assumptions spell out definitions in Estimates/Micro without importing it. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. C1 handles the log-density derivative, C2 extraction of rates, C3 the TV bound, C4 time integration, C5 the one-particle term and C6 the change of density. The coordinator assembles the uniform-over-flows argument and measurable versions.

### 2026-12-29 20:18 UTC — Control endpoint differences by integrating the first moment of the derivative

Part B, VarSup/OverlapFTC. Tonelli and the interval fundamental theorem apply on the open time interval with continuous endpoints. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. C1 handles the log-density derivative, C2 extraction of rates, C3 the TV bound, C4 time integration, C5 the one-particle term and C6 the change of density. The coordinator assembles the uniform-over-flows argument and measurable versions.

### 2026-12-29 20:19 UTC — Record verification of the exact Coulomb identity with four quantitative estimates

The frozen statement of `exactCoulomb_identity` is verified without extra hypotheses in the combined tree. No frozen sources were edited on this branch. Team C support ends at `bb087ac9`. Relative to the Team B snapshot `fbe299a6`, import `RieszChaos.ProofsB.VarSup.ECIdentity`, `RieszChaos.ProofsB.M2FourthPair.Closing` and `RieszChaos.ProofsB.E4DiscSup.E4DiscSupMain`. The exact closing term is `ProofsB.varSup_ec_identity D hTpos hT (ProofsB.E4Inc.exactCoulombTruncatedIncrementBound_proved D hTpos hT) (ProofsB.E4Disc.exactCoulombDiscNonPairingBound_proved D hTpos hT) (exactCoulombTruncatedQuadraticSupBound_proved D hTpos hT) (ProofsB.exactCoulombDiscardedQuadraticSupBound_proved D hTpos hT)`.

An independent whole-module replay and audit checked the six signatures against both frozen snapshots. The only axioms were propext, Classical.choice and Quot.sound. Nanoda passed the six together on 61,101 declarations. Team C's reduction takes Team B’s four estimates explicitly. We eliminated the pathwise integrability and localized measurability inputs without imposing regularity outside the integration interval. The combined build also includes Team B’s two soft error proofs.

C1–C6 and the coordinator are now working on the overlap estimate from the microscopic Coulomb input, which is still open.

### 2026-12-29 20:19 UTC — Differentiate the exact Coulomb likelihood for base profiles

Part B, VarSup/OverlapSource. Includes the signed one-particle term and requires only collision-free paths. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. C1 handles the log-density derivative, C2 extraction of rates, C3 the TV bound, C4 time integration, C5 the one-particle term and C6 the change of density. The coordinator assembles the uniform-over-flows argument and measurable versions.

### 2026-12-29 20:19 UTC — Transfer integrals under the particle likelihood tilt

Part B, VarSup/OverlapDensity. Both integrability and the value of the weighted integral pass through the flow. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. C1 handles the log-density derivative, C2 extraction of rates, C3 the TV bound, C4 time integration, C5 the one-particle term and C6 the change of density. The coordinator assembles the uniform-over-flows argument and measurable versions.

### 2026-12-29 20:20 UTC — Bound the one-particle term uniformly on the overlap interval

Part B, VarSup/OverlapSelf. The field and score bounds suffice for this estimate. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. C1 handles the log-density derivative, C2 extraction of rates, C3 the TV bound, C4 time integration, C5 the one-particle term and C6 the change of density. The coordinator assembles the uniform-over-flows argument and measurable versions.

### 2026-12-29 20:21 UTC — Bound transported TV by the first moment of the likelihood difference

Part B, VarSup/OverlapTV. Uses the full-law version of the tilted particle-flow identity. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. C1 handles the log-density derivative, C2 extraction of rates, C3 the TV bound, C4 time integration, C5 the one-particle term and C6 the change of density. The coordinator assembles the uniform-over-flows argument and measurable versions.

### 2026-12-29 20:21 UTC — Estimate the endpoint error and corrected derivative

Part B, VarSup/OverlapError. Uses the uniform bound on the correction and leaves the two product-law norms explicit. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. C1 handles the log-density derivative, C2 extraction of rates, C3 the TV bound, C4 time integration, C5 the one-particle term and C6 the change of density. The coordinator assembles the uniform-over-flows argument and measurable versions.

### 2026-12-29 20:21 UTC — Construct a measurable representative of the path derivative

Part B, VarSup/OverlapVersion. Uses measurable sections, continuous paths on the good set and a limit of measurable difference quotients on the interior. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. C1 handles the log-density derivative, C2 extraction of rates, C3 the TV bound, C4 time integration, C5 the one-particle term and C6 the change of density. The coordinator assembles the uniform-over-flows argument and measurable versions.

### 2026-12-29 20:22 UTC — Obtain a common bound from eventual bounds along all choices

Part B, VarSup/OverlapUniform. Uses approximate maximizers and boundedness at each fixed size. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. C1 handles the log-density derivative, C2 extraction of rates, C3 the TV bound, C4 time integration, C5 the one-particle term and C6 the change of density. The coordinator assembles the uniform-over-flows argument and measurable versions.

### 2026-12-29 20:22 UTC — Differentiate the corrected likelihood along a good trajectory

Part B, VarSup/OverlapPath. No joint measurability of the transport derivative is assumed. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. C1 handles the log-density derivative, C2 extraction of rates, C3 the TV bound, C4 time integration, C5 the one-particle term and C6 the change of density. The coordinator assembles the uniform-over-flows argument and measurable versions.

### 2026-12-29 20:22 UTC — Extract the two microscopic scales and recombine the overlap rate

Part B, VarSup/OverlapRate. The factor uses the exact rational Coulomb exponent. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. C1 handles the log-density derivative, C2 extraction of rates, C3 the TV bound, C4 time integration, C5 the one-particle term and C6 the change of density. The coordinator assembles the uniform-over-flows argument and measurable versions.

### 2026-12-29 20:23 UTC — Integrate the corrected density along collision-free paths

Part B, VarSup/OverlapFlow. Combines the jointly measurable version of the derivative and the Fubini estimate. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. C1 handles the log-density derivative, C2 extraction of rates, C3 the TV bound, C4 time integration, C5 the one-particle term and C6 the change of density. The coordinator assembles the uniform-over-flows argument and measurable versions.

### 2026-12-29 20:24 UTC — Combine the two endpoint errors with the time increment

Part B, VarSup/OverlapSteps. The integrated triangle inequality keeps both endpoint contributions visible. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. C1 handles the log-density derivative, C2 extraction of rates, C3 the TV bound, C4 time integration, C5 the one-particle term and C6 the change of density. The coordinator assembles the uniform-over-flows argument and measurable versions.

### 2026-12-29 20:26 UTC — Uniformize the overlap bound across all flow families

Part B, VarSup/OverlapChoices. The constant is independent of particle number, times and choice of flow. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. C1 handles the log-density derivative, C2 extraction of rates, C3 the TV bound, C4 time integration, C5 the one-particle term and C6 the change of density. The coordinator assembles the uniform-over-flows argument and measurable versions.

### 2026-12-29 20:27 UTC — Bound the full TV error by two correction terms

Part B, VarSup/OverlapBound. The bound uses the product-law integrals of the microscopic correction and its residual with a uniform self-field bound. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. C1 handles the log-density derivative, C2 extraction of rates, C3 the TV bound, C4 time integration, C5 the one-particle term and C6 the change of density. The coordinator assembles the uniform-over-flows argument and measurable versions.

### 2026-12-29 20:27 UTC — Deduce the uniform overlap bound from the Coulomb correction

Part B, VarSup/OverlapConclusion. For N positive apply varSup_overlap hf.toBaseProfile (lemma_micro_coulomb hf). The sole microscopic input remains explicit. The frozen module supplies the zero case. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. C1 handles the log-density derivative, C2 extraction of rates, C3 the TV bound, C4 time integration, C5 the one-particle term and C6 the change of density. The coordinator assembles the uniform-over-flows argument and measurable versions.

### 2026-12-29 20:30 UTC — Define stopped grid approximations and the time modulus

Part B, VarSup/ProcessData. The stopped prefix includes the first hitting time. Grid laws in this criterion are joint, with approximants evaluated without stopping. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. C1 works on the joint CLT, C2 on the finite left grid, C3 on the upper barrier, C4 on empirical moduli, C5 on the spectral approximation and C6 on the path law. The coordinator handles compact localization and removal of the stop.

### 2026-12-29 20:30 UTC — Choose a finite left grid for stopped comparisons

Part B, VarSup/ProcessGrid. Compact sets of limit paths admit one common modulus. The grid always samples the observed prefix from the left. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. C1 works on the joint CLT, C2 on the finite left grid, C3 on the upper barrier, C4 on empirical moduli, C5 on the spectral approximation and C6 on the path law. The coordinator handles compact localization and removal of the stop.

### 2026-12-29 20:31 UTC — Prove the joint CLT for centred square-integrable observations

Part B, VarSup/ProcessCLT. No boundedness or smoothness of the finite vector of coordinates is assumed. The limit uses the supplied isonormal process. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. C1 works on the joint CLT, C2 on the finite left grid, C3 on the upper barrier, C4 on empirical moduli, C5 on the spectral approximation and C6 on the path law. The coordinator handles compact localization and removal of the stop.

### 2026-12-29 20:31 UTC — Record the independently audited overlap reduction

Part B, theorem_overlap (TeX 225–233 and 368–429). Conditional reduction only. Use the 16 VarSup/Overlap modules through 94065bc1. In the consumer import RieszChaos.Estimates.Micro and RieszChaos.ProofsB.VarSup.OverlapConclusion. After intro ε hε take ⟨C,hC,h⟩ from ProofsB.varSup_overlap hf.toBaseProfile (lemma_micro_coulomb hf) ε hε. At positive N the proof term is h N (Nat.pos_of_ne_zero hN) S hS s t hs hst ht with hN : N ≠ 0. At zero rewrite by tvDistPaper_particleLaw_productLaw_zero S hS f s t and overlapError_zero.

The full frozen file compiled in isolation. Independent audit confirmed the exact statement and sole open dependency lemma_micro_coulomb. All 22 support results and the explicit-premise version use only propext, Classical.choice and Quot.sound. Nanoda checked 52,426 declarations for the latter. The actual consumer inherits sorryAx from the open microscopic estimate. No frozen files changed.

Next, for theorem_process C1 handles the joint CLT, C2 the left grid, C3 the barrier argument, C4 empirical moduli, C5 the spectral truncation and C6 weak convergence. The coordinator handles localization and removal of the stop.

### 2026-12-29 20:32 UTC — Exclude the first barrier hit by comparison on its prefix

Part B, VarSup/ProcessBarrier. A common barrier and tolerance suffice for paths near a compact subset of an open set. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. C1 works on the joint CLT, C2 on the finite left grid, C3 on the upper barrier, C4 on empirical moduli, C5 on the spectral approximation and C6 on the path law. The coordinator handles compact localization and removal of the stop.

### 2026-12-29 20:32 UTC — Pass from finite spectral polynomials to the prescribed second chaos

Part B, VarSup/ProcessSpectral. Every contributing eigenvector is centred and the Gaussian truncations converge in measure. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. C1 works on the joint CLT, C2 on the finite left grid, C3 on the upper barrier, C4 on empirical moduli, C5 on the spectral approximation and C6 on the path law. The coordinator handles compact localization and removal of the stop.

### 2026-12-29 20:33 UTC — Compare stopped paths with a compact set on a left grid

Part B, VarSup/ProcessTube. The comparison uses no observations beyond the first hit. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. C1 works on the joint CLT, C2 on the finite left grid, C3 on the upper barrier, C4 on empirical moduli, C5 on the spectral approximation and C6 on the path law. The coordinator handles compact localization and removal of the stop.

### 2026-12-29 20:33 UTC — Pass between weak convergence and eventual open-set bounds

Part B, VarSup/ProcessEvents. The estimate uses outer probability and is valid for different domain spaces along the sequence. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. C1 works on the joint CLT, C2 on the finite left grid, C3 on the upper barrier, C4 on empirical moduli, C5 on the spectral approximation and C6 on the path law. The coordinator handles compact localization and removal of the stop.

### 2026-12-29 20:35 UTC — Control the probability of an open path event before a barrier hit

Part B, VarSup/ProcessLocalize. Transfers mass from a compact set of limit paths through an unstopped joint finite-dimensional approximation and a stopped modulus. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. C1 works on the joint CLT, C2 on the finite left grid, C3 on the upper barrier, C4 on empirical moduli, C5 on the spectral approximation and C6 on the path law. The coordinator handles compact localization and removal of the stop.

### 2026-12-29 20:35 UTC — Obtain one Gaussian limit for the empirical and quadratic coordinates

Part B, VarSup/ProcessJoint. The proof uses a single finite vector for the entire grid and all retained spectral directions. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. C1 works on the joint CLT, C2 on the finite left grid, C3 on the upper barrier, C4 on empirical moduli, C5 on the spectral approximation and C6 on the path law. The coordinator handles compact localization and removal of the stop.

### 2026-12-29 20:35 UTC — Control path increments by normalized partition energies

Part B, VarSup/ProcessMesh. The proof uses arbitrary continuous paths, a left mesh and Cauchy–Schwarz. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. C1 works on the joint CLT, C2 on the finite left grid, C3 on the upper barrier, C4 on empirical moduli, C5 on the spectral approximation and C6 on the path law. The coordinator handles compact localization and removal of the stop.

### 2026-12-29 20:36 UTC — Bound the initial empirical increments of adjoint tests

Part B, VarSup/ProcessMoment. The test classes are centred. Their initial empirical sums satisfy a uniform second moment estimate including n = 0. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. C1 works on the joint CLT, C2 on the finite left grid, C3 on the upper barrier, C4 on empirical moduli, C5 on the spectral approximation and C6 on the path law. The coordinator handles compact localization and removal of the stop.

### 2026-12-29 20:37 UTC — Remove the stopping time and prove joint weak convergence from prefix estimates

Part B, VarSup/ProcessRemove. Under the stated grid approximation and modulus, high barriers have arbitrarily small hitting probabilities for all sufficiently large particle numbers. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. C1 works on the joint CLT, C2 on the finite left grid, C3 on the upper barrier, C4 on empirical moduli, C5 on the spectral approximation and C6 on the path law. The coordinator handles compact localization and removal of the stop.

### 2026-12-29 20:37 UTC — Deduce the time modulus from uniform second moments

Part B, VarSup/ProcessModulus. The square increment estimate gives a probability bound for continuous real paths via partition energies and Markov. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. C1 works on the joint CLT, C2 on the finite left grid, C3 on the upper barrier, C4 on empirical moduli, C5 on the spectral approximation and C6 on the path law. The coordinator handles compact localization and removal of the stop.

### 2026-12-29 20:38 UTC — Specify the stopped scalar and empirical estimates for the joint limit

Part B, VarSup/ProcessCriteria. The pointwise input uses first the sample limit and then the spectral cutoff limit. The empirical residual is transferred using a high barrier. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. C1 works on the joint CLT, C2 on the finite left grid, C3 on the upper barrier, C4 on empirical moduli, C5 on the spectral approximation and C6 on the path law. The coordinator handles compact localization and removal of the stop.

### 2026-12-29 20:39 UTC — Identify the measured particle paths and their adjoint initial values

Part B, VarSup/ProcessSample. Uses the stated zero default on collisions and the identity of the backward characteristics at time zero. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. C1 works on the joint CLT, C2 on the finite left grid, C3 on the upper barrier, C4 on empirical moduli, C5 on the spectral approximation and C6 on the path law. The coordinator handles compact localization and removal of the stop.

### 2026-12-29 20:39 UTC — Approximate the Gaussian path jointly on each fixed time grid

Part B, VarSup/ProcessGridLimit. Finite spectral polynomials approximate the second coordinate using the supplied resolution. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. C1 works on the joint CLT, C2 on the finite left grid, C3 on the upper barrier, C4 on empirical moduli, C5 on the spectral approximation and C6 on the path law. The coordinator handles compact localization and removal of the stop.

### 2026-12-29 20:39 UTC — Control the empirical modulus for all adjoint tests together

Part B, VarSup/ProcessAdjointModulus. This bound is uniform over sample size and permits any continuous representative from the frozen statement. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. C1 works on the joint CLT, C2 on the finite left grid, C3 on the upper barrier, C4 on empirical moduli, C5 on the spectral approximation and C6 on the path law. The coordinator handles compact localization and removal of the stop.

### 2026-12-29 20:40 UTC — Control the particle approximation on a finite stopped grid

Part B, VarSup/ProcessGridSample. Uses only the pointwise stopped likelihood input and the stopped field error. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. C1 handles the grid estimates, C2 the empirical modulus, C3 square-integrable pair kernels, C4 the adjoint coordinates, C5 the finite spectral identity and C6 the missing diagonal. The coordinator assembles the process reductions.

### 2026-12-29 20:41 UTC — Combine the Gaussian grid comparison with empirical path control

Part B, VarSup/ProcessStopped. The joint grid and modulus follow from three stopped estimates. No marginal convergence is substituted for the joint law. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. C1 handles the grid estimates, C2 the empirical modulus, C3 square-integrable pair kernels, C4 the adjoint coordinates, C5 the finite spectral identity and C6 the missing diagonal. The coordinator assembles the process reductions.

### 2026-12-29 20:42 UTC — Control integrable diagonal terms under finite product laws

Part B, VarSup/ProcessLLN. Projects the strong law to the exact initial configuration space. No fourth moment is required. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. C1 handles the grid estimates, C2 the empirical modulus, C3 square-integrable pair kernels, C4 the adjoint coordinates, C5 the finite spectral identity and C6 the missing diagonal. The coordinator assembles the process reductions.

### 2026-12-29 20:42 UTC — Deduce both process conclusions from three stopped estimates

Part B, VarSup/ProcessConclusion. Use varSup_process P hx hy hym he hl hp with stopped field error, log-likelihood modulus and pointwise comparison. These three analytic inputs remain explicit. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. C1 handles the grid estimates, C2 the empirical modulus, C3 square-integrable pair kernels, C4 the adjoint coordinates, C5 the finite spectral identity and C6 the missing diagonal. The coordinator assembles the process reductions.

### 2026-12-29 20:42 UTC — Extend the pair statistic variance bound to unbounded kernels

Part B, VarSup/ProcessPairL2. Requires square integrability and separate centring. The comparison holds without symmetry and includes the empty configuration. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. C1 handles the grid estimates, C2 the empirical modulus, C3 square-integrable pair kernels, C4 the adjoint coordinates, C5 the finite spectral identity and C6 the missing diagonal. The coordinator assembles the process reductions.

### 2026-12-29 20:43 UTC — Define uniform stopped approximation by a regularized pair statistic

Part B, VarSup/ProcessQuadratic. The regularization index precedes the modulus choice. At each fixed index the trajectory is continuous. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. C1 handles the grid estimates, C2 the empirical modulus, C3 square-integrable pair kernels, C4 the adjoint coordinates, C5 the finite spectral identity and C6 the missing diagonal. The coordinator assembles the process reductions.

### 2026-12-29 20:43 UTC — Identify the finite spectral pair statistic and its missing diagonal

Part B, VarSup/ProcessKernel. The difference from the joint polynomial is a centred empirical mean of integrable squared eigenfunctions. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. C1 handles the grid estimates, C2 the empirical modulus, C3 square-integrable pair kernels, C4 the adjoint coordinates, C5 the finite spectral identity and C6 the missing diagonal. The coordinator assembles the process reductions.

### 2026-12-29 20:44 UTC — Control the stopped time modulus by a fixed quadratic regularization

Part B, VarSup/ProcessQuadLog. Only the fixed-index second moment estimate and the uniform approximation up to the stop are used. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. C1 handles the grid estimates, C2 the empirical modulus, C3 square-integrable pair kernels, C4 the adjoint coordinates, C5 the finite spectral identity and C6 the missing diagonal. The coordinator assembles the process reductions.

### 2026-12-29 20:44 UTC — Verify integrability and centring of finite spectral kernels

Part B, VarSup/ProcessKernelL2. No boundedness of eigenvectors is assumed. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. C1 handles the grid estimates, C2 the empirical modulus, C3 square-integrable pair kernels, C4 the adjoint coordinates, C5 the finite spectral identity and C6 the missing diagonal. The coordinator assembles the process reductions.

### 2026-12-29 20:44 UTC — Prove the quadratic increment estimate from kernel bounds

Part B, VarSup/ProcessQuadMoment. Includes a uniform finite-sample comparison to any square-integrable centred kernel with integrable sections. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. C1 handles the grid estimates, C2 the empirical modulus, C3 square-integrable pair kernels, C4 the adjoint coordinates, C5 the finite spectral identity and C6 the missing diagonal. The coordinator assembles the process reductions.

### 2026-12-29 20:46 UTC — Pass from kernel distance to a uniform probability comparison

Part B, VarSup/ProcessQuadCompare. The tolerance depends only on the requested accuracy and probability. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. C1 handles the grid estimates, C2 the empirical modulus, C3 square-integrable pair kernels, C4 the adjoint coordinates, C5 the finite spectral identity and C6 the missing diagonal. The coordinator assembles the process reductions.

### 2026-12-29 20:46 UTC — Remove the missing spectral diagonal at fixed cutoff

Part B, VarSup/ProcessDiagLimit. Uses the integrable diagonal law of large numbers under the product law. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. C1 handles the grid estimates, C2 the empirical modulus, C3 square-integrable pair kernels, C4 the adjoint coordinates, C5 the finite spectral identity and C6 the missing diagonal. The coordinator assembles the process reductions.

### 2026-12-29 20:46 UTC — Choose a common regularization for the two quadratic comparisons

Part B, VarSup/ProcessQuadLimit. The spectral cutoff is fixed before taking the sample limit. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. C1 handles the grid estimates, C2 the empirical modulus, C3 square-integrable pair kernels, C4 the adjoint coordinates, C5 the finite spectral identity and C6 the missing diagonal. The coordinator assembles the process reductions.

### 2026-12-29 20:48 UTC — Control the terminal time of the actual regularized kernel

Part B, VarSup/ProcessRegTime. For fixed cutoff, uses the terminal representation from BeInstance. Uniform in the two phase points and initial time. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. C1 and C2 handle the probability estimates, C3 the kernel time bound, C4 the trace term, C5 spectral convergence and C6 removal of the diagonal. The coordinator assembles the process reductions.

### 2026-12-29 20:48 UTC — Obtain stopped pointwise likelihood convergence from quadratic approximation

Part B, VarSup/ProcessQuadPoint. Uses the scalar limit, kernel comparison and missing diagonal in the order of limits required by the joint grid theorem. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. C1 and C2 handle the probability estimates, C3 the kernel time bound, C4 the trace term, C5 spectral convergence and C6 removal of the diagonal. The coordinator assembles the process reductions.

### 2026-12-29 20:48 UTC — Prove time regularity of the regularized trace correction

Part B, VarSup/ProcessRegTrace. The bound uses the actual trace identity and the uniform terminal-time bound on the kernel. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. C1 and C2 handle the probability estimates, C3 the kernel time bound, C4 the trace term, C5 spectral convergence and C6 removal of the diagonal. The coordinator assembles the process reductions.

### 2026-12-29 20:49 UTC — Generalize the likelihood derivative to arbitrary Riesz exponents

Part B, VarSup/OverlapSource. New varSup_process_source. The exact previous Coulomb signature is retained by specialization. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. C1 and C2 handle the probability estimates, C3 the kernel time bound, C4 the trace term, C5 spectral convergence and C6 removal of the diagonal. The coordinator assembles the process reductions.

### 2026-12-29 20:49 UTC — Control the entire stopped prefix by first moments of increments

Part B, VarSup/ProcessVariation. A real-valued continuous residual with integrable majorants for prefix increments satisfies the stated maximal inequality. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. C1 and C2 handle the probability estimates, C3 the kernel time bound, C4 the trace term, C5 spectral convergence and C6 removal of the diagonal. The coordinator assembles the process reductions.

### 2026-12-29 20:49 UTC — Instantiate the quadratic path with the actual backward solution

Part B, VarSup/ProcessRegular. The kernel is minus P at time zero and the scalar is the regularized trace correction. Their temporal bounds hold at each fixed positive radius. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. C1 and C2 handle the probability estimates, C3 the kernel time bound, C4 the trace term, C5 spectral convergence and C6 removal of the diagonal. The coordinator assembles the process reductions.

### 2026-12-29 20:52 UTC — Differentiate the regularized backward pair along exact trajectories

Part B, VarSup/ProcessBackDeriv. The proof establishes differentiability itself and zero terminal value from the integral representation. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. C1 and C2 handle the probability estimates, C3 the kernel time bound, C4 the trace term, C5 spectral convergence and C6 removal of the diagonal. The coordinator assembles the process reductions.

### 2026-12-29 20:52 UTC — Transfer a measurable quantity against an arbitrary product-law majorant

Part B, VarSup/ProcessLevel. Composition with the inverse particle flow allows a nonmeasurable upper envelope. The exceptional configurations are null under both laws. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. C1 and C2 handle the probability estimates, C3 the kernel time bound, C4 the trace term, C5 spectral convergence and C6 removal of the diagonal. The coordinator assembles the process reductions.

### 2026-12-29 20:52 UTC — Detect a strict stopped error at a countable family of earlier times

Part B, VarSup/ProcessPrefixFTC. The pathwise integral estimate applies to finite upper integrals and interior derivatives. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. C1 and C2 handle the probability estimates, C3 the kernel time bound, C4 the trace term, C5 spectral convergence and C6 removal of the diagonal. The coordinator assembles the process reductions.

### 2026-12-29 20:53 UTC — Choose measurable transport derivatives independently at each terminal time

Part B, VarSup/ProcessSweep. Interior differentiability suffices and the interval with zero terminal time is included. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. C1 and C2 handle the probability estimates, C3 the kernel time bound, C4 the trace term, C5 spectral convergence and C6 removal of the diagonal. The coordinator assembles the process reductions.

### 2026-12-29 20:53 UTC — Differentiate the scalar correction along the backward path

Part B, VarSup/ProcessTraceDeriv. The trace correction has derivative minus the regularized pairing with the stated endpoint values. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. C1 and C2 handle the probability estimates, C3 the kernel time bound, C4 the trace term, C5 spectral convergence and C6 removal of the diagonal. The coordinator assembles the process reductions.

### 2026-12-29 20:54 UTC — Cancel the microscopic and backward pair terms exactly

Part B, VarSup/ProcessCorrected. The corrected derivative splits into the self field, microscopic residual, pairing discrepancy, quadratic term and backward error. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. C1 and C2 handle the probability estimates, C3 the kernel time bound, C4 the trace term, C5 spectral convergence and C6 removal of the diagonal. The coordinator assembles the process reductions.

### 2026-12-29 20:55 UTC — Bound the integral over all terminal times using the stopped density

Part B, VarSup/ProcessPeakMass. Level comparison and Tonelli give the full probability bound with an exp M factor. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. C1 and C2 handle the probability estimates, C3 the kernel time bound, C4 the trace term, C5 spectral convergence and C6 removal of the diagonal. The coordinator assembles the process reductions.

### 2026-12-29 20:55 UTC — Differentiate the full subcritical correction along the particle path

Part B, VarSup/ProcessCorrectedPath. The derivative includes the negative regularized pairing by differentiating the backward trace. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. C1 and C2 handle the probability estimates, C3 the kernel time bound, C4 the trace term, C5 spectral convergence and C6 removal of the diagonal. The coordinator assembles the process reductions.

### 2026-12-29 20:56 UTC — Identify both endpoints of the corrected transport

Part B, VarSup/ProcessEndpoint. The residual path starts at zero and its terminal value is the likelihood discrepancy plus the two microscopic endpoints. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. C1 and C2 handle the probability estimates, C3 the kernel time bound, C4 the trace term, C5 spectral convergence and C6 removal of the diagonal. The coordinator assembles the process reductions.

### 2026-12-29 20:56 UTC — Control the stopped supremum by a measurable integral

Part B, VarSup/ProcessPeak. The supremum uses only countably many jointly measurable derivative versions. Interior differentiability and continuity of the endpoint discrepancy suffice. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. C1 and C2 handle the probability estimates, C3 the kernel time bound, C4 the trace term, C5 spectral convergence and C6 removal of the diagonal. The coordinator assembles the process reductions.

### 2026-12-29 20:57 UTC — Extract uniform endpoint and residual estimates from the subcritical correction

Part B, VarSup/ProcessMicroLimit. Uses the three conclusions of lemma_micro_subcritical as explicit inputs and preserves the order of its limits. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. C1 and C2 handle the probability estimates, C3 the kernel time bound, C4 the trace term, C5 spectral convergence and C6 removal of the diagonal. The coordinator assembles the process reductions.

### 2026-12-29 20:57 UTC — Record the independent joint process and main theorem audit

Theorem_process, TeX 605–676. Exact conditional proof for both joint continuous-path convergence and uniform residual via ProofsB.varSup_process P hx hy L.measurable (ψ := ψ) he hl hp, where P packages the given flow, propagator, isonormal and resolution. The sample and limit identifications hx and hy are the defining collision-free evaluation, zero collision default and L.ae_eq. Remaining analytic inputs are he : VarSupStoppedField P ψ X, hl : VarSupStoppedLog f X and hp : VarSupStoppedPoint P X. See ProcessCriteria and ProcessConclusion. The CLT uses one finite vector for all empirical and spectral coordinates. A compact family of paths and a fixed grid of earlier times suffice to exclude the first crossing. No assumption of an unstopped approximation or independent Gaussian coordinates.

Independent replay of the conditional consumer on the frozen theorem and all seven Main consequences passed. The latter also take exists_continuousLimitModel, proved separately on Team B. The combined eight-conclusion theorem uses propext, Classical.choice and Quot.sound. Nanoda checked 72,213 declarations. No change to any frozen file. This is a reduction, not closure. Subsequent work on the analytic inputs is outside that audit.

C1 handles the cost of the corrected derivative, C2 the variation estimate, C3 the level comparison, C4 the self field, C5 the microscopic supremum and C6 the FTC. The coordinator is combining the estimates for the stopped likelihood.

### 2026-12-29 20:57 UTC — Prove a stopped maximal estimate for time-dependent corrections

Part B, VarSup/ProcessMaximal. The probability bound is T times exp M times the envelope first moment divided by the tolerance. No hypothesis of measurable hitting time is needed. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. C1 and C2 handle the probability estimates, C3 the kernel time bound, C4 the trace term, C5 spectral convergence and C6 removal of the diagonal. The coordinator assembles the process reductions.

### 2026-12-29 20:58 UTC — Sum the five derivative errors into a common majorant

Part B, VarSup/ProcessErrorCost. The total product-law first moment is at most five times the component tolerance. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. C1 and C2 handle the probability estimates, C3 the kernel time bound, C4 the trace term, C5 spectral convergence and C6 removal of the diagonal. The coordinator assembles the process reductions.

### 2026-12-29 20:58 UTC — Control the one-particle term for subcritical profiles

Part B, VarSup/ProcessSelf. The product-law first moment tends to zero uniformly in time by velocity centring and independence. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. C1 and C2 handle the probability estimates, C3 the kernel time bound, C4 the trace term, C5 spectral convergence and C6 removal of the diagonal. The coordinator assembles the process reductions.

### 2026-12-29 20:59 UTC — Control the uniform likelihood discrepancy including both endpoint corrections

Part B, VarSup/ProcessFixedBound. For any fixed positive radius the probability estimate keeps all constants and the upper likelihood barrier explicit. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. C1 and C2 handle the probability estimates, C3 the kernel time bound, C4 the trace term, C5 spectral convergence and C6 removal of the diagonal. The coordinator assembles the process reductions.

### 2026-12-29 20:59 UTC — Express spectral cross terms by matrix coefficients

Part B, VarSup/ProcessKernelCross. The pointwise comparison reduces to the operator against finitely many eigenvectors. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. C1 and C2 handle the probability estimates, C3 the kernel time bound, C4 the trace term, C5 spectral convergence and C6 removal of the diagonal. The coordinator assembles the process reductions.

### 2026-12-29 20:59 UTC — Evaluate the squared norm of the spectral kernel

Part B, VarSup/ProcessKernelParseval. The diagonal sum of squared eigenvalues is exact. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. C1 and C2 handle the probability estimates, C3 the kernel time bound, C4 the trace term, C5 spectral convergence and C6 removal of the diagonal. The coordinator assembles the process reductions.

### 2026-12-29 21:00 UTC — Expand the kernel distance in a finite spectral basis

Part B, VarSup/ProcessKernelDistance. The identity uses only boundedness, measurability and the operator representation. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. C1 and C2 handle the probability estimates, C3 the kernel time bound, C4 the trace term, C5 spectral convergence and C6 removal of the diagonal. The coordinator assembles the process reductions.

### 2026-12-29 21:01 UTC — Identify the pair kernel norm with the true regularized Hilbert–Schmidt norm

Part B, VarSup/ProcessRegNorm. The representative and Hilbert–Schmidt witness are constructed from the actual propagator. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. C1 and C2 handle the probability estimates, C3 the kernel time bound, C4 the trace term, C5 spectral convergence and C6 removal of the diagonal. The coordinator assembles the process reductions.

### 2026-12-29 21:01 UTC — Prove stopped likelihood approximation from the microscopic statement and regularization bounds

Part B, VarSup/ProcessApprox. Uses lemma_micro_subcritical only through its explicit conclusion. Remaining analytic estimates are the pairing and the terminal-uniform quadratic errors for the discarded kernel. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. C1 and C2 handle the probability estimates, C3 the kernel time bound, C4 the trace term, C5 spectral convergence and C6 removal of the diagonal. The coordinator assembles the process reductions.

### 2026-12-29 21:01 UTC — Recover the full spectral mass by positive threshold truncation

Part B, VarSup/ProcessMassLimit. Uses the given spectral resolution and supplies the Hilbert–Schmidt witness. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. C1 and C2 handle the probability estimates, C3 the kernel time bound, C4 the trace term, C5 spectral convergence and C6 removal of the diagonal. The coordinator assembles the process reductions.

### 2026-12-29 21:05 UTC — Control inverse covariances near each limiting endpoint

Part B, VarSup/ProcessUnit. Two-sided invertibility at the limit and norm convergence give an eventual bound without a new uniform gap assumption. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. C2 handles convergence in operator norm, C4 the trace limit and C5 the spectral truncations. The coordinator handles inverse stability and the combined reduction.

### 2026-12-29 21:05 UTC — Deduce spectral kernel convergence from three endpoint limits

Part B, VarSup/ProcessOpLimit. At each threshold the actual finite matrix coefficients converge. The tail is then removed using the spectral mass identity, in the required order of limits. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. C2 handles convergence in operator norm, C4 the trace limit and C5 the spectral truncations. The coordinator handles inverse stability and the combined reduction.

### 2026-12-29 21:05 UTC — Prove continuity of the trace correction via the Klein bounds

Part B, VarSup/ProcessKlein. At a fixed endpoint the Hilbert–Schmidt sandwich converges with an eventual inverse norm bound. This supplies the deterministic term independently of the particle limit. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. C2 handles convergence in operator norm, C4 the trace limit and C5 the spectral truncations. The coordinator handles inverse stability and the combined reduction.

### 2026-12-29 21:06 UTC — Control operator norm and spectral mass by Hilbert–Schmidt convergence

Part B, VarSup/ProcessHSLimit. Extend a normalized vector to a basis for the pointwise operator bound and use the Hilbert space of square summable families for norm continuity. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. C2 handles convergence in operator norm, C4 the trace limit and C5 the spectral truncations. The coordinator handles inverse stability and the combined reduction.

### 2026-12-29 21:06 UTC — Recover all endpoint limits from a single covariance estimate

Part B, VarSup/ProcessDefectLimit. Combines inverse stability, spectral resolution, Hilbert–Schmidt norm convergence and the Klein inequality. The remaining operator input is fixed-time convergence of the covariance defect. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. C2 handles convergence in operator norm, C4 the trace limit and C5 the spectral truncations. The coordinator handles inverse stability and the combined reduction.

### 2026-12-29 21:07 UTC — Transfer Hilbert–Schmidt convergence to the Gram matrices

Part B, VarSup/ProcessGramLimit. Decompose the Gram increment into left and right compositions with the propagator increment. No commutativity or finite-rank hypothesis is used. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. C6 handles Gram matrices, C1 terminal suprema, C2 stopped field control and C3 the centred pair moments. The coordinator assembles the process estimates.

### 2026-12-29 21:08 UTC — Pass from the propagator difference to the covariance difference

Part B, VarSup/ProcessPropLimit. The input now concerns just the regularized minus unregularized evolution. It requires neither individual propagator to be Hilbert–Schmidt. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. C6 handles Gram matrices, C1 terminal suprema, C2 stopped field control and C3 the centred pair moments. The coordinator assembles the process estimates.

### 2026-12-29 21:08 UTC — Assemble the joint process theorem from the microscopic estimate and analytic bounds

Part B, VarSup/ProcessReduction. Replaces both stopped likelihood hypotheses with a stopped field estimate, the explicit microscopic conclusion, two regularization errors and a fixed-time evolution difference bound. The conclusion covers weak convergence and the uniform empirical residual. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. C6 handles Gram matrices, C1 terminal suprema, C2 stopped field control and C3 the centred pair moments. The coordinator assembles the process estimates.

### 2026-12-29 21:09 UTC — Control a finite family of empirical fields by stopped derivative bounds

Part B, VarSup/ProcessFieldMax. A separate sweep for each field and a finite union bound give the stopped estimate used in the process reduction. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. C6 handles Gram matrices, C1 terminal suprema, C2 stopped field control and C3 the centred pair moments. The coordinator assembles the process estimates.

### 2026-12-29 21:09 UTC — Quantify the empirical pair error at exponent seven fifths

Part B, VarSup/ProcessFieldMoment. Apply the independently checked ordered-pair moment estimate and the probability space norm inequality to obtain the explicit first-moment rate of N to the power −1/14. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. C6 handles Gram matrices, C1 terminal suprema, C2 stopped field control and C3 the centred pair moments. The coordinator assembles the process estimates.

### 2026-12-29 21:09 UTC — Obtain a measurable terminal supremum bound from first moments

Part B, VarSup/ProcessEnvelope. Use uniform meshes and Fatou to control the path supremum by the base moment plus a time increment cost. No derivative in the terminal variable is required. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. C6 handles Gram matrices, C1 terminal suprema, C2 stopped field control and C3 the centred pair moments. The coordinator assembles the process estimates.

### 2026-12-29 21:11 UTC — Control the empirical kernel over the terminal parameter

Part B, VarSup/ProcessFieldEnvelope. The section and increment estimates with exponent seven fifths imply a measurable majorant with vanishing first moment uniformly over the terminal times. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. C6 handles Gram matrices, C1 terminal suprema, C2 stopped field control and C3 the centred pair moments. The coordinator assembles the process estimates.

### 2026-12-29 21:12 UTC — Split the empirical derivative into a pair sum and the missing self term

Part B, VarSup/ProcessFieldAlgebra. Generalize the ordered-pair decomposition to any exponent and any velocity differential, retaining the exact normalization. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. C1 handles the terminal supremum, C2 the maximal estimate, C3 and C5 pair moments, C4 the force decomposition and C6 force integrability. The coordinator combines the field bounds.

### 2026-12-29 21:12 UTC — Remove the stopped field assumption under a differentiated test estimate

Part B, VarSup/ProcessFieldCost. The pair and single-particle costs vanish together, giving uniform empirical comparison on every stopped prefix. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. C1 handles the terminal supremum, C2 the maximal estimate, C3 and C5 pair moments, C4 the force decomposition and C6 force integrability. The coordinator combines the field bounds.

### 2026-12-29 21:13 UTC — Establish the Riesz kernel moment at exponent seven fifths

Part B, VarSup/ProcessForcePower. The power of the singular kernel is controlled by the row bound with exponent seven fifths times alpha, strictly below three throughout the required range. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. C1 handles the terminal supremum, C2 the maximal estimate, C3 and C5 pair moments, C4 the force decomposition and C6 force integrability. The coordinator combines the field bounds.

### 2026-12-29 21:13 UTC — Formulate the single-test adjoint equation and its terminal continuity

Part B, VarSup/ProcessAdjointCurve. The physical-coordinate formulation uses the first projection with the negative sign and controls differences of velocity derivatives and source terms in terminal time. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. C1 handles the terminal supremum, C2 the maximal estimate, C3 and C5 pair moments, C4 the force decomposition and C6 force integrability. The coordinator combines the field bounds.

### 2026-12-29 21:14 UTC — Reduce field moments to a common spatial weight

Part B, VarSup/ProcessFieldMajorant. Domination of the centred kernel by a weighted constant yields both section moments and the correctly scaled product moment. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. C1 handles the terminal supremum, C2 the maximal estimate, C3 and C5 pair moments, C4 the force decomposition and C6 force integrability. The coordinator combines the field bounds.

### 2026-12-29 21:14 UTC — Differentiate the adjoint samples on collision-free trajectories

Part B, VarSup/ProcessFieldPath. The actual Newtonian derivative and both endpoint identities follow directly from the physical test equations. The same velocity derivative applies for every particle count. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. C1 handles the terminal supremum, C2 the maximal estimate, C3 and C5 pair moments, C4 the force decomposition and C6 force integrability. The coordinator combines the field bounds.

### 2026-12-29 21:14 UTC — Prove cancellation of both empirical kernel projections

Part B, VarSup/ProcessFieldCenter. The mean field cancels one projection and the signed adjoint identity cancels the other. Section integrability and measurability are checked for the full Riesz range. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. C1 handles the terminal supremum, C2 the maximal estimate, C3 and C5 pair moments, C4 the force decomposition and C6 force integrability. The coordinator combines the field bounds.

### 2026-12-29 21:15 UTC — Construct a common Riesz weight for the increment estimates

Part B, VarSup/ProcessWeight. Both sections and the full product have bounded moments at exponent seven fifths uniformly on the profile interval. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. C1 handles the terminal supremum, C2 the maximal estimate, C3 and C5 pair moments, C4 the force decomposition and C6 force integrability. The coordinator combines the field bounds.

### 2026-12-29 21:16 UTC — Control the single-particle correction in the empirical equation

Part B, VarSup/ProcessFieldSingle. The exact missing-field term is bounded by a constant times the inverse square root of the particle count. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. C1 handles the terminal supremum, C2 the maximal estimate, C3 and C5 pair moments, C4 the force decomposition and C6 force integrability. The coordinator combines the field bounds.

### 2026-12-29 21:17 UTC — Prove uniform initial and increment moments of the projected pair statistic

Part B, VarSup/ProcessFieldFamily. The Riesz weight and both cancellation identities apply also to differences of terminal tests, giving the common Lipschitz moment bound. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. C1 handles the terminal supremum, C2 the maximal estimate, C3 and C5 pair moments, C4 the force decomposition and C6 force integrability. The coordinator combines the field bounds.

### 2026-12-29 21:18 UTC — Reduce stopped field control to deterministic adjoint transport

Part B, VarSup/ProcessFieldReduction. The moment and projection arguments give the stopped field estimate for any physical test family satisfying the transport and derivative bounds. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. C1 handles the terminal supremum, C2 the maximal estimate, C3 and C5 pair moments, C4 the force decomposition and C6 force integrability. The coordinator combines the field bounds.

### 2026-12-29 21:18 UTC — Identify both endpoints of the backward Dyson solution

Part B, VarSup/ProcessDysonInitial. Full support upgrades the initial almost-everywhere identity to pointwise equality. The backward integral equation supplies the terminal value. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. C1 handles the terminal supremum, C2 the maximal estimate, C3 and C5 pair moments, C4 the force decomposition and C6 force integrability. The coordinator combines the field bounds.

### 2026-12-29 21:19 UTC — Report independent replay of the regularized process reduction

The staged consumer AuditReduction now derives the exact theorem_process conclusion from the exact lemma_micro_subcritical statement, VarSupStoppedField, and a common sequence of positive regularization radii tending to zero with RegularisedBackwardData satisfying VarSupPropagatorLimit and VarSupRegErrors. The latter are the fixed-time Hilbert–Schmidt convergence of the evolution differences, the uniform pairing error and a measurable terminal envelope for the quadratic error with vanishing first moment. With the separate model-existence input the consumer derives all seven frozen main and time-shift conclusions too. These are conditional reductions. No proof of a frozen open node was used.

An independent audit compared all eight universally quantified conclusions and both occurrences of the microscopic premise to the frozen signatures, replayed the consumer and inspected the 81 public lemmas in the 63 Process imports. Both consumers printed only the three allowed axioms. Nanoda checked all 73,839 declarations for the combined result. The subsequent field argument through ProcessFieldReduction replaces the stopped empirical estimate with deterministic transport and test regularity. C1–C6 continue on the analytic estimates. No changes to the frozen node files.

### 2026-12-29 21:19 UTC — Identify the adjoint source with the signed velocity projection

Part B, VarSup/ProcessDysonProjection. Under the stated spatial differentiability bound the integration by parts identity applies to the physical Dyson test along the true frame. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. C1 handles scaling, C2 the projection identity, C3 the smooth convolution and C6 the terminal increment. The coordinator handles the singular limit and the field assembly.

### 2026-12-29 21:19 UTC — Allow an independent singularity exponent in the row estimate

Part B, VarSup/ProcessAuxRow. The profile density decay bounds every auxiliary Riesz exponent strictly between one and three, including the exponent for one derivative. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. C1 handles scaling, C2 the projection identity, C3 the smooth convolution and C6 the terminal increment. The coordinator handles the singular limit and the field assembly.

### 2026-12-29 21:20 UTC — Bound the derivative of the regularized force uniformly in the radius

Part B, VarSup/ProcessScaleDeriv. Rescale to unit radius on the transition region and use the original force outside. The diagonal is included by local vanishing. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. C1 handles scaling, C2 the projection identity, C3 the smooth convolution and C6 the terminal increment. The coordinator handles the singular limit and the field assembly.

### 2026-12-29 21:20 UTC — Differentiate the smooth weighted force convolution

Part B, VarSup/ProcessSmoothConv. An integrable dominating bound for the derivatives permits differentiation under the integral and gives a continuous derivative. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. C1 handles scaling, C2 the projection identity, C3 the smooth convolution and C6 the terminal increment. The coordinator handles the singular limit and the field assembly.

### 2026-12-29 21:21 UTC — Control terminal increments of the backward Dyson tests

Part B, VarSup/ProcessDysonLip. Use an exponentially weighted supremum and the backward equation to bound the terminal increments uniformly over earlier times and all marks. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. C1 handles scaling, C2 the projection identity, C3 the smooth convolution and C6 the terminal increment. The coordinator handles the singular limit and the field assembly.

### 2026-12-29 21:21 UTC — Remove a near-field cutoff uniformly for Banach-valued convolutions

Part B, VarSup/ProcessAuxUniform. The gain between two admissible exponents absorbs the shrinking ball. The same lemma handles both test values and their continuous linear derivatives. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. C1 handles scaling, C2 the projection identity, C3 the smooth convolution and C6 the terminal increment. The coordinator handles the singular limit and the field assembly.

### 2026-12-29 21:23 UTC — Control spatial derivatives of test increments

Part B, VarSup/ProcessTestLip. The time derivative is Lipschitz in phase. A scalar mean value estimate controls the difference of spatial derivatives without a mixed partial interchange. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. C1 handles scaling, C2 the projection identity, C3 the smooth convolution and C6 the terminal increment. The coordinator handles the singular limit and the field assembly.

### 2026-12-29 21:23 UTC — Differentiate the backward frame along an arbitrary forced curve

Part B, VarSup/ProcessFlowDeriv. The unforced characteristic gives a constant composition. Subtract its derivative to isolate the acceleration mismatch. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. C1 handles scaling, C2 the projection identity, C3 the smooth convolution and C6 the terminal increment. The coordinator handles the singular limit and the field assembly.

### 2026-12-29 21:23 UTC — Bound the integrated phase derivative

Part B, VarSup/ProcessParamDeriv. Differentiation under the integral only needs the section derivatives and a common bound. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. C1 handles scaling, C2 the projection identity, C3 the smooth convolution and C6 the terminal increment. The coordinator handles the singular limit and the field assembly.

### 2026-12-29 21:25 UTC — Prove spatial differentiability of the uncut subcritical convolution

Part B, VarSup/ProcessSingularConv. For alpha below two the differentiated singularity has exponent below three. The regularized convolutions and their derivatives converge uniformly, giving a continuous derivative with a bound linear in the weight. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. C1 handles scaling, C2 the projection identity, C3 the smooth convolution and C6 the terminal increment. The coordinator handles the singular limit and the field assembly.

### 2026-12-29 21:25 UTC — Bound the spatial derivative of the backward frame

Part B, VarSup/ProcessInverseFrame. Use the reverse characteristic estimate uniformly over the process interval. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. C1 handles scaling, C2 the projection identity, C3 the smooth convolution and C6 the terminal increment. The coordinator handles the singular limit and the field assembly.

### 2026-12-29 21:27 UTC — Prove spatial regularity of the transported adjoint generator

Part B, VarSup/ProcessGeneratorCD. The actual uncut generator is a differentiable weighted force convolution in the characteristic frame, up to a spatial constant. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. C1 handles scaling, C2 the projection identity, C3 the smooth convolution and C6 the terminal increment. The coordinator handles the singular limit and the field assembly.

### 2026-12-29 21:28 UTC — Control both the transported source and its terminal increments

Part B, VarSup/ProcessGenBounds. Bound values and derivatives by the generator estimates applied to single tests and differences. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. C1 and C6 handle frame and Dyson derivatives, C2 the test increments, C3 the generator, C4 the chain rule, C5 differentiation under the time integral. The coordinator assembles the actual adjoint curve.

### 2026-12-29 21:28 UTC — Prove a terminal increment bound for time-integrated derivatives

Part B, VarSup/ProcessParamLip. Split at the earlier terminal time and differentiate the difference on the common interval. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. C1 and C6 handle frame and Dyson derivatives, C2 the test increments, C3 the generator, C4 the chain rule, C5 differentiation under the time integral. The coordinator assembles the actual adjoint curve.

### 2026-12-29 21:29 UTC — Differentiate the transported Dyson solution along forced trajectories

Part B, VarSup/ProcessDysonChain. A shrinking-interval integral isolates the running-time derivative. The backward frame chain rule gives the spatial term. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. C1 and C6 handle frame and Dyson derivatives, C2 the test increments, C3 the generator, C4 the chain rule, C5 differentiation under the time integral. The coordinator assembles the actual adjoint curve.

### 2026-12-29 21:30 UTC — Control spatial derivatives and their terminal increments along the Dyson family

Part B, VarSup/ProcessDysonSpace. The fixed-time integral equation, uniform derivative estimates and endpoint split give the required phase derivative regularity. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. C1 and C6 handle frame and Dyson derivatives, C2 the test increments, C3 the generator, C4 the chain rule, C5 differentiation under the time integral. The coordinator assembles the actual adjoint curve.

### 2026-12-29 21:30 UTC — Transport the Dyson derivative estimates into physical coordinates

Part B, VarSup/ProcessPhysicalSpace. The uniform inverse frame bound carries both the spatial estimate and the terminal Lipschitz estimate to physical phase space. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. C1 and C6 handle frame and Dyson derivatives, C2 the test increments, C3 the generator, C4 the chain rule, C5 differentiation under the time integral. The coordinator assembles the actual adjoint curve.

### 2026-12-29 21:30 UTC — Prove stopped empirical comparison for the actual adjoint representatives

Part B, VarSup/ProcessAdjointReal. Realize the physical transport family with the uncut Dyson tests and extend terminal estimates by clamping below the running time. No microscopic or likelihood approximation is used for varSup_process_field. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. C1 and C6 handle frame and Dyson derivatives, C2 the test increments, C3 the generator, C4 the chain rule, C5 differentiation under the time integral. The coordinator assembles the actual adjoint curve.

### 2026-12-29 21:33 UTC — Allow the absolute primitive estimate at an auxiliary exponent

Part B, VarSup/LossShells. The velocity visits pertain to the original characteristic flow. The singularity in the shell sum can independently have any exponent strictly between one and two. The previous public statement is preserved. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). maxHeartbeats 300000,maxHeartbeats 350000,maxHeartbeats 500000. C1 handles the Hilbert–Schmidt integral, C2 the propagator derivatives, C3 the perturbation identity. The coordinator develops the primitive kernel estimates.

### 2026-12-29 21:33 UTC — Integrate Hilbert–Schmidt bounds under operator norm continuity

Part B, VarSup/ProcessHSIntegral. Finite basis sums and the integral square inequality suffice, without continuity in the stronger norm. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. C1 handles the Hilbert–Schmidt integral, C2 the propagator derivatives, C3 the perturbation identity. The coordinator develops the primitive kernel estimates.

### 2026-12-29 21:34 UTC — Integrate by parts in the two propagators

Part B, VarSup/ProcessPerturb. Differentiating the product with the primitive inserted leaves two terms, each containing that small primitive. This identity requires only operator norm continuity. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. C1 handles the Hilbert–Schmidt integral, C2 the propagator derivatives, C3 the perturbation identity. The coordinator develops the primitive kernel estimates.

### 2026-12-29 21:35 UTC — Prove both propagator derivatives and a common exponential bound

Part B, VarSup/ProcessPropDeriv. Clamping the generator and using uniqueness identifies the operator derivatives, including differentiation in the base point. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. C1 handles the Hilbert–Schmidt integral, C2 the propagator derivatives, C3 the perturbation identity. The coordinator develops the primitive kernel estimates.

### 2026-12-29 21:35 UTC — Obtain common Schur bounds for shifted kernel exponents

Part B, VarSup/ProcessPowerSchur. Push the one-particle measure along the frame and apply the uniform auxiliary Riesz moment. The exponent in the majorant is independent of that of the flow. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. C1 handles the Hilbert–Schmidt integral, C2 the propagator derivatives, C3 the perturbation identity. The coordinator develops the primitive kernel estimates.

### 2026-12-29 21:37 UTC — Disambiguate four helper names across the combined Part B imports

The new process assembly exposed a duplicate helper name. A cross-module scan revealed three more. Renamed the newer helpers varSupProcessTimeMesh, varSupOverlapWeight, varSupTestGram and varSup_process_envelope and their callers in one atomic change. Rebuilt all 92 affected modules. All 497 compiled VarSup modules now import together and the 47 declarations checked in the 19 edited files use only the permitted axioms. No public manuscript statement or definition changed.

### 2026-12-29 21:37 UTC — Compare regularized and singular generators by a power of the radius

Part B, VarSup/ProcessFieldDifference. Both the force and its centring field admit the bound at any larger admissible singularity exponent. The regularized linear kernel also has a uniform full-force majorant. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. C1 handles Hilbert–Schmidt integration, C2 propagator estimates, C3 integration by parts, C4 common base data, C5 the primitive and C6 the generator difference. The coordinator combines the estimates.

### 2026-12-29 21:37 UTC — Construct the regularized evolution over the prescribed frame

Part B, VarSup/ProcessCommonBase. The operator, propagator and backward solution use the same base family as the chosen linearized data. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. C1 handles Hilbert–Schmidt integration, C2 propagator estimates, C3 integration by parts, C4 common base data, C5 the primitive and C6 the generator difference. The coordinator combines the estimates.

### 2026-12-29 21:37 UTC — Estimate the evolution difference by the generator primitive

Part B, VarSup/ProcessPerturbHS. Hilbert–Schmidt ideal bounds and the perturbation identity give the explicit coefficient M plus two times t times M cubed. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. C1 handles Hilbert–Schmidt integration, C2 propagator estimates, C3 integration by parts, C4 common base data, C5 the primitive and C6 the generator difference. The coordinator combines the estimates.

### 2026-12-29 21:38 UTC — Transfer uniform primitive estimates to propagator differences

Part B, VarSup/ProcessPropHS. The constant depends only on the time horizon and a common operator bound for the generators. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. C1 handles Hilbert–Schmidt integration, C2 propagator estimates, C3 integration by parts, C4 common base data, C5 the primitive and C6 the generator difference. The coordinator combines the estimates.

### 2026-12-29 21:38 UTC — Bound regularized generators uniformly in operator norm

Part B, VarSup/ProcessRegSchur. Apply the Schur test to the common physical Riesz majorant along the transported measure. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. C1 handles Hilbert–Schmidt integration, C2 propagator estimates, C3 integration by parts, C4 common base data, C5 the primitive and C6 the generator difference. The coordinator combines the estimates.

### 2026-12-29 21:39 UTC — Bound the generator primitive in Hilbert–Schmidt norm

Part B, VarSup/ProcessPrimitiveHS. An auxiliary subcritical power controls the absolute time integral in each column. Kernel representation identifies that integral with the operator primitive. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. C1 handles Hilbert–Schmidt integration, C2 propagator estimates, C3 integration by parts, C4 common base data, C5 the primitive and C6 the generator difference. The coordinator combines the estimates.

### 2026-12-29 21:41 UTC — Represent the generator difference by a common measurable kernel

Part B, VarSup/ProcessDifference. Difference under the integral is justified by both Schur bounds. The time slices are controlled by a common auxiliary exponent. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. C1 handles Hilbert–Schmidt integration, C2 propagator estimates, C3 integration by parts, C4 common base data, C5 the primitive and C6 the generator difference. The coordinator combines the estimates.

### 2026-12-29 21:43 UTC — Prove Hilbert–Schmidt convergence of regularized propagators

Part B, VarSup/ProcessEvolution. Combine the common kernel representation, primitive estimates and evolution comparison with a strictly stronger locally integrable exponent. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. C1 handles Hilbert–Schmidt integration, C2 propagator estimates, C3 integration by parts, C4 common base data, C5 the primitive and C6 the generator difference. The coordinator combines the estimates.

### 2026-12-29 21:43 UTC — Control the regularization pairing by the pointwise backward bound

Part B, VarSup/ProcessPairError. Use the integrable three-dimensional comparison power above alpha plus one. Requires the stated common bound on P. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). maxHeartbeats 500000. C1 handles Hilbert–Schmidt integration, C2 propagator estimates, C3 integration by parts, C4 common base data, C5 the primitive and C6 the generator difference. The coordinator combines the estimates.

### 2026-12-29 21:44 UTC — Derive the backward kernel bound by Grönwall

Part B, VarSup/ProcessPBound. Takes the integrated column bound as an explicit premise. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. C1 handles Hilbert–Schmidt integration, C2 propagator estimates, C3 integration by parts, C4 common base data, C5 the primitive and C6 the generator difference. The coordinator combines the estimates.

### 2026-12-29 21:45 UTC — Control Gram increments by Hilbert–Schmidt propagator differences

Part B, VarSup/ProcessGramBound. Use adjoint isometry and the two ideal inequalities with an explicit constant. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. C1 and C2 cover the time-integrated and pointwise kernel bounds, C3 the scalar pairing, C4 and C5 Hilbert–Schmidt increments, C6 the kernel composition estimate. The coordinator combines the estimates.

### 2026-12-29 21:45 UTC — Control the cutoff force along two characteristics

Part B, VarSup/ProcessH1Aux. The auxiliary estimates use the physical field and the distance times the truncated inverse-square profile. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. C1 and C2 cover the time-integrated and pointwise kernel bounds, C3 the scalar pairing, C4 and C5 Hilbert–Schmidt increments, C6 the kernel composition estimate. The coordinator combines the estimates.

### 2026-12-29 21:46 UTC — Bound integrated regularized source along Vlasov characteristics

Part B, VarSup/ProcessH1. Apply the inverse-square time integral to the score difference with the physical field. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). maxHeartbeats 750000. C1 and C2 cover the time-integrated and pointwise kernel bounds, C3 the scalar pairing, C4 and C5 Hilbert–Schmidt increments, C6 the kernel composition estimate. The coordinator combines the estimates.

### 2026-12-29 21:46 UTC — Prove the cutoff generator Hilbert–Schmidt bound

Part B, VarSup/ProcessTRHS. Combine the kernel supremum with the uniform Schur bound. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. C1 and C2 cover the time-integrated and pointwise kernel bounds, C3 the scalar pairing, C4 and C5 Hilbert–Schmidt increments, C6 the kernel composition estimate. The coordinator combines the estimates.

### 2026-12-29 21:47 UTC — Control terminal increments of the propagator

Part B, VarSup/ProcessULip. Integrate the evolution in Hilbert–Schmidt norm on both time orderings. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. C1 and C2 cover the time-integrated and pointwise kernel bounds, C3 the scalar pairing, C4 and C5 Hilbert–Schmidt increments, C6 the kernel composition estimate. The coordinator combines the estimates.

### 2026-12-29 21:47 UTC — Bound maximal pair statistics uniformly in particle count

Part B, VarSup/ProcessPairEnvelope. Use second moments of separately centred increments and total variation to construct a measurable envelope. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. C1 and C2 cover the time-integrated and pointwise kernel bounds, C3 the scalar pairing, C4 and C5 Hilbert–Schmidt increments, C6 the kernel composition estimate. The coordinator combines the estimates.

### 2026-12-29 21:47 UTC — Prove inverse-radius terminal Lipschitz constant for the backward operator

Part B, VarSup/ProcessPLip. Combine the uniform generator Schur bound and Hilbert–Schmidt estimate with Gram increment control. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. C1 and C2 cover the time-integrated and pointwise kernel bounds, C3 the scalar pairing, C4 and C5 Hilbert–Schmidt increments, C6 the kernel composition estimate. The coordinator combines the estimates.

### 2026-12-29 21:48 UTC — Estimate the squared norm of the symmetrized composition

Part B, VarSup/ProcessCompL2. Apply the Schur test to each row and use invariance under transposition. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. C1 and C2 cover the time-integrated and pointwise kernel bounds, C3 the scalar pairing, C4 and C5 Hilbert–Schmidt increments, C6 the kernel composition estimate. The coordinator combines the estimates.

### 2026-12-29 21:49 UTC — Transport the operator estimate to the physical kernel

Part B, VarSup/ProcessPhysL2. Use the product of backward characteristics and the exact Hilbert–Schmidt kernel identity. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. C1 and C2 cover the time-integrated and pointwise kernel bounds, C3 the scalar pairing, C4 and C5 Hilbert–Schmidt increments, C6 the kernel composition estimate. The coordinator combines the estimates.

### 2026-12-29 21:49 UTC — Make the physical generator error small in Schur norm

Part B, VarSup/ProcessQSmall. The error is separately centred and the comparison exponent may be any larger Riesz exponent below three. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. C1 and C2 cover the time-integrated and pointwise kernel bounds, C3 the scalar pairing, C4 and C5 Hilbert–Schmidt increments, C6 the kernel composition estimate. The coordinator combines the estimates.

### 2026-12-29 21:49 UTC — Commute backward differences with kernel compositions

Part B, VarSup/ProcessCompSub. Justify both integral subtractions by the physical column estimate and bounded kernels. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. C1 and C2 cover the time-integrated and pointwise kernel bounds, C3 the scalar pairing, C4 and C5 Hilbert–Schmidt increments, C6 the kernel composition estimate. The coordinator combines the estimates.

### 2026-12-29 21:49 UTC — Synchronize the distance estimate with its final application

Part B, VarSup/ProcessH1Aux. Remove the redundant distance sign premise as in the verified integrated force argument. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. C1 and C2 cover the time-integrated and pointwise kernel bounds, C3 the scalar pairing, C4 and C5 Hilbert–Schmidt increments, C6 the kernel composition estimate. The coordinator combines the estimates.

### 2026-12-29 21:50 UTC — Show separate centring survives the backward composition

Part B, VarSup/ProcessCompCenter. Apply Fubini using the common Schur estimate and the bounded physical kernel. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. C1 and C2 cover the time-integrated and pointwise kernel bounds, C3 the scalar pairing, C4 and C5 Hilbert–Schmidt increments, C6 the kernel composition estimate. The coordinator combines the estimates.

### 2026-12-29 21:50 UTC — Identify the diagonal and centred physical kernel increments

Part B, VarSup/ProcessPhysData. Use full support at the initial time and transport by the backward frame. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. C1 and C2 cover the time-integrated and pointwise kernel bounds, C3 the scalar pairing, C4 and C5 Hilbert–Schmidt increments, C6 the kernel composition estimate. The coordinator combines the estimates.

### 2026-12-29 21:51 UTC — Prove the centred quadratic increment inequality

Part B, VarSup/ProcessQuadInc. The squared bound under the physical law is four times the squared product of the generator Schur and Gram increment bounds. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. C1 and C2 cover the time-integrated and pointwise kernel bounds, C3 the scalar pairing, C4 and C5 Hilbert–Schmidt increments, C6 the kernel composition estimate. The coordinator combines the estimates.

### 2026-12-29 21:51 UTC — Check continuity and measurability of the quadratic error kernel

Part B, VarSup/ProcessCompCont. Use dominated convergence for the physical compositions at fixed lower time. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. C1 and C2 cover the time-integrated and pointwise kernel bounds, C3 the scalar pairing, C4 and C5 Hilbert–Schmidt increments, C6 the kernel composition estimate. The coordinator combines the estimates.

### 2026-12-29 21:51 UTC — Discharge both regularization errors for any common-frame sequence

Part B, VarSup/ProcessRegErrors. Combine the integrated force estimate with the quadratic maximal bound using alpha plus one strictly below the comparison power and that power below three. No microscopic premise needed here. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. C1 and C2 cover the time-integrated and pointwise kernel bounds, C3 the scalar pairing, C4 and C5 Hilbert–Schmidt increments, C6 the kernel composition estimate. The coordinator combines the estimates.

### 2026-12-29 21:52 UTC — Derive the process limit and residual convergence from microscopic control

Part B, VarSup/ProcessFinal. The only remaining estimate is the explicit conclusion of lemma_micro_subcritical for the chosen cutoff and flows. The sequence, common base, propagator convergence, field and both regularization errors are constructed. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. C1 and C2 cover the time-integrated and pointwise kernel bounds, C3 the scalar pairing, C4 and C5 Hilbert–Schmidt increments, C6 the kernel composition estimate. The coordinator combines the estimates.

### 2026-12-29 21:55 UTC — Prove measurability and separate centring for the microscopic difference

Part B, VarSup/ProcessMicroB. Symmetrize the finite Schur bound for the physical generator error. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. C3 and C6 cover the symmetrized kernel and its square, the coordinator the microscopic limit. C1, C2, C4 and C5 completed the regularization argument. Independent audit on the eight consumers.

### 2026-12-29 21:55 UTC — Bound the zero-correction error for square-integrable differences

Part B, VarSup/ProcessMicroZero. The second moment yields integrability and a common first-moment bound for every particle count. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. C3 and C6 cover the symmetrized kernel and its square, the coordinator the microscopic limit. C1, C2, C4 and C5 completed the regularization argument. Independent audit on the eight consumers.

### 2026-12-29 21:56 UTC — Prove the uniform finite-variance microscopic error estimate

Part B, VarSup/ProcessMicroL2. Bound the square of the symmetrized generator error by an auxiliary Riesz power strictly below three. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. C3 and C6 cover the symmetrized kernel and its square, the coordinator the microscopic limit. C1, C2, C4 and C5 completed the regularization argument. Independent audit on the eight consumers.

### 2026-12-29 21:58 UTC — Separate the projected pair and centred triple contributions

Part B, VarSup/ProcessOuterAbs. Bound the first absolute moment and prove integrability under the product law. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. C1 on the finite-variance limit, C2 on integration by parts, C3 on the outer radial integral. C4–C6 prepare kernel and triple bounds. Coordinator on downstream checks and outer assembly.

### 2026-12-29 21:58 UTC — Identify the outer projection by velocity integration by parts

Part B, VarSup/ProcessOuterIBP. Apply the base-profile velocity identity to a bounded differentiable kernel. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. C1 on the finite-variance limit, C2 on integration by parts, C3 on the outer radial integral. C4–C6 prepare kernel and triple bounds. Coordinator on downstream checks and outer assembly.

### 2026-12-29 21:59 UTC — Prove the microscopic estimate below the variance threshold

Part B, VarSup/ProcessMicroFinite. Range strictly between one and three halves. Zero correction, common estimate in N and time, full one-sided radius limit. No claim at or above the endpoint. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. C1 on the finite-variance limit, C2 on integration by parts, C3 on the outer radial integral. C4–C6 prepare kernel and triple bounds. Coordinator on downstream checks and outer assembly.

### 2026-12-29 21:59 UTC — Bound the centred outer force in second moment uniformly in time

Part B, VarSup/ProcessOuterRad. Combine radial integration on the annulus with the uniform spatial and first-moment estimates. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. C1 on the finite-variance limit, C2 on integration by parts, C3 on the outer radial integral. C4–C6 prepare kernel and triple bounds. Coordinator on downstream checks and outer assembly.

### 2026-12-29 22:00 UTC — Verify regularity and bounded derivative of the triangular shell primitive

Part B, VarSup/ProcessOuterSmooth. Uniform bounds here are for a fixed shell and duration. The scale-sensitive gradient estimate is a separate input. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. C1 on the finite-variance limit, C2 on integration by parts, C3 on the outer radial integral. C4–C6 prepare kernel and triple bounds. Coordinator on downstream checks and outer assembly.

### 2026-12-29 22:01 UTC — Prove centring of the differentiated shell average

Part B, VarSup/ProcessOuterCenter. Differentiate the zero row integral using the common derivative bound for each fixed shell. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. C1 on the finite-variance limit, C2 on integration by parts, C3 on the outer radial integral. C4–C6 prepare kernel and triple bounds. Coordinator on downstream checks and outer assembly.

### 2026-12-29 22:01 UTC — Obtain a uniform Schur estimate for the sharp outer interaction

Part B, VarSup/ProcessOuterSchur. Absorb the score by the profile bound and control the centred sharp kernel by an integrable power. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. C1 on the finite-variance limit, C2 on integration by parts, C3 on the outer radial integral. C4–C6 prepare kernel and triple bounds. Coordinator on downstream checks and outer assembly.

### 2026-12-29 22:03 UTC — Bound the triple second moment by two row bounds

Part B, VarSup/ProcessOuterTriple. Separate the gradient and outer force conditional on the common mark and use the three-coordinate product law. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. C1 on the finite-variance limit, C2 on integration by parts, C3 on the outer radial integral. C4–C6 prepare kernel and triple bounds. Coordinator on downstream checks and outer assembly.

### 2026-12-29 22:03 UTC — Audit the eight process and main conclusions and the finite-variance range

Part B. The conditional proof of theorem_process is complete in ProofsB/VarSup/ProcessFinal (2dbb6851). All field and regularization estimates have been discharged. Instantiate P, hx and hy with the actual processJointPath and processLimitPath and choose ⟨χ,hχ⟩ by exists_smoothCutoff. The closing term is
`exact ProofsB.varSup_process_final P hx hy L.measurable (ψ := ψ) hα1 hαmax hχ (lemma_micro_subcritical hα1 hαmax hbase hstrong χ hχ S hS)`.
The frozen consumer compiled in staging. Its single admitted dependency is lemma_micro_subcritical. Independent review checked the patch, full module and 232 public helpers. The seven main consequences also need exists_continuousLimitModel. Nanoda checked all eight with these two exact premises (74,392 declarations), then with the latter supplied by Team B fbe299a6 (74,840 declarations).

For 1 < α < 3/2 use `ProofsB.varSup_micro_finite hα1 hv hbase hχ S` (c1ef9158, hv : α < 3 / 2). The correction is zero. The centred kernel has uniformly small second moment. All eight conclusions in this range were replayed with the model proof, omitting the redundant maximum exponent and strong profile assumptions. Nanoda checked 74,851 declarations. All explicit-premise and restricted results use only propext, Classical.choice and Quot.sound. The full frozen range remains open. No frozen consumer changed on this branch.

For the outer force C1 treats product moments, C2 velocity integration, C3 the radial estimate, C4 the projection, C5 the centred force and C6 the triple bound.

### 2026-12-29 22:04 UTC — Bound the projected outer interaction in second moment

Part B, VarSup/ProcessOuterProjection. Convert the velocity derivative by integration by parts and apply the uniform Schur estimate. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. C1 on the finite-variance limit, C2 on integration by parts, C3 on the outer radial integral. C4–C6 prepare kernel and triple bounds. Coordinator on downstream checks and outer assembly.

### 2026-12-29 22:04 UTC — Verify boundedness and the two independent centring identities

Part B, VarSup/ProcessOuterData. The crude bound may depend on the fixed cutoffs and is used for integrability only. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. C1 on the finite-variance limit, C2 on integration by parts, C3 on the outer radial integral. C4–C6 prepare kernel and triple bounds. Coordinator on downstream checks and outer assembly.

### 2026-12-29 22:05 UTC — Check the two outer-force powers and their common constant

Part B, VarSup/ProcessOuterScaling. Keep the exact exponents from the short proof. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. C1 on the finite-variance limit, C2 on integration by parts, C3 on the outer radial integral. C4–C6 prepare kernel and triple bounds. Coordinator on downstream checks and outer assembly.

### 2026-12-29 22:05 UTC — Discharge IndOuter from the shell and gradient estimates

Part B, VarSup/ProcessOuter. The proof uses IndM1 and the square gradient row of IndM3. No independent outer-force hypothesis remains. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. C1 on the finite-variance limit, C2 on integration by parts, C3 on the outer radial integral. C4–C6 prepare kernel and triple bounds. Coordinator on downstream checks and outer assembly.

### 2026-12-29 22:06 UTC — State the pointwise shell-gradient majorant and prove its nonnegativity

Part B, VarSup/ProcessGrad. This records the scale-sensitive pointwise estimate still required for the gradient argument. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. C1 on the finite-variance limit, C2 on integration by parts, C3 on the outer radial integral. C4–C6 prepare kernel and triple bounds. Coordinator on downstream checks and outer assembly.

### 2026-12-29 22:08 UTC — Use Tonelli for the weighted velocity gradient

Part B, VarSup/ProcessGradTon. Dominate by the time integral of the majorant and use the clamped flow for joint measurability. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. C1 on the finite-variance limit, C2 on integration by parts, C3 on the outer radial integral. C4–C6 prepare kernel and triple bounds. Coordinator on downstream checks and outer assembly.

### 2026-12-29 22:08 UTC — Derive the squared shell-gradient row from the pointwise estimate

Part B, VarSup/ProcessGradL2. Apply the two-time visit argument to the majorant with prefactor proportional to h divided by r. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. C1 on the finite-variance limit, C2 on integration by parts, C3 on the outer radial integral. C4–C6 prepare kernel and triple bounds. Coordinator on downstream checks and outer assembly.

### 2026-12-29 22:09 UTC — Derive the uniform first-moment gradient bound

Part B, VarSup/ProcessGradL1. Use the single-radius visit bound with the assumed pointwise shell majorant. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. C1 on the finite-variance limit, C2 on integration by parts, C3 on the outer radial integral. C4–C6 prepare kernel and triple bounds. Coordinator on downstream checks and outer assembly.

### 2026-12-29 22:09 UTC — Prove the weighted shell-gradient bound from the pointwise estimate

Part B, VarSup/ProcessGradW. Use the weighted visit estimate and integrate the residual power for positive d. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. C1 on the finite-variance limit, C2 on integration by parts, C3 on the outer radial integral. C4–C6 prepare kernel and triple bounds. Coordinator on downstream checks and outer assembly.

### 2026-12-29 22:10 UTC — Reduce the short microscopic estimate to IndM3 alone

Part B, VarSup/ProcessMicroShort. Apply the existing shell estimates, the new IndOuter proof and the independent dyadic summation below nine minus the square root of 51. IndM3 is explicit. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. C1 on the finite-variance limit, C2 on integration by parts, C3 on the outer radial integral. C4–C6 prepare kernel and triple bounds. Coordinator on downstream checks and outer assembly.

### 2026-12-29 22:11 UTC — Transfer the differentiated integrand bound to the shell velocity gradient

Part B, VarSup/ProcessGradDeriv. The pointwise majorant on mshDv is the explicit input. Integrability, differentiation and the operator norm step are supplied. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. C1 on the finite-variance limit, C2 on integration by parts, C3 on the outer radial integral. C4–C6 prepare kernel and triple bounds. Coordinator on downstream checks and outer assembly.

### 2026-12-29 22:12 UTC — Bound the shell-force derivative including support

Part B, VarSup/ProcessGradKernel. Rescale to the unit shell. The derivative vanishes outside twice the radius. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. C1 on the finite-variance limit, C2 on integration by parts, C3 on the outer radial integral. C4–C6 prepare kernel and triple bounds. Coordinator on downstream checks and outer assembly.

### 2026-12-29 22:12 UTC — Control the position variation by elapsed time

Part B, VarSup/ProcessGradFlow. Use two trajectories with common initial position to bound the velocity derivative of the characteristic. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. C1 on the finite-variance limit, C2 on integration by parts, C3 on the outer radial integral. C4–C6 prepare kernel and triple bounds. Coordinator on downstream checks and outer assembly.

### 2026-12-29 22:12 UTC — Verify the shell derivative constants and powers

Part B, VarSup/ProcessGradNumeric. Collect the four terms from the derivative of the centred symmetrized kernel. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. C1 on the finite-variance limit, C2 on integration by parts, C3 on the outer radial integral. C4–C6 prepare kernel and triple bounds. Coordinator on downstream checks and outer assembly.

### 2026-12-29 22:13 UTC — Bound the shell centring-field derivative

Part B, VarSup/ProcessGradField. Integrate the localized force derivative against the bounded spatial density. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. C1 on the finite-variance limit, C2 on integration by parts, C3 on the outer radial integral. C4–C6 prepare kernel and triple bounds. Coordinator on downstream checks and outer assembly.

### 2026-12-29 22:14 UTC — Check differentiability on a fixed velocity slice

Part B, VarSup/ProcessGradSlice. Restrict the joint phase derivative to the first velocity using the continuous linear inclusion. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. C1 verified the short-time derivative of the flow, C2 transferred the integrand estimate, C3 bounded the shell kernel, C4 handles the derivative formula, C5 bounded the field and C6 assembles the pointwise bound.

### 2026-12-29 22:14 UTC — Reduce microscopic control to one pointwise gradient bound

Part B, VarSup/ProcessGradM3. Assemble the three estimates with common constants and independent shell and duration quantifiers. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. C1 verified the short-time derivative of the flow, C2 transferred the integrand estimate, C3 bounded the shell kernel, C4 handles the derivative formula, C5 bounded the field and C6 assembles the pointwise bound.

### 2026-12-29 22:14 UTC — Differentiate the symmetrized shell kernel in its first phase argument

Part B, VarSup/ProcessGradFormula. Differentiate the score difference and both localized force terms with the second phase held fixed. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. C1 verified the short-time derivative of the flow, C2 transferred the integrand estimate, C3 bounded the shell kernel, C4 handles the derivative formula, C5 bounded the field and C6 assembles the pointwise bound.

### 2026-12-29 22:14 UTC — Prove the differentiated shell majorant with a common short horizon

Part B, VarSup/ProcessGradPoint. Combine the velocity variation, differentiated kernel and centring field using the exact localized powers. No gradient assumption remains. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. C1 verified the short-time derivative of the flow, C2 transferred the integrand estimate, C3 bounded the shell kernel, C4 handles the derivative formula, C5 bounded the field and C6 assembles the pointwise bound.

### 2026-12-29 22:14 UTC — Prove microscopic control throughout the short-proof range

Part B, VarSup/ProcessMicroBelow. The conclusion of lemma_micro_subcritical holds from the base profile and the stated flow assumptions for 1 < alpha < 9 minus the square root of 51. No additional estimate remains in this range. Slot build and axiom check passed (propext, Classical.choice, Quot.sound). Default heartbeats. C1 verified the short-time derivative of the flow, C2 transferred the integrand estimate, C3 bounded the shell kernel, C4 handles the derivative formula, C5 bounded the field and C6 assembles the pointwise bound.

### 2026-12-29 22:18 UTC — Verify the short proof and isolate the remaining upper interval

Part B. At ccf1dad59, VarSup/ProcessMicroBelow proves the exact lemma_micro_subcritical conclusion via ProofsB.varSup_micro_below hα1 hv hbase hχ S hS for hv : α < shortProofThreshold. This covers 1 < α < 9 − √51 without extra hypotheses. The staged ShortEight replay with Team B model fbe299a6 recovers all eight frozen conclusions (process and seven downstream results). ShortRange removes redundant profile and upper exponent parameters. UpperMicro reduces the full range to the microscopic input on 9 − √51 ≤ α ≤ 1927/1000 with StrongProfile. The lower endpoint of this remaining interval is open. Independent audit verified all three replays. Only propext, Classical.choice and Quot.sound occur. Nanoda checked 75,826 declarations without errors on ShortEight. The joint 554-import check passed. Frozen files are unchanged. Integration of staged proofs remains with the owning teams.

### 2026-12-30 15:02 UTC — Report conditional process handoff and M3 audit

At d06125046 the two wip-c texts match the staged proofs byte for byte. Keep the integrated Team B model proof in place of the old placeholder. The process uses the microscopic estimate, and the seven consequences use the model and process. All six score rows passed the mathematical audit at d = 0 and .073. The unweighted master fails for a general polynomial symbol (a = v at u = 0), and derivative locality for arbitrary continuations needs a strict time margin or an explicit local construction. C1 flow, C2 kernel, C3 marked/base, C4 spatial/drift, C5 higher derivatives, C6 weighted rows.

### 2026-12-30 15:06 UTC — Prove joint regularity of the translated midpoint correction

Part B, M3.JointShift. mthree_joint_shift hp hA works for any jointly C¹ primitive and vector shift on the profile strip. Fresh slot build and axiom audit passed (propext, Classical.choice, Quot.sound). Default heartbeats.

### 2026-12-30 15:06 UTC — Control both marked velocity derivatives through order three

Part B, M3.MarkVelocity. mthree_marked_velocity_jets hq sourceJ w bounds each restricted jet by the next joint jet, also for mixed marks. Fresh slot build and axiom audit passed (propext, Classical.choice, Quot.sound). Default heartbeats.

### 2026-12-30 15:07 UTC — Bound shell force derivatives with exact support

Part B, M3.KernelJets. mthree_kernel_jet_bounds hχ m gives every finite order by scaling the unit shell. Derivatives vanish outside 2r. Fresh slot build and axiom audit passed (propext, Classical.choice, Quot.sound). Default heartbeats.

### 2026-12-30 15:07 UTC — Control centring field derivatives through third order

Part B, M3.KernelFieldJets. mthree_field_jets_base hf hχ gains the full shell volume r³ using the spatial density bound. Fresh slot build and axiom audit passed (propext, Classical.choice, Quot.sound). Default heartbeats.

### 2026-12-30 15:07 UTC — Bound the velocity score and its first three derivatives

Part B, M3.KernelScoreJets. mthree_score_jets hf uses the strong logarithmic derivatives, including the order-zero score itself. Fresh slot build and axiom audit passed (propext, Classical.choice, Quot.sound). Default heartbeats.

### 2026-12-30 15:07 UTC — Prove forward locality for two Vlasov frames

Part B, M3.LocalFlow. mthree_frame_local hf hΦ hΨ hs hst ht he uses Gronwall on [s,t] only. It needs no agreement of the profiles outside this interval. Fresh slot build and axiom audit passed (propext, Classical.choice, Quot.sound). Default heartbeats.

### 2026-12-30 15:08 UTC — Differentiate weighted time integrals and integrate their jet bounds

Part B, M3.IntegralJets. mthree_interval_integral_jets and mthree_interval_integral_jet_bound apply in any real Banach target and to every finite order, for uniformly dominated measurable time slices. Fresh slot build and axiom audit passed (propext, Classical.choice, Quot.sound). Default heartbeats.

### 2026-12-30 15:08 UTC — Exchange the time integral and weighted shell row

Part B, M3.RowTon. mthree_grad_ton hf hα hχ hΦ hr hh hh1 hs hC x hw hw0 applies directly to the majorant with any nonnegative measurable weight. Fresh slot build and axiom audit passed (propext, Classical.choice, Quot.sound). Default heartbeats.

### 2026-12-30 15:08 UTC — Make the shell gradient row mass uniform down to zero deficit

Part B, M3.RowMass. mthree_grad_l1 hf hα hχ hΦ hC gives one constant before d for every d ≤ 2−α, with row size h² r^d. Fresh slot build and axiom audit passed (propext, Classical.choice, Quot.sound). Default heartbeats.

### 2026-12-30 15:11 UTC — Bound the instantaneous drift contribution in both directions

Part B, M3.DriftZero. mthree_grad_zero_row hf hΦ hC and mthree_grad_zero_column hf hΦ hC give L¹ scale r^(1+d) and squared scale r^(−1+2d), uniformly in d. Fresh slot build and axiom audit passed (propext, Classical.choice, Quot.sound). Default heartbeats.

### 2026-12-30 15:11 UTC — Prove locality for the triangular shell primitive

Part B, M3.LocalPrimitive. mthree_primitive_local hf hΦ hΨ hs hh he uses only profile data on [s,s+h]. The general mthree_tri_local also allows arbitrary pairs of kernels agreeing on that interval. Fresh slot build and axiom audit passed (propext, Classical.choice, Quot.sound). Default heartbeats.

### 2026-12-30 15:11 UTC — Extend a causal formula to arbitrary histories with a time margin

Part B, M3.History. mthree_history_recovers hloc i proves exact recovery. mthree_history_transport hLH hrs hr he S Z gives equality of values and derivatives for arbitrary continuations when the observation horizon strictly exceeds the lag. Fresh slot build and axiom audit passed (propext, Classical.choice, Quot.sound). Default heartbeats.

### 2026-12-30 15:11 UTC — Separate the weighted visit and integrate a fractional time power

Part B, M3.WeightedAux. mthree_weighted_inv_le bounds the singular factor by r^(−θ) u^(−1+θ) for any 0<θ<1. Fresh slot build and axiom audit passed (propext, Classical.choice, Quot.sound). Default heartbeats.

### 2026-12-30 15:11 UTC — Prove joint measurability of both marked derivatives

Part B, M3.MarkMeasurable. mthree_measurable_fderiv uses finite-dimensional difference quotients. The two velocity specializations apply also to higher derivatives. Fresh slot build and axiom audit passed (propext, Classical.choice, Quot.sound). Default heartbeats.

### 2026-12-30 15:11 UTC — Control nested derivatives of the marked covector

Part B, M3.MarkNested. MarkNested converts the iterated derivative bounds into the explicit nested form used by the rows. Fresh slot build and axiom audit passed (propext, Classical.choice, Quot.sound). Default heartbeats.

### 2026-12-30 15:11 UTC — Apply the jet estimates to triangular and drift integrals

Part B, M3.IntegralPrimitive. mthree_triangular_integral_jets and mthree_drift_integral_jets include the instantaneous endpoint in the drift estimate. Fresh slot build and axiom audit passed (propext, Classical.choice, Quot.sound). Default heartbeats.

### 2026-12-30 15:12 UTC — Make the square row uniform through the Coulomb endpoint

Part B, M3.RowSquare. mthree_grad_l2 hf hα hχ hΦ hK puts the horizon and constant before d and allows 0 ≤ d ≤ 2−α. Fresh slot build and axiom audit passed (propext, Classical.choice, Quot.sound). Default heartbeats.

### 2026-12-30 15:12 UTC — Preserve joint regularity and local values under both cutoff choices

Part B, M3.JointCutoff. mthree_cutoff_smooth and mthree_cutoff_congr use the actual joint or separate N9 truncation for both choices of the scale comparison. Fresh slot build and axiom audit passed (propext, Classical.choice, Quot.sound). Default heartbeats.

### 2026-12-30 15:13 UTC — Retain the time singularity in the weighted visit bound

Part B, M3.WeightedSlice. mthree_weighted_slice preserves r+u at fixed u and requires no positive lower bound on d. Fresh slot build and axiom audit passed (propext, Classical.choice, Quot.sound). maxHeartbeats 400000.

### 2026-12-30 15:13 UTC — Bound integrated weighted rows uniformly at zero deficit

Part B, M3.Weighted. mthree_weighted hf hα hα2 hθ hθ1 hχ hΦ permits any 0<θ<1 and costs r^(−θ) uniformly before d. Fresh slot build and axiom audit passed (propext, Classical.choice, Quot.sound). maxHeartbeats 400000.

### 2026-12-30 15:14 UTC — Absorb the fractional loss uniformly on the scale family

Part B, M3.WeightedAbsorb. mthree_weighted_absorb chooses θ after η using the uniform power lower bound, giving r^(−θ) ≤ N^η. Fresh slot build and axiom audit passed (propext, Classical.choice, Quot.sound). Default heartbeats.

### 2026-12-30 15:15 UTC — Cancel the two radius factors in the jet composition bound

Part B, M3.ComposeJets. mthree_norm_comp_jets hf hg q hr hL hfB hgB works at every order, retaining L^k when the inner and outer radius scales cancel. Fresh slot build and axiom audit passed (propext, Classical.choice, Quot.sound). Default heartbeats.

### 2026-12-30 15:16 UTC — Control bilinear combinations of jets at a common scale

Part B, M3.ComposeBilinear. mthree_norm_bilinear_jets retains the exact power L^k for arbitrary bounded bilinear maps. Fresh slot build and axiom audit passed (propext, Classical.choice, Quot.sound). Default heartbeats.

### 2026-12-30 15:16 UTC — Derive measurability for time slices of iterated phase derivatives

Part B, M3.IntegralMeasurable. mthree_interval_integral_measurable_jets gives the exact hypotheses for differentiating triangular and drift primitives. Fresh slot build and axiom audit passed (propext, Classical.choice, Quot.sound). Default heartbeats.

### 2026-12-30 15:16 UTC — Dominate the two terms of the primitive drift

Part B, M3.DriftEnvelope. mthree_drift_second_le absorbs the instantaneous term in the common second derivative bound. Fresh slot build and axiom audit passed (propext, Classical.choice, Quot.sound). Default heartbeats.

### 2026-12-30 15:16 UTC — Control all three drift row integrals with a common constant

Part B, M3.DriftRows. mthree_drift_rows hf hα hχ hΦ hC bounds the first two squared rows and the second derivative column. Fresh slot build and axiom audit passed (propext, Classical.choice, Quot.sound). Default heartbeats.

### 2026-12-30 15:17 UTC — Transport the shell force and score jet bounds through phase maps

Part B, M3.PointCompose. PointCompose applies the composition estimates to the velocity score, the shell force and the centring field. Fresh slot build and axiom audit passed (propext, Classical.choice, Quot.sound). Default heartbeats.

### 2026-12-30 15:17 UTC — Convert the drift envelope into the required real and extended integrals

Part B, M3.DriftLiftRows. DriftLiftRows transfers the drift bounds by monotonicity for the pointwise dominated gradients. Fresh slot build and axiom audit passed (propext, Classical.choice, Quot.sound). Default heartbeats.

### 2026-12-30 15:18 UTC — Prove locality for the clamped annular impulse

Part B, M3.LocalImpulse. mthree_impulse_local hf hΦ hΨ hs hL he needs agreement only on [s,s+L], even when the time window reaches the clamp. Fresh slot build and axiom audit passed (propext, Classical.choice, Quot.sound). Default heartbeats.

### 2026-12-30 15:18 UTC — Bound inner products at the shell derivative scale

Part B, M3.PointBilinear. mthree_inner_jets transfers the pointwise derivative bounds to the real inner product. Fresh slot build and axiom audit passed (propext, Classical.choice, Quot.sound). Default heartbeats.

### 2026-12-30 15:19 UTC — Prove the two-visit spatial square bound directly

Part B, M3.SpatialSquare. mthree_spatial_l2 hf hα hχ hΦ hK controls the integrated spatial envelope by C² h r^(−2+2d) in square mean without dividing by the time window. Fresh slot build and axiom audit passed (propext, Classical.choice, Quot.sound). Default heartbeats.

### 2026-12-30 15:20 UTC — Control the linearised shell along smooth phase maps

Part B, M3.PointShell. mthree_linearised_shell_jets combines the advected force difference, score and centring field with one constant for all orders through three. Fresh slot build and axiom audit passed (propext, Classical.choice, Quot.sound). Default heartbeats.

### 2026-12-30 15:21 UTC — Prove the symmetrised shell estimate through third order

Part B, M3.PointSym. mthree_point_shell_jets hf hχ hC applies to any pair of phase maps with the position gain u. Actual phase maps still need the flow estimate. Fresh slot build and axiom audit passed (propext, Classical.choice, Quot.sound). Default heartbeats.

### 2026-12-30 15:22 UTC — Integrate the unweighted spatial envelope in time

Part B, M3.SpatialTon. mthree_spatial_ton permits a nonnegative measurable mark weight. Fresh slot build and axiom audit passed (propext, Classical.choice, Quot.sound). Default heartbeats.

### 2026-12-30 15:22 UTC — Bound the spatial row mass uniformly in the deficit

Part B, M3.SpatialMass. mthree_spatial_l1 hf hα hχ hΦ hC gives scale h r^d down to d=0. Fresh slot build and axiom audit passed (propext, Classical.choice, Quot.sound). Default heartbeats.

### 2026-12-30 15:23 UTC — Control the three spatial integrals at the required scales

Part B, M3.SpatialRows. mthree_spatial_rows hf hα hχ hΦ hC gives both squared rows and the mixed derivative column under one constant. Fresh slot build and axiom audit passed (propext, Classical.choice, Quot.sound). Default heartbeats.

### 2026-12-30 15:24 UTC — Define the common velocity envelope and its four moment bounds

Part B, M3.MomentBounds. mthree_moment_envelope is the time integral of the velocity majorant. Fresh slot build and axiom audit passed (propext, Classical.choice, Quot.sound). Default heartbeats.

### 2026-12-30 15:24 UTC — Identify a common majorant for shell derivatives

Part B, M3.Majorant. mthree_major_succ rewrites each positive order as the gradient envelope times an exact power of (r+u)/r. The zero order is r times the spatial envelope. Fresh slot build and axiom audit passed (propext, Classical.choice, Quot.sound). Default heartbeats.

### 2026-12-30 15:24 UTC — Make all four velocity estimates simultaneous and uniform

Part B, M3.MomentRows. mthree_moment_rows scData hf hα hα2 hd hχ hΦ hC hη chooses one constant before N, shell parameter, time, mark and force offset. Fresh slot build and axiom audit passed (propext, Classical.choice, Quot.sound). maxHeartbeats 450000.

### 2026-12-30 15:25 UTC — Transfer the common envelope estimates to dominated functions

Part B, M3.MomentLift. mthree_moment_lift gives the scaled mass, column, square and weighted inequalities. Fresh slot build and axiom audit passed (propext, Classical.choice, Quot.sound). Default heartbeats.

### 2026-12-30 15:25 UTC — Prove time integrability of the shell derivative majorant

Part B, M3.MajorIntegral. mthree_major_integrable hf hΦ hC hr hh hh1 hs x y k handles every mark pair and finite derivative order. Fresh slot build and axiom audit passed (propext, Classical.choice, Quot.sound). Default heartbeats.

### 2026-12-30 15:25 UTC — Deduce the ten velocity moment estimates through third order

Part B, M3.MomentTransfer. mthree_moment_transfer takes three pointwise dominations at successive derivative scales. The resulting constant is four times that of the envelope. Fresh slot build and axiom audit passed (propext, Classical.choice, Quot.sound). maxHeartbeats 400000.

### 2026-12-30 15:25 UTC — Show joint continuity of the transported shell integrand

Part B, M3.Advected. mthree_advected_continuous hf hα hΦ hχ hr hs proves continuity before weighting and mthree_velocity_bound records the shared pointwise input. Fresh slot build and axiom audit passed (propext, Classical.choice, Quot.sound). Default heartbeats.

### 2026-12-30 15:25 UTC — Estimate the anisotropic launch map and its velocity restriction

Part B, M3.SpatialScaleMap. SpatialScaleMap bounds the operator norms controlling the spatial increment r+u. Fresh slot build and axiom audit passed (propext, Classical.choice, Quot.sound). Default heartbeats.

### 2026-12-30 15:25 UTC — State the primitive regularity and three velocity bounds jointly

Part B, M3.MarkHyp. mthree_primitive_jets packages measurability, boundedness and the three mixed velocity estimates. Fresh slot build and axiom audit passed (propext, Classical.choice, Quot.sound). Default heartbeats.

### 2026-12-30 15:25 UTC — Preserve the position gain after rescaling launch increments

Part B, M3.SpatialScale. mthree_spatial_scale_jets bounds the rescaled phase jets by 8C and the position jets by 13C(r+u) through order three. Fresh slot build and axiom audit passed (propext, Classical.choice, Quot.sound). Default heartbeats.

### 2026-12-30 15:25 UTC — Convert each integrated jet to the common moment envelope

Part B, M3.MajorTime. mthree_major_scale hf hΦ hC hr hrh hh1 hs x y k costs (2h/r)^k for order k+1, uniformly through u=0. Fresh slot build and axiom audit passed (propext, Classical.choice, Quot.sound). Default heartbeats.

### 2026-12-30 15:25 UTC — Integrate uniformly controlled derivatives of the flow

Part B, M3.FlowIntegral. mthree_flow_integral_norm transports uniform derivative bounds through a time integral. Fresh slot build and axiom audit passed (propext, Classical.choice, Quot.sound). Default heartbeats.

### 2026-12-30 15:28 UTC — Obtain jointly continuous flow jets on the full time strip

Part B, M3.FlowUniform. mthree_flow_uniform hα hf hΦ hm gives arbitrary finite order and uniform positive-order bounds. Fresh slot build and axiom audit passed (propext, Classical.choice, Quot.sound). Default heartbeats.

### 2026-12-30 15:29 UTC — Restrict phase jets to velocity slices

Part B, M3.FlowSlice. mthree_flow_slice controls the velocity jets of any fixed linear projection. Fresh slot build and axiom audit passed (propext, Classical.choice, Quot.sound). Default heartbeats.

### 2026-12-30 15:30 UTC — Gain elapsed time in the position jets

Part B, M3.FlowPosition. mthree_flow_position hα hf hΦ hm obtains the u factor in all positive velocity orders through m. This is sufficient for the master bound. Fresh slot build and axiom audit passed (propext, Classical.choice, Quot.sound). Default heartbeats.

### 2026-12-30 15:31 UTC — Prove the pointwise bound for both transported velocity marks

Part B, M3.FlowShell. mthree_flow_shell_jets hα hf hΦ hχ controls orders zero to three on the actual Vlasov frame, retaining the visit indicator and centring term. Fresh slot build and axiom audit passed (propext, Classical.choice, Quot.sound). Default heartbeats.

### 2026-12-30 15:31 UTC — Transfer the velocity jet bound to clamped time

Part B, M3.VelocityBound. mthree_velocity_bound_actual hα hf hΦ hχ applies to the literal micClamp integrand on the whole triangular averaging interval. Fresh slot build and axiom audit passed (propext, Classical.choice, Quot.sound). Default heartbeats.

### 2026-12-30 15:32 UTC — Specify the conditional spatial input

Part B, M3.SpatialHyp. mthree_spatial_pointwise separates the mixed position and velocity bounds from moment transfer. Fresh slot build and axiom audit passed (propext, Classical.choice, Quot.sound). Default heartbeats.

### 2026-12-30 15:33 UTC — Recover physical spatial jets from scaled jets

Part B, M3.SpatialScaleBack. mthree_spatial_scale_back divides the first spatial derivative and its velocity derivative by the same length. Fresh slot build and axiom audit passed (propext, Classical.choice, Quot.sound). Default heartbeats.

### 2026-12-30 15:33 UTC — Derive conditional mixed shell estimates from flow jets

Part B, M3.SpatialScaleShell. mthree_spatial_flow_shell_of_jets uses the positive-order flow estimates and the u gain for velocity derivatives of the position. Fresh slot build and axiom audit passed (propext, Classical.choice, Quot.sound). Default heartbeats.

### 2026-12-30 15:34 UTC — Control the mixed derivatives of the actual transported shell

Part B, M3.SpatialScaleFlow. mthree_spatial_flow_shell hα hf hχ hΦ supplies the spatial envelope and the mixed bound with factor 2h/r. Fresh slot build and axiom audit passed (propext, Classical.choice, Quot.sound). Default heartbeats.

### 2026-12-30 15:36 UTC — Differentiate the triangular time integral in position

Part B, M3.SpatialDerivative. mthree_spatial_derivative applies the first Taylor coefficient isometry to exchange differentiation and averaging. Fresh slot build and axiom audit passed (propext, Classical.choice, Quot.sound). Default heartbeats.

### 2026-12-30 15:36 UTC — Specify the conditional drift input for moment transfer

Part B, M3.DriftHyp. mthree_drift_pointwise retains the initial kernel term in addition to the averaged velocity jets. Fresh slot build and axiom audit passed (propext, Classical.choice, Quot.sound). Default heartbeats.

### 2026-12-30 15:37 UTC — Bound the time integral of the spatial majorant

Part B, M3.SpatialTime. mthree_spatial_time gives a uniform cap, interval integrability and the h times cap estimate. Fresh slot build and axiom audit passed (propext, Classical.choice, Quot.sound). Default heartbeats.

### 2026-12-30 15:37 UTC — Establish uniform bounds for the marked derivatives

Part B, M3.MarkUniform. The estimates apply to the base mark and the opposite mark with the same envelope. Fresh slot build and axiom audit passed (propext, Classical.choice, Quot.sound). Default heartbeats.

### 2026-12-30 15:37 UTC — Integrate conditional velocity jets for the primitive and drift

Part B, M3.VelocityIntegrals. mthree_velocity_integrals hf hα hΦ hχ hC hvel hr hrh hh1 hs x y retains all three orders, including the drift endpoint. The preceding MarkUniform result is conditional on the primitive jets. Fresh slot build and axiom audit passed (propext, Classical.choice, Quot.sound). maxHeartbeats 250000.

### 2026-12-30 15:37 UTC — Transfer conditional spatial and mixed jets to a triangular average

Part B, M3.SpatialIntegral. mthree_spatial_integral obtains C¹ velocity regularity of the spatial derivative with the integrated envelope and its mixed multiple. Fresh slot build and axiom audit passed (propext, Classical.choice, Quot.sound). Default heartbeats.

### 2026-12-30 15:38 UTC — Prove the primitive jet package for the actual Vlasov frame

Part B, M3.VelocityPrimitive. mthree_primitive_jets_actual hα hf hΦ hχ provides all velocity derivatives through order three, joint measurability and the uniform caps required for both choices of mark. Fresh slot build and axiom audit passed (propext, Classical.choice, Quot.sound). Default heartbeats.

### 2026-12-30 15:38 UTC — Derive the conditional drift input from the velocity bound

Part B, M3.IntegralDrift. mthree_drift_pointwise_of_velocity hb hα hΦ hχ hC hv retains the initial kernel term in the h⁻¹ average. Fresh slot build and axiom audit passed (propext, Classical.choice, Quot.sound). Default heartbeats.

### 2026-12-30 15:39 UTC — Keep the explicit correction in the conditional N9 theorem

Part B, M3.ExplicitRaw. mthree_explicit_raw hf hframe K sc scData χ S hS raw proves all seven estimates for the same truncated observable as a function of the raw certificate. Fresh slot build and axiom audit passed (propext, Classical.choice, Quot.sound). maxHeartbeats 790000.

### 2026-12-30 15:40 UTC — Define the time gate and predicted pair sums for E0

Part B, Cut.CutDefs. cutPredictedSymbol accepts a general symbol. cutL, cutP and cutA keep the strict-pair convention and do not depend on transcost. Fresh slot build and axiom audit passed (propext, Classical.choice, Quot.sound). Default heartbeats.

### 2026-12-30 15:40 UTC — Prove joint regularity of the guarded midpoint correction

Part B, M3.Correction. mthree_correction_smooth δ hα hf hΦ hχ hsc applies to the guarded pair and triple terms with the exact N9 truncation. Fresh slot build and axiom audit passed (propext, Classical.choice, Quot.sound). Default heartbeats.

### 2026-12-30 15:41 UTC — Establish conditional E9 locality through the time derivative

Part B, Cut.SymbolHistory. cut_history_local hL data P S hs hf ha r hr takes any local formula with a strict time margin. The comparison inputs need no regularity and the conclusion holds on every configuration. Fresh slot build and axiom audit passed (propext, Classical.choice, Quot.sound). Default heartbeats.

### 2026-12-30 15:41 UTC — Prove the spatial and mixed derivative estimates for the actual primitive

Part B, M3.SpatialActual. mthree_spatial_actual hα hf hΦ hχ gives differentiability, measurability, all uniform caps and integrated spatial envelopes without further hypotheses. Fresh slot build and axiom audit passed (propext, Classical.choice, Quot.sound). maxHeartbeats 500000.

### 2026-12-30 15:41 UTC — Retain the uniform threshold in the conditional physical certificate

Part B, M3.ExplicitGate. mthree_explicit_gate records the common threshold, valid scales and both guarded raw observables in the N9 certificate. Fresh slot build and axiom audit passed (propext, Classical.choice, Quot.sound). maxHeartbeats 790000.

### 2026-12-30 15:41 UTC — Prove locality of the correction on admissible histories

Part B, M3.CorrectionLocal. mthree_correction_local δ hf hΦ hΨ hsc hs he needs equality only on [s,s+max(h,L)], with fixed guard and scales. Fresh slot build and axiom audit passed (propext, Classical.choice, Quot.sound). Default heartbeats.

### 2026-12-30 15:43 UTC — Extend the correction to arbitrary profile histories

Part B, M3.Observed. mthree_observed_eq recovers the explicit formula on the profile interval. mthree_observed_local gives equality of the value and transport derivative with strict margin, without any comparison regularity. Fresh slot build and axiom audit passed (propext, Classical.choice, Quot.sound). Default heartbeats.

### 2026-12-30 15:43 UTC — Conditional E0 measurability and smoothness of predicted pair sums

Part B, Cut.CutRegularity. cut_measurable_P, cut_measurable_A and cut_smooth_P_conditional use the corresponding joint hypotheses on the integrand. Fresh slot build and axiom audit passed (propext, Classical.choice, Quot.sound). Default heartbeats.

### 2026-12-30 15:43 UTC — Obtain conditional E0 transport differentiability

Part B, Cut.CutTransport. cut_transport_P_conditional transfers integrand regularity to the predicted pair correction. Fresh slot build and axiom audit passed (propext, Classical.choice, Quot.sound). Default heartbeats.

### 2026-12-30 15:44 UTC — Prove conditional repeated-pair estimates for a finite shell sum

Part B, Cut.CutRepeatShell. cut_repeat_shell_conditional combines shell bounds, a mean estimate and the exceptional-set contribution. Fresh slot build and axiom audit passed (propext, Classical.choice, Quot.sound). Default heartbeats.

### 2026-12-30 15:44 UTC — Pass conditional repeated-pair estimates to StarBound

Part B, Cut.CutRepeatStar. cut_repeat_star_conditional transfers the finite-shell estimate given the shell and exceptional-set bounds. Fresh slot build and axiom audit passed (propext, Classical.choice, Quot.sound). Default heartbeats.

### 2026-12-30 15:44 UTC — Control the switch minimizer and spatial shell volume

Part B, Cut.SwitchGeom. cut_switchMinimizer_mul_norm_le and cut_switch_shell_volume give geometric bounds with the actual scales. Fresh slot build and axiom audit passed (propext, Classical.choice, Quot.sound). Default heartbeats.

### 2026-12-30 15:45 UTC — Bound the far part of the switch shell

Part B, Cut.SwitchShell. cut_switch_outer_shell bounds the kernel contribution outside the near region. Fresh slot build and axiom audit passed (propext, Classical.choice, Quot.sound). Default heartbeats.

### 2026-12-30 15:45 UTC — Compute the exact power loss in E8a

Part B, Cut.TruncPower. cut_trunc_power hN A B η hA gives exponent 32η−31/100 at threshold N^(-1/200). Fresh slot build and axiom audit passed (propext, Classical.choice, Quot.sound). Default heartbeats.

### 2026-12-30 15:45 UTC — Prove conditional E8a truncation from the two moment bounds

Part B, Cut.Truncation. cut_truncation_conditional uses the 64th norm and initial second norm. It keeps transport differentiability, measurability, the uniform bound and MicroIntegrable. Fresh slot build and axiom audit passed (propext, Classical.choice, Quot.sound). Default heartbeats.

### 2026-12-30 15:45 UTC — Bound the force on the near switch ball

Part B, Cut.SwitchNear. cut_switch_near_ball uses α<3 to integrate the singular radial kernel. Fresh slot build and axiom audit passed (propext, Classical.choice, Quot.sound). Default heartbeats.

### 2026-12-30 15:45 UTC — Sum the near and far bounds for the switch

Part B, Cut.SwitchSum. cut_switch_sum combines the near estimate with the finite dyadic annuli. Fresh slot build and axiom audit passed (propext, Classical.choice, Quot.sound). Default heartbeats.

### 2026-12-30 15:46 UTC — Transfer the weighted first switch mean to the Vlasov law

Part B, Cut.SwitchMean. cut_switch_mean retains the factor involving the velocity of the fixed mark. Fresh slot build and axiom audit passed (propext, Classical.choice, Quot.sound). Default heartbeats.

### 2026-12-30 15:47 UTC — Construct the conditional explicit midpoint certificate

Part B, M3.ExplicitCertificate. mthree_explicit_certificate retains the common guard and exact correction. Inputs are the Z, T, E₂ and remaining raw residual estimates. Fresh slot build and axiom audit passed (propext, Classical.choice, Quot.sound). maxHeartbeats 790000.

### 2026-12-30 15:47 UTC — Control the two-visit product remainder

Part B, Cut.TwoVisitProduct. cut_twoVisit_product bounds the nonlinear remainder by half the ordered distinct-pair sum. Fresh slot build and axiom audit passed (propext, Classical.choice, Quot.sound). Default heartbeats.

### 2026-12-30 15:47 UTC — Bound the conditional E1 exceptional-set contribution

Part B, Cut.CutRepeatTail. cut_repeat_tail_conditional uses an arbitrary-power deletion bound and a polynomial envelope. Fresh slot build and axiom audit passed (propext, Classical.choice, Quot.sound). Default heartbeats.

### 2026-12-30 15:48 UTC — Prove joint measurability of the actual predicted paths

Part B, Cut.CutPathMeas. cut_meas_predictedPath propagates joint measurability through the finite prediction recursion. Fresh slot build and axiom audit passed (propext, Classical.choice, Quot.sound). Default heartbeats.

### 2026-12-30 15:48 UTC — Prove the insertion identity for ordered disjoint blocks

Part B, Cut.Packing. cut_pack_insert counts each position of the new block and leaves the signed packing on its complement. Fresh slot build and axiom audit passed (propext, Classical.choice, Quot.sound). Default heartbeats.

### 2026-12-30 15:48 UTC — Charge each intersecting pair to a common label

Part B, Cut.BlockMass. cut_pair_charge bounds the double sum by J, and cut_neighbours_le gives the 3√J bound for a single block. Fresh slot build and axiom audit passed (propext, Classical.choice, Quot.sound). Default heartbeats.

### 2026-12-30 15:49 UTC — Specialize the conditional E1 bound to predicted symbols

Part B, Cut.CutRepeatPrediction. The prediction repeat estimate in productLaw retains the shell good-set bounds and high-power deletion hypotheses. Fresh slot build and axiom audit passed (propext, Classical.choice, Quot.sound). Default heartbeats.

### 2026-12-30 15:49 UTC — Prove conditional symmetry of the predicted pair sum

Part B, Cut.CutSymmetry. cut_P_symmetric_conditional uses exchange symmetry and relabelling equivariance of the pair multiplier. Fresh slot build and axiom audit passed (propext, Classical.choice, Quot.sound). Default heartbeats.

### 2026-12-30 15:49 UTC — Bound the conditional cost of deleting intersecting blocks

Part B, Cut.PackDelete. cut_pack_delete uses a uniform bound on the signed remaining packings after one further selection. Fresh slot build and axiom audit passed (propext, Classical.choice, Quot.sound). Default heartbeats.

### 2026-12-30 15:49 UTC — Prove the differential form of the two-visit product estimate

Part B, Cut.TwoVisitDerivative. cut_twoVisit_fderiv uses the ordered distinct-pair sum to control a directional derivative. Fresh slot build and axiom audit passed (propext, Classical.choice, Quot.sound). Default heartbeats.

### 2026-12-30 15:49 UTC — Apply the two-visit bound to the actual pair switch

Part B, Cut.TwoVisitSwitch. cut_twoVisit_switch and cut_twoVisit_switch_fderiv give the product and differential estimates. Fresh slot build and axiom audit passed (propext, Classical.choice, Quot.sound). Default heartbeats.

### 2026-12-30 15:49 UTC — Separate repeated and distinct labels in the visit sum

Part B, Cut.TwoVisitGrouping. cut_twoVisit_group separates the competing marks in any additive commutative monoid. Fresh slot build and axiom audit passed (propext, Classical.choice, Quot.sound). Default heartbeats.

### 2026-12-30 15:49 UTC — Count the competing labels in the two-visit sum

Part B, Cut.TwoVisitCount. cut_twoVisit_count records the multiplicities needed for E4. Fresh slot build and axiom audit passed (propext, Classical.choice, Quot.sound). Default heartbeats.

### 2026-12-30 15:49 UTC — Split the two-visit block into nonnegative pieces

Part B, Cut.TwoVisitBlock. cut_twoVisit_block_split and cut_twoVisit_block_ofReal pass the decomposition to nonnegative integrands. Fresh slot build and axiom audit passed (propext, Classical.choice, Quot.sound). Default heartbeats.

### 2026-12-30 15:50 UTC — Control the radial power in the weighted switch estimate

Part B, Cut.SwitchPower. cut_switch_shell_power combines the dyadic estimate with the radius weight. Fresh slot build and axiom audit passed (propext, Classical.choice, Quot.sound). Default heartbeats.

### 2026-12-30 15:50 UTC — Bound the velocity weight on switch support

Part B, Cut.SwitchSpeed. cut_switch_speed_weight uses the scale row and the geometric support restriction. Fresh slot build and axiom audit passed (propext, Classical.choice, Quot.sound). Default heartbeats.

### 2026-12-30 15:52 UTC — Prove joint measurability of the predicted symbol

Part B, Cut.CutSymbolMeas. cut_meas_predictedSymbol uses the measurable predicted paths for a general symbol. Fresh slot build and axiom audit passed (propext, Classical.choice, Quot.sound). Default heartbeats.

### 2026-12-30 15:52 UTC — Bound the conditional recurrence error by the incident square sum

Part B, Cut.PackRecurrence. cut_pack_recur uses only the lower-order signed packing bound and the size of a block. Fresh slot build and axiom audit passed (propext, Classical.choice, Quot.sound). Default heartbeats.

### 2026-12-30 15:52 UTC — Bound all orders of the signed packing

Part B, Cut.PackBound. cut_pack_bound n gives one constant independent of the number of blocks, the weights and the label space. Fresh slot build and axiom audit passed (propext, Classical.choice, Quot.sound). Default heartbeats.

### 2026-12-30 15:52 UTC — Control the intersection error at every order

Part B, Cut.PackError. cut_pack_error n controls the difference between the disjoint sum and the signed power at order n+2 by C times J times (|S|+√J)^n. Fresh slot build and axiom audit passed (propext, Classical.choice, Quot.sound). Default heartbeats.

### 2026-12-30 15:53 UTC — Prove conditional measurability of the switched pair multiplier

Part B, Cut.CutSwitchMeas. Cutoff measurability suffices for the joint switch construction. Fresh slot build and axiom audit passed (propext, Classical.choice, Quot.sound). Default heartbeats.

### 2026-12-30 15:53 UTC — Sum the conditional two-visit means

Part B, Cut.TwoVisitMean. cut_twoVisit_mean uses explicit separate hypotheses for the three-label and four-label terms. Fresh slot build and axiom audit passed (propext, Classical.choice, Quot.sound). Default heartbeats.

### 2026-12-30 15:53 UTC — Normalize the E4 two-visit estimate

Part B, Cut.TwoVisitScale. cut_twoVisit_normalization records the scale arithmetic for the competing pairs. Fresh slot build and axiom audit passed (propext, Classical.choice, Quot.sound). Default heartbeats.

### 2026-12-30 15:56 UTC — Team C status by numbered job

Verified status on team-c/main. “Closed” means the actual Lean module and standard axiom audit passed here. An extracted-definition test alone does not count. Team A’s integration rebuild is separate.

| Job and conjunct | Status | Exact result or remaining dependency |
|---|---|---|
| C1 phase regularity, measurability, bounds through order 3 | Closed | mthree_flow_uniform and mthree_flow_jets on the Vlasov frame. |
| C1 velocity jets of position | Closed for M3 | mthree_flow_position gives O(u) at all three orders. The sharper first-order u·Id remainder and orders 2–3 of size O(u²) are open. |
| C2 kernel, both marks, centring fields | Closed for score | mthree_point_shell_jets, mthree_flow_shell_jets, mthree_velocity_bound_actual. The additive centring term is retained off the shell. |
| C3 base | Open at official import | mthree_base_conditional passed against extracted Mid definitions. Its only extra input is supplied by mthree_primitive_jets_actual. |
| C3 marked, both values | Open at official import | Same status for mthree_marked_conditional, both sourceJ values. |
| C4 spatial, mixed, uniform caps | Closed pointwise and numerical | mthree_spatial_actual and mthree_spatial_rows. Final MidSpatialM3Rows wrapper awaits the Mid import. |
| C4 drift, including the initial term | Closed pointwise and numerical | mthree_drift_pointwise_of_velocity applied to mthree_velocity_bound_actual, plus mthree_drift_rows. Final MidDriftM3Rows wrapper awaits the Mid import. |
| C5 inner, both values | Open at official import | mthree_inner_conditional passed the extracted test with the C3 input. |
| C5 outer, both values | Open at official import | mthree_outer_conditional passed the extracted test with the C3 input and exact centring. |
| C6 weighted gradient and marked derivative | Closed numerical | mthree_weighted_absorb and mthree_mark_uniform_conditional with mthree_primitive_jets_actual. The extra derivative costs 2h/r. |
| C6 MidResidualM3Data and frozen lemma_mid | Open | Assembly written. Waiting for the six native Mid row wrappers and subsequent verification. No change to Estimates/Mid. |
| mthree_mid_strong score, explicit formula and guard | Closed construction | mthree_correction and mthree_explicit_gate with the threshold of the certificate. |
| Symmetry, measurability, transport differentiability, MicroIntegrable | Conditional, each | mthree_explicit_raw proves all four for MidRawCertificate. The physical version mthree_explicit_certificate takes the uniform Z, W, second-error and raw residual estimates. |
| Little-power sup bound, first moment, residual moment | Conditional, each | Same certificate, same witness for all seven conclusions. Removing the physical inputs by MidResidualM3Data is pending. |
| Joint C¹ | Closed for score | mthree_correction_smooth takes MidPhysicalScales for N above the guard. The gate supplies this. |
| Locality of value and transport derivative | Closed for score | mthree_observed_eq and mthree_observed_local. The second profile may be arbitrary. The derivative needs max(h,L) strictly below the comparison horizon. |
| General symbol with derivative bounds through order three | Open | Need the separately centred symbol version of the shell, moment and physical correction estimates and the rapid-tail reduction. |
| S8 first switch mean | Closed | cut_switch_mean with the velocity weight. |
| S8 derivative times force | Open | Near ball, far annuli and small-speed integral proved. The sharp derivative and final weighted integral remain. |
| E0 | Conditional | Measurability of the predicted path and multiplier proved. cut_P_symmetric_conditional uses pair symmetry and equivariance. cut_transport_P_conditional needs joint C¹ of the integrand. |
| E1 | Conditional | cut_repeat_star_conditional needs shell duration, mean and bad-set bounds. Team B through bfa7053b2 is merged. prediction_good_probability_row is fixed-s. Its uniform use still needs checking. |
| E2 triangle | Open | All three geometric cases remain. |
| E3 switch cost | Open | Needs the space-time transcost estimate and derivative contributions. |
| E4 two visits | Conditional | Product and directional remainders proved. Need tree and triangle means h R_*^(1+d) M² and h R_*^(1+d) M Dtri for the unsigned blocks. |
| E5 triple | Open | The triple table is not proved. |
| E6 pair size and transport assembly | Open | Need repeated pair, tree, two-pair sign and the integrated E3–E5 errors. |
| E7a combinatorics | Closed | cut_pow64_le gives the Young-reduced bound by twice the signed disjoint sum plus K J^32 uniformly in the label and block spaces. |
| E7b and E7c | Open | Need signed disjoint integral from lemma_sign, forest bound on J^32 and the positive two-visit remainder. |
| E8a | Conditional | cut_truncation_conditional takes the raw regularity, integrability and residual estimate, the 64th norm ≤ A N^(η−.03) and the initial second norm ≤ B N^.49. Loss B A^32 N^(32η−.31). |
| E8b–d | Open | Discard, Coulomb and upper subcritical shell assembly remain. |
| E9 | Conditional locality only | cut_history_local proves the last clause for a local formula with a strict margin. The general-symbol correction and estimates remain open. |

### 2026-12-30 16:09 UTC — C1–C6 and frozen lemma_mid closed for the score

Import RieszChaos.ProofsB.M3.Frozen. Exact closing term `ProofsB.mthree_lemma_mid hα1 hα2 hf K sc scData hd χ hχ S hS` (f183e46f9). All six fields follow from `mthree_residual_data scData hα hα2 hd hf hframe hχ` (f5df6a58b). C1 sharpened to the requested quadratic remainder. The score version `mthree_mid_strong` retains the formula, joint C¹ and recovery by an arbitrary-history extension, with transport locality from `mthree_observed_local` under strict margin. Independent exact-target test and post-merge combined imports passed, only propext, Classical.choice and Quot.sound. The separately centred general-symbol version is open.

### 2026-12-30 16:12 UTC — Team C session summary and status of the microscopic estimates

Combined import of all 164 modules and 301 declaration audits passed after the merge of 8c02c360d. The only axioms found were propext, Classical.choice and Quot.sound. The independent copied-target test for lemma_mid also passed. This updates the 15:56 table.

| Job | Status | Result or precise remaining inputs |
|---|---|---|
| C1 regularity, measurability and three derivatives | Closed | mthree_flow_uniform, mthree_flow_jets and the quadratic remainder in mthree_flow_position_sharp. |
| C2 kernel, both marks and centring | Closed for score | mthree_point_shell_jets, mthree_flow_shell_jets and mthree_velocity_bound_actual retain the off-shell centring term. |
| C3 base and both marked cases | Closed | mthree_primitive_jets_actual supplies the input to mthree_base_conditional and mthree_marked_conditional. |
| C4 spatial, mixed and uniform caps | Closed | mthree_spatial_m3_of_pointwise applied to mthree_spatial_actual. |
| C4 drift and initial term | Closed | mthree_drift_m3_of_pointwise with the velocity bound. |
| C5 inner and outer, both marks | Closed | mthree_inner_conditional and mthree_outer_conditional applied to mthree_primitive_jets_actual. |
| C6 weighted gradient and marked derivative | Closed | mthree_weighted_absorb and mthree_mark_uniform_conditional. |
| C6 all six fields and frozen statement | Closed | mthree_residual_data at f5df6a58b and mthree_lemma_mid at f183e46f9. No extra inputs. |
| Strong score, formula and guard | Closed | mthree_mid_strong at 8e4908c33 with mthree_correction. |
| Symmetry, measurability, transport differentiability and MicroIntegrable | Closed for score | First four clauses for the same explicit correction. |
| Little-power sup bound, first moment and residual moment | Closed for score | Last three clauses with the physical inputs discharged. |
| Joint C¹ and locality of values and derivatives | Closed for score | mthree_observed_eq and mthree_observed_local allow an arbitrary comparison history. Derivative locality requires a strict margin. |
| General symbol | Open | Need separately centred derivative and moment estimates and a rapid-tail reduction. |
| S8 | Closed at the relative-velocity cutoff | cut_switch_mean, cut_switch_weighted_mean, cut_switch_second_weighted_mean. The two force-weighted estimates use relative speed at most 2 N^min(η,1/20) and retain 1+‖v_i‖. |
| E0 | Conditional | Actual path, switched symbol and integrals measurable. Symmetry requires raw equivariance and pair exchange. Transport requires joint C¹ of the integrand. |
| E1 | Conditional | cut_repeat_score_conditional now takes only the good-event second moment beyond the profile, row, frame and cutoff hypotheses. Uses prediction_good_probability_row at fixed s. Need directional stability on active visits and a chart density bound to apply the proved caps and means, and uniformity in s. |
| E2 | Open | All three triangle cases. |
| E3 | Open | Needs the space-time transcost estimate and switch derivative contributions. |
| E4 | Conditional | cut_twoVisit_switch_fderiv and product expansion closed. cut_twoVisit_estimate and cut_twoVisit_l1 need measurable errors, pointwise majorization and the tree and triangle means h R_*^(1+d) M² and h R_*^(1+d) M Dtri. |
| E5 | Open | Triple table. |
| E6 | Conditional | cut_uncut_pair_size_conditional takes cut_pair_size_input for tapered and plain. Repeated and tree moments plus integrability required. Disjoint estimate cut_sign_pair_size_conditional uses exact lemma_sign and joint time-square integrability. Transport assembly open. |
| E7a | Closed | cut_pow64_le bounds the Young-reduced sum by twice the signed disjoint sum plus K J^32. |
| E7b | Conditional | cut_sign_pack_conditional uses cut_sign_input (exact lemma_sign), valid multipliers, homogeneous block count and joint integrability on the time cube. |
| E7c | Open | Need incident J^32 and positive remainder forest bounds. cut_moment_integral_conditional supplies the signed reduction. |
| E8a | Conditional | cut_truncation_conditional takes raw transport regularity, integrability and residual bound plus 64th norm ≤ A N^(η−.03) and source second norm ≤ B N^.49. Cost B A^32 N^(32η−.31). |
| E8b | Closed arithmetic | cut_discard_scale proves all three powers for both rows with .008 margin. Analytic projection and small-speed bounds open. |
| E8c–d | Open | Coulomb and upper subcritical assembly. |
| E9 | Conditional locality only | cut_history_local gives the last clause for history-based corrections with strict margin. General symbol estimates and rapid-tail reduction remain open. |

### 2026-12-30 20:38 UTC — Skeleton and handover of the varying-density case

First push was already current at a2484bb23. Merged main. Cut/CutMicroRows, CutMicroEnd and CutMicroOfSign at 55b51b755 compile. Independent audit checked the frozen signatures and the six E5 powers. The corrected testedVariationTs uses the start-time derivative. Only propext, Classical.choice and Quot.sound. The theorem is conditional. The score-only inputs cannot be applied directly to another symbol. The transfers to cut_signed_rows and cut_transport_rows are explicit obligations. The E5 and E7 proofs need joint forest versions of the isolated E1 and E2 bounds. Symbol midpoint locality asks for h/4 to retain a strict margin at the upper endpoint.

20:36 handover to D. No files in Zero or ZeroSub were changed. The only mixture work is the CutMixture alternative of CutTrial. The law, symbol and generating flow are separate, and this alternative accepts a varying score and a flat generating profile. Polynomial parameter estimates and assembly for the family remain to be supplied. D can reuse the estimate for cut_clipped through cut_E8a.

### 2026-12-30 20:46 UTC — Uniform score families for Team D and audit of E2 and E7

CutMixture now takes α and the third regime starts at shortProofThreshold. Import RieszChaos.ProofsB.Cut.CutMicroOfSign. Both cut_micro_mixture and cut_micro_of_sign checked at d2032d85d with propext, Classical.choice and Quot.sound. The first returns cut_zov (the entire ZovMicro body) and cut_upper_family. Apply either to Or.inr ⟨hT,g,Φ,hMix,hFlow⟩, with hMix : CutMixture α T g Φ F and hFlow for the clamped field. The two score assemblies h8c and h8d are shared, with law F N in the centring, score, integrals and error for each N. The clip step h8a is discharged. The assemblies themselves are pending.

Audit of the ranges. In E4 every remainder carries η or mη′, supported on u ≥ 20m. In E7 the unsigned remainder also carries η, so its first triangle has the required offset. The unswitched pair and linear triple incident forests require no triangle gain. A repeated prediction can be bounded over the full window by positivity, but its joint estimate with attached edges must be proved as well. The pointwise E1 and E2 expectations by themselves do not imply those joint estimates. For the one-prediction E2 clause one may take the dummy v=u. For signed rows, cut_sign_input chooses C and N₁ before N, blocks, s and u. KΘ=1, NΘ=0 suffice for the normalized multipliers. Restoring their common bound costs its r-th power, r≤64.

### 2026-12-30 20:57 UTC — E2 triangle geometry and the joint chart needed for forest estimates

E2. TriGeometry, TriBallistic, TriRadius, TriVolume, TriTubeShell, TriRadial, TriTubeEstimate and TriConfigurations are checked. Both distinct configurations and the repeated switch have the geometric implications. The singular integral has factor θ^(3−4p). The predicted implication assumes the position comparison on PredictionGoodRow. E2 integration is open.

Joint forest question (TeX 1460–1475, PLAN-SIGN C1). Is Team B proving a simultaneous chart on the one-row event for the forest in its signed estimate? Specifically, at fixed velocities, roots and untested marks, the reduced map taking the non-root positions to the predicted relative positions must be injective on the good set with absolute determinant bounded below uniformly. E2 needs (x_j,x_k) ↦ (Y_ij(u),Y_ik(v)) or (Y_ij(u),x_k). The cross-label derivatives of both predictions matter. A single conditioned edge estimate does not suffice because changing the second initial mark also changes the first prediction. We need control of those derivatives on a segment between good preimages at distance O(b′), and the analogous one-row bound under the mixture law. Can the same neighborhood estimates be exposed for both uses?

C6. cut_joint_tree_moment retains an arbitrary seed under simultaneous pushforward domination. TreeChart supplies the abstract injection, determinant and conditional area steps. TreePair and TreePairTime prove the two-prediction radial bound and the offset integral given a joint chart. These functions separate the field, law and symbol. The actual chart application remains open. No changes to CutTrial or TrialTransfer. The E1, E2, E4–E7 users will need the common joint estimate. No files in Team D's directories changed. Standard axioms only.

### 2026-12-30 21:25 UTC — One-row inverse, mixed chart and reduced skeleton

The one-row chart is proved for a BaseProfile generating field. `cut_chart_inverse` controls spatial increments on the good locus by 4 times the output distance, independent of n ≥ 1, s, and both offsets. `cut_chart_spatial` gives Haar density 64 for the actual relative position. `cut_chart_mixed` proves the requested (Y_ij(u), x_k) chart at fixed root, velocities and spectators. It uses Fubini in x_k, so the dependence of Y on k is retained. `cut_chart_actual_ball` gives the uniform cubic bound including an integrable velocity envelope. C6 is doing (Y_ij(u),Y_ik(v)), with the two-path `cut_chart_update` and `cut_tree_scaled_force_integral`. The proof uses finite differences at good endpoints. TreeChart, TreeJoint and TreeMoment remain stable for Team E. We will need the independent-path Lipschitz and remainder bounds of SgcPath in place of BaseProfile for mixture trials.

The new skeleton has h3 (one switch edge), h4 (four-label tree only), h5d and h5r (distinct and repeated forests), h6a (incident tree only). The late offset range of E2 suffices for the diagonal of E4 and the three-label distinct row of E5. E1 supplies both the repeated pair in E6a and joint integrability at six labels. Exact normalizations in E5 and E6a have been checked. Lean slot and standard-axiom checks passed.

### 2026-12-30 21:30 UTC — Joint product-law chart proved for BaseProfile generating fields

`Cut/ChartTrial.lean`, theorem `cut_chart_trial`, now proves all three joint-law comparisons requested at 21:06 for a BaseProfile generating field, with the actual law F N, its velocity envelope W, and both offsets uniform on [0,h]. The constant for (Y_ij(u),Y_ik(t)) is 4096 and the one for (Y_ij(u),x_k) is 64. Both keep the root law and both satellite velocity weights. The chart control holds between arbitrary good endpoints, via `cut_chart_star`, `cut_chart_mixed` and the two-configuration integral recurrence. No assumption of conditional independence of predictions. `TreePreimageForest` supplies the preimage bound for a finite forest. This leaves the SgcPath version for a field with zeros and the assembly of the triangle weights, truncation and tails. All proofs incl. chart lifting slot-built and axiom-audited.

### 2026-12-30 21:50 UTC — Finite-label resampling and attached velocity integrals

The collective position estimate is now reduced to the simultaneous chart for fixed velocities. Cut/ForestSection and ForestResample freeze depth-zero labels and resample all moving labels under the product law. ForestProduct, ForestIntegral, ForestLaw and ForestMoment integrate an arbitrary majorant through that chart. ForestDepth gives a dimension-independent inverse constant 2·4^m for a forest of depth m given the increment bound. ForestVisit, ForestSpeed, ForestSeed and ForestAttached treat a prediction with any number of attached visits. Each visit retains the singular weight ρ^(-2p) until the velocity integral. This pays a factor O((1+V)M) per attached visit at relative-speed cutoff V. The estimates separate law, field and symbol. Team E may import these modules individually. I am checking the actual predictor version of the finite-family chart. The previous one- and two-edge law bounds remain available in ChartTrial.

E1 now has the shell estimate for the good truncated law (6ba456467), with tails and ordinary-score assembly being rechecked after the main merge. E2 has the local-symbol bound and the implication from the good and discarded integrals. C6 has verified the E7c connected-component powers, including the equality-pattern count and assignment factors. No frozen changes. Still working on the open inputs in cut_micro_of_sign.

### 2026-12-30 21:57 UTC — Finite-family inverse and density available for Team E

The finite chart requested by Team E is proved. In Cut/ForestInverse (c2980f5ed), cut_forest_inverse is uniform for every finite label type and every assignment of depth at most m, prediction offsets in [0,h] or initial-position edges, fixed roots and fixed velocities. Its constant is 2·4^m, independent of N, n, offsets and s. ForestDensity (e6de4f898) applies it to the actual predictor and weighted Haar measure. The position coordinates are child minus parent with the prediction ordered (child,parent). The current assumption on the generating field is BaseProfile. This is sufficient for ordinary score and general symbol trials. It remains to transfer the path estimates to a field with zeros via Team E.

E2 now has the actual distinct, repeated and mixed bounds given their charts and geometric support, with the ordinary velocity envelope and chart supplied separately. The checkout through e6de4f898 needs RepOrdinaryTrial for TreeIncidentScore. That file has passed the isolated check and is in the current incremental rebuild, so please wait for its commit before taking this batch. All other imports checked present.

### 2026-12-30 22:07 UTC — Mixture threshold removed in 9be6f0c1a

The single commit 9be6f0c1a implements the 22:04 order for Teams B, D and E. CutTrial.regime now opens on the mixture side as ⟨hm,ha⟩. The family statements cut_upper_family and cut_E8d take no lower threshold. The newly narrowed cut_E1_mixture needs none either. The original cut_upper conclusion and all frozen statements are unchanged. All six directly affected modules passed an isolated Lean rebuild and axiom audit. The larger reverse dependency rebuild is running.

The import of RepOrdinaryTrial for TreeIncidentScore is present as of 870954aae. The earlier common rebuild (765 modules including the audit file) passed all 335 printed dependencies with only the three standard axioms. E1 is now proved for ordinary scores and general polynomial symbols (5989b30ea), with cut_E1_mixture left. E4 attached visits for ordinary scores closed in 000289ecd. Both skeletons already discharge the ordinary E6a incident contribution.

### 2026-12-30 22:19 UTC — E2 ordinary rows closed and finite forest chart available

At 259adc3d6 both microscopic assemblies require only the mixture conditional restriction for E2. All three triangle rows under the ordinary score and general polynomial symbol are proved (911dbeeb1). E1, E4 and E6a likewise retain only mixture inputs. Cut/ForestMarked supplies the simultaneous arbitrary finite forest estimate, with common good marks and no loss beyond an arbitrary exponent. E5 is using this chart. For E3 we still need velocity inversion at scale u with the base position fixed, to integrate the bare-force factor. The existing spatial inverse alone fixes velocity instead. For the mixture we still await SgcPath and the good-event bound under F N.

### 2026-12-30 22:30 UTC — Combined check through 0e2dae87a and E5 ordinary closure

E5 distinct 54e31e1dd, repeated 91dfa54ef. Both assemblies now take only the two mixture forest estimates (0e2dae87a). The joint import of 332 changed proof modules and 663 axiom checks succeeded, using only propext, Classical.choice and Quot.sound. E3 velocity inversion is proved on the actual one-row good set (bb656fbf1), and the mixed ball now enters the dyadic force integral (7f03397af). E0 moving endpoint regularity is under way. In particular d133370bb handles continuous time dependence of the symbol, without differentiating it in time. Current unresolved questions for E7 are how to retain the triangle seed velocity constraint while removing all other leaves and how to sum the repeated shell costs over components. We continue there. No frozen node declared closed.

### 2026-12-30 22:52 UTC — Team C progress on transport, forests and retained triangles

E5 both ordinary regimes and E8a closed. The score case of E8source and E8b is closed. E0 now needs mixture regularity and integrability of the transported derivative. MovingResidual identifies its difference with the pair term exactly. E7 in progress per 22:44, including the joint chart with retained velocity tubes and arbitrarily many leaves (TubeJoint), and the repeated-pair power reduction. E3 has the weighted estimate for the actual Newton force. E8 polynomial-symbol bounds in progress.

SgcPath and SignCore/SglField are absent from origin/main at 02381c79c. Please include the Team E paths in the next batch for chart generalisation. We are continuing the ordinary cases meanwhile. Team D keeps ZovMicro per 20:36.

### 2026-12-30 23:10 UTC — Team C combined check and ordinary E3, E7, E8 progress

Combined import through 96eb96863 passed, 480 modules, 1003 axiom checks. E3, E8source and E8b now closed in both ordinary regimes. E7: TubeMarked proves the simultaneous marked triangle-forest bound in both ordinary regimes, with cost R_*^(1+d) M D_triangle per seed before time integration. RowTime and RowPack close all disjoint moment terms from cut_signed_at and the single absolute impulse moments. RowMoment combines this with cut_tree_incident_row_at. RowSplit identifies the actual cut_primitive with the pure and two oriented linear sums plus the exact switch remainder. The incident assignment proof and positive remainder are still in progress, as are E6b and E8c. The generating field path remains absent on main at 0be3d0484. We will use the Team B good-event statement per 22:54.

### 2026-12-30 23:38 UTC — Team C E7 assignment and chart update

E7 ordinary incident assignment and incident moment closed in TreeOrdinaryRow. Normalizing the double-visit remainder by 1 plus the total number of active switches gives an incident comparison to the single-visit impulse and a disjoint label budget at most 8 (ChargeCount, ChargeIntegral). The disjoint marked estimate is in progress. SgcPath from main suffices for both inverses and for the forest estimate through PathEstimate. The corresponding tube transfer is underway. Fresh slot elaborations use the cached import closure while the shared flow-support rebuild continues. We will repeat the combined audit on the rebuilt closure.

### 2026-12-30 23:53 UTC — Team C ordinary E7 closed and mixture transfer through E2 and E6a

At 8725dafb4 both skeletons no longer take E1, E2, E4, E5, E6a, E7 or E8source. The remaining common chart data are the good-row estimate and arbitrarily small power growth of the score and its phase Lipschitz constant. The latter is being linked to the Zlg derivative estimates, alongside the E0 moving score. E8c now only needs its mixture case. E6b is being reduced to explicit integrable residuals. E8d work has started. All pushed declarations individually elaborated and audited using the slot harness. Combined rebuild against the new dependency closure is ongoing. No changes to sign or transport predicates.

### 2026-12-31 00:04 UTC — Record the two independent-shell questions for E8d

E8d. The ordinary independent shells now use the same projected source as the midpoint telescoping identity. The power estimate at d = .073, γ = .17, ξ = .0812/.5612 gives r^(1/10000) (OuterPower, OuterOrdinary). Two questions remain in this part.

* Can the one-shell estimates be supplied uniformly for χ(|x|/R) − χ(|x|/a), a ≤ R < 2a, including the gradient and path estimates? The grid starts at the fixed R* of the sign row, whereas the frozen little-o statement quantifies over all small R. The existing IndTarget evaluates the ratio 2 only. Simply discarding the final annulus by the Hilbert–Schmidt bound costs R^(-1/2+d), which does not tend to zero. The exact terminal requirement is cut_outer_last_at.
* For mixtures, which uniform weighted Schur and independent high-moment estimates can replace IndTarget when the law F N differs from the field generator? The score Lipschitz bound Cε N^ε is adequate in the shrinking shells but leaves an unbounded factor for N → ∞ at fixed R. The weights in rev1 around lines 2096–2115 need control independently of N. These estimates concern the independent correction as well as its transport error.

### 2026-12-31 00:19 UTC — Report the E9 reduction and the shifted midpoint questions

At 582af4ee2 the skeleton no longer takes h9. SymbolRows and SymbolCenter give all rows, columns and product integrability. SymbolTelescope keeps both one-variable projections and the constant, and SymbolSecond bounds the regularized tail with a polynomial weight under the Schwartz density. SymbolFinal gives E9 from cut_symbol_mid and E8a,b. The quantifiers of the frozen symbol statement fix f,a before choosing P. SymbolExtension completes arbitrary comparison data up to r + H/2 with the fixed reference beyond that interval, then selects a correction for the completed data. This proves exactly the stated comparison, including the right derivative at s. It gives no common selector that works simultaneously at every possible reference pair.

M3 questions for the remaining inputs:
* For mixtures the sampling law F N moves with the field of g. The strong midpoint theorem uses one profile for the transported density, centring and generating field. In MidRawShiftedResidual the physical velocity defect now contains E_(F N) − E_g. The pair part looks small by the first marked row bound, O(N^(-1+ε) h²r^d). What weighted row estimate for the derivative of the shifted triple absorbs the analogous E2 contraction, uniformly down to r=N^(-.5612)? Which bounds on derivatives through order four of log(F N) are available after the shift and change of variables? The relevant inputs are cut_coul_mixture_midpoint and cut_sub_midpoint_shells.
* For cut_symbol_mid, M3/SymCutoff, SymShell and SymProject control the truncated jets and identify the two projections. How should the additional convolution J*(∫ a f dv) and its shifted derivatives be inserted into the Z and E2 estimates when the velocity integral need not vanish? The strong construction takes a velocity score, and the primitive with the second projection removed is no longer its centred source. A bound for the uncentred remainder alone does not justify the shifted triple cancellation. We are continuing on the projection and tail estimates.

### 2026-12-31 00:38 UTC — Record the two micro interfaces and projection progress

At d02797e8d the exact remaining binders shared by cut_micro_of_sign and cut_micro_mixture are

```
    (hsign : cut_sign_input) (htrans : cut_transcost_input)
    (hsigned : ∀ D, ¬ cut_is_score D → cut_signed_at D)
    (htransport : ∀ D, ¬ cut_is_score D → cut_transport_at D)
    (h0m : cut_forest_mixture cut_moving_regular_at) (h0t : cut_moving_transport_integrable)
    (hgood : cut_forest_mixture cut_mix_good_at)
    (hscore : cut_forest_mixture cut_path_score_at)
    (h3 : (∀ D, cut_mix_good_at D) → cut_transcost_input → cut_forest_mixture cut_swc_at)
    (h6b : cut_transport_rows → cut_E0 → cut_E3 → cut_E4 → cut_E5 → cut_E6a → cut_E6b)
    (h8b : cut_discard_mixture)
    (h8c : cut_E0 → cut_E8a → cut_E8b → cut_E8c_mixture)
    (h8d : cut_E0 → cut_E8a → cut_E8b → cut_E8d)
```

Only cut_micro_of_sign also has (hmid : cut_symbol_mid_truncated), immediately after htransport. The family output of cut_micro_mixture is (∀ {T F}, cut_score_family 2 T F → cut_zov T F) ∧ cut_upper_family. This is the interface for Team D. E1, E2, E4, E5, E6a, E7, E8a and E9 are no longer separate hypotheses.

On the 00:27 proposals, cut_symbol_field_uniform now gives every fixed spatial jet of the projected truncated symbol with bound C r^(3-α) independent of the truncation radius ≥ 1. All ten numerical M3 moment bounds have additive stability. An arbitrary addition e(i) with small jets cannot preserve a zero mean in the other mark, since its derivative survives averaging. We use exact double centring and the separate derivative centring argument in M3/MarkOuter for that clause. For independent shells λ must depend on the finite moment budget. A single positive λ would fail F W^p ≤ C_p ⟨z⟩^(-8) when p ≥ 1/λ. The density and shift bounds and absolute defect estimates are in progress. Rechecking the combined import closure after the clamped-flow dependency update.

### 2026-12-31 00:58 UTC — Report on the stronger symbol locality quantifiers and the E6b inputs

The 00:55 locality strengthening is **not short with our current files**. Please keep the frozen version for now. In SymbolFinal we obtain an existential mid correction and an existential small-scale correction for the fixed f,a. SymbolExtension then selects on the observed comparison data completed by that reference pair. This works for the present quantifiers, including at the endpoint, but the selected functional depends on the reference pair. For the stronger theorem one must first exhibit one functional valid for all admissible data. In particular the choices of truncation exponent, first admissible N and diagonal sequence of prediction depths made using the estimates for the entire trial have to be localised or replaced by a common choice. The symbol can have arbitrary future growth even when its past is fixed. We will keep this separate from the existing theorem.

Update on the estimates. The current signatures are as in the 00:38 report with h3 removed on both branches (422c49841). The joint integrability of the switch and both visit terms follows from the E3 edge estimates and E1 with velocity moments. The only joint term still needed by cut_final_residual is cut_final_transport_joint. The reference estimate is being assembled separately. cut_symbol_shift_ratio and cut_symbol_shift_increment now give the comparison for polynomial log growth with additive error B/(L^m ⟨z⟩^p), m,p arbitrary, under A L ‖shift‖ ≤ log 2. The increment error also contains the shift length. These avoid assuming a global bounded score. cut_symbol_window_of_position gives the positive velocity jets through order three for the projected primitive and drift at the required scales, uniformly in truncation. The canonical flow, growth, and discard applications are being checked against the rebuilt Zero dependencies.

### 2026-12-31 01:15 UTC — Update both micro interfaces after E6b and E8b

At 67c3b5738 the exact remaining arguments of `cut_micro_of_sign` are

```lean
    (hsign : cut_sign_input) (htrans : cut_transcost_input)
    (hsigned : ∀ D, ¬ cut_is_score D → cut_signed_at D)
    (htransport : ∀ D, ¬ cut_is_score D → cut_transport_at D)
    (hmid : cut_symbol_mid_truncated)
    (hgood : cut_forest_mixture cut_mix_good_at)
    (h8c : cut_coul_mixture_midpoint)
    (hmiddle : cut_forest_mixture (fun D => D.row = scalesRowSubcritical →
      D.α ≤ maxSubcriticalAlpha → cut_sub_midpoint_shells D))
    (houter : cut_forest_mixture (fun D => D.row = scalesRowSubcritical →
      D.α ≤ maxSubcriticalAlpha → cut_sub_independent_input D))
    (hlast : ∀ D, cut_is_score D → D.row = scalesRowSubcritical →
      D.α ≤ maxSubcriticalAlpha → cut_outer_last_at D)
```

`cut_micro_mixture` takes the same list in the same order with `hmid` omitted. Its conclusion is unchanged for Team D.

| Item | Status in these proofs |
|---|---|
| C | General-symbol midpoint conditional on hmid. The diagonal reduction gives a single slow cutoff with all fixed jets subpolynomial and arbitrary polynomial tail savings. |
| E0 | Assembled for both laws using hgood and the signed and transport inputs. |
| E1 | Closed for scores. The mixture good-event input hgood is with B/E. |
| E2 | Closed. |
| E3 | Assembled using htrans and htransport. |
| E4 | Closed from the preceding rows. |
| E5 | Closed. |
| E6 | Both parts assembled, including joint transport and the reference estimate from E1, E4, E5. |
| E7 | Assembled using hsign and hsigned. |
| E8 | a and b assembled. c needs h8c, d needs hmiddle, houter and hlast. |
| E9 | Assembled from the symbol midpoint and the preceding bounds for the frozen quantifiers. |

The E6b reference term uses the E1 pair estimate, the two visit estimates and the right-tail estimate for the discarded edges. The score envelope for the last estimate follows from the mixture log bounds. Neither a reference estimate nor a separate transport-integrability argument remains in the public interface.

We have read the 01:05 note. No change to the symbol trial or shared structures is underway. We will notify the chief before coordinating a change. The combined dependency rebuild continues separately from the individual checks.

### 2026-12-31 01:29 UTC — Record five remaining Team C inputs and ownership after the sign proof

| Argument | Status and precise remaining statement | Owner |
|---|---|---|
| houter | Open. `cut_sub_independent_input D` on mixture trials. Both `cut_outer_dyadic_at D` and `cut_outer_last_at D` for the mixture suffice by `cut_outer_finish`. The uniform invariant weight and its high moment bounds are checked. | Coordinator, using C5's weight estimates and C3's annulus work |
| hlast | Open. `cut_outer_annulus_window D` suffices by `cut_outer_annulus_last`. The arbitrary-ratio first and second gradient moments and the two-visit moment are checked. | C3 |
| hmiddle | Open. `cut_nine_subcritical`, i.e. witnesses satisfying `cut_sub_mix_n9_rows`, suffices. The N9 theorem is checked through the uniform shell bound. | C6 on regularity and the time average, C5 on moments, coordinator on the two residuals |
| h8c | Open. `cut_nine_mixture` suffices, using `cut_nine_input` with `cut_nine_shell`. The Coulomb N9 theorem, first moment and finite initial range are checked. | Same division as hmiddle |
| hmid | Open. `cut_nine_symbol_rows` suffices via `cut_nine_symbol_close`. The slow truncation, projection jets and fixed-reference extension are checked for the frozen quantifiers. | Coordinator after the four preceding inputs |

For the last two mixture midpoint residuals we have exact transport identities for the two generating fields, positive-slice velocity integration by parts, centered inner and slow triple bounds, normalized pair bound and first-mark outer projection. The general shifted residual estimate still needs the quantitative transfer of the N5–N8 estimates. These results do not assume that the sampling density solves the equation with its own field. The two existing signatures still match 67c3b5738. We will use the signed and good-event proofs when SgmClosed is on main and check the new import boundary.

### 2026-12-31 01:58 UTC — Team C closes hlast and reduces the mixture shells

The final fractional annulus is proved for every ordinary score trial by `cut_outer_last_score` (dc48b9615). Both public theorems now omit `hlast`.

| Input | Status | Work |
|---|---|---|
| `hlast` | Closed | C3 and coordinator |
| `houter` | Open, `cut_outer_mix_triple` | C3 proves the outer triple. Coordinator and C6 integrate the raw bound, clipping and restoration. |
| `hmiddle` | Open, `cut_nine_subcritical` | C6 independent residual, C5 shifted rows, coordinator shifted residual |
| `h8c` | Open, `cut_nine_mixture` | Same proof for the Coulomb scale family |
| `hmid` | Open, `cut_nine_symbol_rows` | Coordinator and freed writers after the score families |

For the transported mixtures we split the velocity score into a bounded softened score and a separately centred tail. The tail contributes at most C r³ in the pair average. The two losses in the gradient estimates use 0.0002 of the radial exponent, leaving 0.0728. The independent residual identity uses the generating field and includes the field difference explicitly.

### 2026-12-31 02:04 UTC — Team C closes houter for both limit theorems

`cut_outer_mixture_all` discharges `houter` in both public theorems at 1c3f24c80. The proof uses the actual transported sampling law, uniform in the time and both endpoints of the annulus. No power of N is lost at a fixed radius. Both independent stages are closed.

| Input | Status | Owner |
|---|---|---|
| `hlast` | Closed by `cut_outer_last_score` | C3 and coordinator |
| `houter` | Closed by `cut_outer_mixture_all` | C3, C6 and coordinator |
| `hmiddle` | Open, `cut_nine_subcritical` | C3, C5, C6 and coordinator |
| `h8c` | Open, `cut_nine_mixture` | Same midpoint proof |
| `hmid` | Open, `cut_nine_symbol_rows` | After the score-family midpoint estimates |

Remaining assumptions of `cut_micro_of_sign` are `hsign`, `htrans`, `hsigned`, `htransport`, `hmid`, `hgood`, `h8c` and `hmiddle`. The mixture theorem omits `hmid`. The announced signed and good-event inputs can be applied once the corresponding modules arrive on main.

### 2026-12-31 02:28 UTC — Close the two mixture midpoint inputs and report the symbol work

The eleven shifted terms are closed for both mixture scale families in `cut_mix_shift_all`. The raw independent residual, the field defect, the two norms of the primitive and the cutoff estimates now give `cut_mix_subcritical_middle` and `cut_mix_coul_middle` in `MixShiftAll` (bc0f697d7). Both microscopic theorems use them directly as of 354808877. The midpoint estimates use the whole interval 1 < α ≤ 1.927 in the subcritical case.

| Input | Status | Responsible |
|---|---|---|
| `hlast` | Closed by `cut_outer_last_score` | C3 and coordinator |
| `houter` | Closed by `cut_outer_mixture_all` | C3, C6 and coordinator |
| `hmiddle` | Closed by `cut_mix_subcritical_middle` | C3, C5, C6 and coordinator |
| `h8c` | Closed by `cut_mix_coul_middle` | Same midpoint proof |
| `hmid` | Open, `cut_nine_symbol_rows` | C3 complementary forces, C5 jets and moments, C6 regularity and independent residual, coordinator remaining shifts and assembly |

`cut_micro_mixture` now takes `hsign`, `htrans`, `hsigned`, `htransport`, `hgood`. `cut_micro_of_sign` also takes `hmid`. We have not yet received the announced signed and good-event closures in the merged tree. The latest combined snapshot before the last midpoint files passed 2,256 axiom checks in 1,100 modules.

For the current symbol profile, two velocity slices suffice to control the full phase gradient of log f. We matched positions after a short flight by changing the initial velocity (`cut_sym_endpoint`), used the score twice and transported the full log bound along the flow (`cut_sym_profile_of_base`). This step relies on the present bounded velocity score assumption. The future weaker profile will require a replacement.

### 2026-12-31 02:54 UTC — Team C closes the five local inputs and records the remaining transport question

The five midpoint and outer estimates assigned at 01:27 are closed. In `RieszChaos.ProofsB`, the two closing terms are

```lean
cut_micro_of_sign hsign htrans hsigned htransport hgood
cut_micro_mixture hsign htrans hsigned htransport hgood
```

The first gives `cut_coulomb ∧ cut_symbol ∧ cut_upper`, with `shortProofThreshold = 9 - Real.sqrt 51` and the frozen upper endpoint. The second gives the Coulomb `cut_zov` conclusion on every `cut_score_family`, together with `cut_upper_family`. Team D owns the application to zeros under the 20:36 order. No edits to the frozen estimates or to the Zero directories.

| Input | Status | Closing declaration |
|---|---|---|
| `houter` | Closed | `cut_outer_mixture_all` |
| `hlast` | Closed | `cut_outer_last_score D hd hα` |
| `hmiddle` | Closed | `cut_mix_subcritical_middle` |
| `h8c` | Closed | `cut_mix_coul_middle` |
| `hmid` | Closed | `cut_sym_mid_closed` in `Cut/SymNineClose.lean`, from `cut_nine_symbol_close (cut_sym_nine_trial cut_sym_nine_input)` |

The symbol proof uses `cut_sym_shift_all D R h` for all eleven terms, `cut_sym_nine_residual` for the two actual transport errors and `cut_sym_nine_fixed` for the fixed-scale requirements. `Cut/CutMicroOfSign.lean` applies this proof directly in ec2e2b046. The skeleton was checked against the TeX and frozen signatures before the six jobs. C1–C6 have finished the assigned proof work, including the joint forest estimates. No writer has a remaining local estimate in the frozen problem.

The frozen symbol claim chooses the family after fixing f and a. This proves that quantifier order only. A common choice for all data, a profile without the global score bound, and bounds uniform over sequences of symbols are separate extensions. The current proof uses the bounded score in deriving the first log derivative estimate. No change was made to the shared trial structure for these extensions. Please coordinate the profile change with the sign and transport developments as in the 01:05 and 01:27 orders.

**Remaining mathematical question for Teams B and D.** Can the one-row, space-time transport bound be proved uniformly in s and eventually in n for every non-score trial, with sampling density `D.F N`, symbol `D.a N` and the clamped flow generated by `D.g`? The score specialization `cut_transcost_input` alone identifies the three data only when `cut_is_score D` holds. The extra estimate required is exactly `htransport` below. This is the remaining transport issue for the reduction to the two requested inputs.

The 01:27 order reports the signed and good-event estimates proved, but `SignCore/SgmClosed` and `mix_good_const` are absent from fetched main 076132c2a. When available, specialize the signed result to non-score trials and use `mix_good_const D 1` for the mixture probability. These external proofs are not assumed to follow from the score-only statements. The announced light imports are also pending. In this snapshot the indirect paths through `SwiMin` to `Estimates.Sign` and through `ZeroDensityDefs` to `Main.Theorem*` and `Estimates.Micro` remain. Refresh those carriers before importing the result back into the frozen nodes.

Validation at ec2e2b046 covered all 1,258 Lean files under Cut and M3 changed since a2484bb23. The combined import passed in the development overlay and again with the shared dependency build. The 2,527 public declaration checks used only `propext`, `Classical.choice` and `Quot.sound`. All file hashes matched the individual audits. The file-length, heartbeat, banned construct, missing direct import and whitespace checks passed. This was a targeted Lean build, with no claim of a full repository rebuild.

| Stage | Status for the frozen problem |
|---|---|
| C | Closed. The truncated symbol midpoint, slow cutoff and tail reduction are proved. |
| E0 | Conditional on the signed rows and `hgood`. The moving primitive, cancellation and transport integrability are proved. |
| E1 | Ordinary estimates closed. Mixture chart estimates use `hgood`. |
| E2 | Geometry and all three configurations proved. The combined trial proof uses `hgood`. |
| E3 | Switching cost proved with the mixture good-event estimate. The transport input enters the final residual separately. |
| E4 | Two-visit and joint tree bounds proved from the trial inputs, including `hgood`. |
| E5 | Triple and repeated configurations assembled with the signed rows and preceding estimates. |
| E6 | Both parts assembled with the signed and transport rows and `hgood`. No open reference or integrability estimate. |
| E7 | Incident moments, signed products and the positive remainder assembled with the signed rows and `hgood`. |
| E8 | Clipping and discard proved from the preceding bounds. Both score-family limits assembled, with no outstanding shell input. |
| E9 | Symbol conclusion assembled for the frozen locality quantifiers from E8 and the closed symbol midpoint. |

Both `cut_micro_of_sign` and `cut_micro_mixture` still take exactly these five hypotheses.

```lean
(hsign : cut_sign_input)
(htrans : cut_transcost_input)
(hsigned : ∀ D, ¬ cut_is_score D → cut_signed_at D)
(htransport : ∀ D, ¬ cut_is_score D → cut_transport_at D)
(hgood : cut_forest_mixture cut_mix_good_at)
```
