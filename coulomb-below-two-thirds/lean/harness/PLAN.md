# Part F — Phase 1 plan (incremental)
Source: frozen Coulomb-739.tex at main d363ef499741d75ddbc7212aee6e2384bf6ead24; L denotes source lines. F1a covers §§1–4, L66–4170; §5 onward and the detailed D/F stress crosswalk are pending full F1. No Lean statements or changes to D/E. Estimated proof lines refer to split declarations of at most 150 lines.

## Section 1 — setting and headline (L66–390)
Exact target I:result: N≥2, β∈[7/10,739/1000], η=σ*=10^-6, ε=N^-β, q=N^-1, p=N^(100315η). Fixed smooth nonincreasing ζ:[0,∞)→[0,1], 1 through 3/4 and 0 from 1. g(r)=ζ(r)r^(1-σ*)+(1-ζ(r))r^-2; Kε(0)=0 and ε^-2 g(|x|/ε)x/|x| otherwise. Positive smooth probability VP solution on a neighbourhood of [0,T], T>0; for each j=0..3 joint phase spatial/velocity derivatives |D_z^j f|≤C₀ exp(-c₀(|x|+|v|)), |D_x^j E|+|D_z^j ∇v log f|≤C₀. E=K*ρ, uncut. Initial law f₀^⊗N. Construct the actual Newton flow, pushforward law F_N, reference G_t=f_t^⊗N, Λ=log(F_N/G_t)(Z(t)). There exist c,C>0 depending only on β, ζ, T, padded neighbourhood, C₀,c₀, **before** particular f,N,m, such that P(sup_{[0,T]}|Λ|>Cp)≤Ce^-cp, sup_t H(F_N|G_t)≤Cp and sup_t TV(F_N^(m), f_t^⊗m)≤C√(mp/N) for 1≤m≤N. TV is half L¹. All sublinear powers are fixed.

| ID | Lines | node | deps | reuse / size |
|---|---|---|---|---|
| F-S1 | 68–99 eq:core,eq:newton | exact smooth transition, continuous odd force, positive, cap and derivative away from zero, radial potential | none | D S1 pattern, NEW transition, 450 |
| F-S2 | 100–124 eq:vp,eq:data | datum, field, normalisation, padded characteristic flow and law | F-S1 | D S2 / A generic VP, 600 |
| F-S3 | 445–560 plus all comparisons | fixed rational scales, log absorption, integer rounding, fine/outer-local namespaces | F-S1 | NEW 1800+ (certificate partition) |
| F-S4 | 154–161 | nonempty exact example, local existence and inverse flow order four, nonstationarity | F-S2 | D S4 same 2200 |
| F-H1 | 138–153 I:result | likelihood and entropy/TV bound as above | F-L3, final closure, F-S3 | D law and A entropy, NEW assembly 600 |
| F-H2 | 154–156 | m=o(N^0.899685) chaos | F-H1 | 100 |
| F-H3 | 175–208 | mean of sup trajectory distance ≤CN^-1/3, simultaneous count all r≥0 ≤CN²max(r,ε)² with prob ≥1-Ce^-cp; tagged core hit ≤CNε² by exchangeability plus bad event; core work, flux, O(p/N) signed residual and finite-dimensional CLT | final closure/weak | NEW; separate nodes below |
| F-H4 | 209–231 | smooth-core replacement r_N=e^-p², equality before hit, union of exponential mesh using single likelihood good event; second-moment entropy, path/flux transfers | F-H1,F-H3,F-L1 | NEW 850 |
| F-H5 | 163–172 | Maxwellian score +γv, energy correction, example | final thermal | D patterns, NEW |
| F-H6 | 233–281 | historical remarks (not formal dependencies except GLZ, JW, convex results below), projected disk antiderivative | none | elementary 100 |
| F-H7 | 282–390 | proof roadmap; suppression of repeated work, coarse marks/offset predictor, two restart gains, obstruction at ε=N^-1 | F-S3 and respective proofs | explanatory; no hypotheses |

Architecture: law → centered likelihood → product tests → deterministic stress/fast/long → block selection plus exterior estimates → step comparison → coarse primitive and fine displacement/restarts → signed work and closure → consequences. All event tests must be simultaneous on fixed finite choices BEFORE selecting adaptively. No use of Part D theorem with its β<2/3 scale hypotheses. Structural lemmas may be copied with provenance only if rechecked under F's hypotheses; Part A is frozen. The final statements have no assumption of successful intermediate bounds.

## Section 2 — likelihood/product/exterior/virial (L391–735)
| ID | Lines | node | deps | reuse / size |
|---|---|---|---|---|
| F-L1 | 394–408 | regularise radially at varrho, global Lipschitz flow, Hamiltonian volume, uniform speed on compact boxes; collision hit tube O_N(varrho²) mesh, invariant conull two-sided limit, density | F-S1,S2 | D F1–F3 SAME except transition; A generic flow, 3050 |
| F-L2 | 409–427 | A=-grad_v log f, odd K', H symmetric, two projections, cutoff bias N(q+ε²); JW cancellation by IBP | F-L1,S2 | D F4 SAME WITH PARAMETERS, A cancellation 700 |
| F-L3 | 428–448 | positive likelihood stop, law transfer before stop, polynomial grids, exceptional integration times, speed cap O_a(p), reversibility for reference trajectories | F-L1,L2 | D F5 SAME WITH PARAMETERS, 800 |
| F-P1 | 480–496 | weighted disjoint tuples simultaneous over weights, m=0 | F-L3 | D P1/A disjoint SAME, 450 |
| F-P2 | 498–517 | dyadic row omission, greedily delete neighbors; all centres, not merely survivors | F-P1 | D P2/A omission SAME, 650 |
| F-P3 | 519–529 I:twotime | conditional two-time tube probability min(y³,r³,y³r³/u³), short time uniform characteristic Jacobian | F-S2 | D P3 statement SAME, A TwoTime, 850 |
| F-P4 | 531–543 | GLZ decouple normalized unordered pair U, row/op/sup norms and moment choice integer; tail | F-P1 | D P4/A GLZ SAME, 300 |
| F-P5 | 545–560 I:conditional | conditional signed/nonnegative polynomial exponential estimate on restricted good data, exp(pL^C) list union, rare bad colour fraction | F-P4,S3 | D P5 SAME WITH PARAMETERS, 800 |
| F-X1 | 564–608 ext:Y,ext:A,ext:max | fixed-source partial exterior force, centering mean error, integrated prefixes and terminal restriction; exact statement decomposed by X2–X6 | F-S3,P1–P5 | DIFFERENT D C4 (d≠D, longer prefix), 150 |
| F-X2 | 609–633 ext:norms | two-variable row L¹,L², sup, integrated shells and short interval sharper bound, Bernstein | F-P3,P4 | NEW 700 |
| F-X3 | 635–663 ext:mean | conditional Gram kernel, Schur, centred pair and diagonal; truncate squared receiver rows and Bernstein, colour recovery | F-X2,P4 | A Gram pattern NEW 950 |
| F-X4 | 664–674 | dyadic prefix cover, maxima/square sum, position double integral normalized by h, reverse orientation | F-X3 | NEW 350 |
| F-X5 | 675–692 ext:max | r₀=Dp^(1/3), far Bernstein, near shell omission reversed by symmetry; keep all sources remove receivers; terminal restriction | F-X2,P2 | NEW 650 |
| F-V1 | 696–735 I:wbglobal | increasing ≤k labels projected virial, smooth sign, direct and third particle forces, endpoints/entries and exterior impulse | F-S1,L1 | D V1 SAME (only cap/symmetry), 1300 |

## Section 3 — growing exceptional set (L736–3146)
This is NOT D's block theorem. New adaptive occupation/sparse action, three group classes, repeated observations and sampled conditional lists, capacity and two-level forest are all preconditions for later closure. Fixed final A=U is always followed from block launch even before entry; current B is right-continuous with finitely many ordered entries. On prefixes with |U|≤k and Y≤kH derive strict improvements before extending. All group selection is on product marks before selecting actual paths.

| ID | Lines | target | deps | reuse / size |
|---|---|---|---|---|
| F-G1 | 736–790 | deterministic blocks, scales P=W^-1/4, affine speed/duration exponents at c*,E*, dyadic levels plus endpoints, three radii, all scale gaps | F-S3 | NEW 900 |
| F-G2 | 795–898 ad:lemma | transported phase, two lattice/slab crowd tests, growing K_t, D(R), input on full fixed A; statement sparse bound D(L^C R_flat)≪k | G1,stress | NEW 400 |
| F-G3 | 900–1001 ad:low,hi,mix,stress | local line action using exponential velocity cutoff, convex chord defect IBP and absorption s²n(V)/V², endpoint bump | G2,D stress/X infrastructure | NEW 1800 |
| F-G4 | 1002–1080 | 2×2 determinant after convolving projection; positive matrix superadditivity; grid translation incidence; shell square and triple product pressure, exponentially tiny core discarded | G3,D X1–X5 | generalized D line estimate, 1400 |
| F-G5 | 1081–1216 ad:sum,iter | partition each active cell by budget n(V); overlap, low speed/local vs high speed/slab; iterate Z(R) with polynomial bound and fixed-power margin | G3,G4,G1 | NEW 1700 |
| F-G6 | 1218–1270 | launch/reference group edge conditional volume Hr²V⁴, direct medium/secondary and post-omission additional medium; large forest bound | F-P3,G1 | D B3 forest pattern, NEW 1000 |
| F-G7 | 1271–1363 groups:tracks | all-mark tubes/balls and class-dependent direct witnesses, finite grids, disjoint-batch deletion, fixed m₀ | G6,F-P1 | NEW 1100 |
| F-G8 | 1364–1460 | additional medium: distinct two-group witnesses, fixed-secondary multiplicity via root/relative coordinates and cylinder volume; recompute class when witnesses omitted | G6,G7 | NEW 1050 |
| F-G9 | 1461–1492 ad:count | transported mark count for every slab,size with M(V), weighted batch deletion, M(V)H/(H_V n(V)) small | G2,G6 | NEW 800 |
| F-G10 | 1493–1552 pc:two | additional tube scales, initial speed omission, one/two-time estimates including straight test path and large-mesh case; simultaneous batched counts, large means direct tail | F-P3,G7 | NEW 950 |
| F-G11 | 1553–1579 | two designated members of one bounded group; root/relative change of variables and Jacobian injectivity if H²≪D'; one visit with other's launch velocity | G6,G10 | NEW 650 |
| F-G12 | 1580–1626 pc:list | adaptive lists with exp(o(p log N)) choices, uniform two-visit small count, existence weighted sampling | G10,G11 | NEW 850 |
| F-G13 | 1627–1706 forest:rate | one-list launch velocity condition, prescribed velocity list count, rooted forest including auxiliary grid roots, no chronological factorial | G11,G12,G1 | NEW 1100 |
| F-G14 | 1707–1805 II:eq:regular,occupation | group-contiguous entry/marking, A_j,C_j, displacement, simultaneous ties and continuity, transfer occupation to physical paths | G7–G9,L1 | NEW 1200 |
| F-G15 | 1806–1947 II:eq:regularcross,pc:velocity,pc:shift,groups:ext | regular speed separation/per-pair impulse, restarted tube counts (including displaced/floor), improved guards; secondary co-moving virial; exterior E_B+E_U≤kH+Y | G14,G7,G8,V1,L3 | DIFFERENT D B4/5, 1500 |
| F-G16 | 1948–1999 II:eq:units,absolute,signed,test | physical rescaling of fixed-set full stress and growing-set score/removed bump work; signed scalar variant; arbitrary prefix | G15,stress/fast/long | D B1 only pattern, 700 |
| F-G17 | 2000–2097 ad:result,marked | sparse lemma fed by stress; remove relevant crowded-cell bumps, local charge small and signed large tests, slab count, marked labels o(k) | G5,G9,G16 | NEW 1000 |
| F-G18 | 2098–2153 II:eq:Y,ay:par,pot | three mixed impulse cases and temporary scales distinct from physical b_j, pair-potential bound from long stress | G16,G17,G1 | NEW 300 |
| F-G19 | 2154–2283 | stopped source paths, smooth speed factor Γ, B_j(v), G(x), permanent/additional test, one-sided jumps, positive transport Q, endpoint/exterior/annular bounds | G18,G7,G8 | NEW 1500 |
| F-G20 | 2284–2327 ay:abs | permanent gradient split, monotone spatial part, rank-one remainder, signed Hessian derivative absorption | G19,G16 | D mixed impulse pattern, NEW 900 |
| F-G21 | 2328–2387 ad:active | additional test near sparse unmarked centres, local counts and D(R) charge, rank-one and local absorption | G19,G17,G16 | NEW 800 |
| F-G22 | 2388–2491 ay:avg | Vlasov moving-window primitive for annular transport, derivatives through 3, signed scalar estimate and integrated pair potential, close all mixed cases | G19–G21,G7,F-S2 | A averages pattern, NEW 1200 |
| F-G23 | 2492–2532 | velocity cover by previous launch members and o(k) auxiliary centres, one-sided removal at recording | G16,G14 | NEW 600 |
| F-G24 | 2533–2609 pc:capacity | moving boxes, one maximizer per box, freely transported exponential test, signed work absorption | G16,G19 | NEW 850 |
| F-G25 | 2610–2780 refine:cap,row,nu | refine boxes J₀, slab Hessian jumps, tent sizes with squared truncated row budget; weighted ν_i and charge short instances and speeds | G24,long stress,fast | NEW 2100 |
| F-G26 | 2781–2873 pc:bound,main | D_c,D_g crossings, separated impulse; sample faster two lists, slower velocity centres, bound A(g), layer-cake Y≪k min(H,d_s) | G18–G25,G12,G13 | NEW 1150 |
| F-G27 | 2874–3082 gg:partners | displaced recipients, median separation, large/small f+g-v, extra deterministic-start likelihood test, localized impulse, sampled slab lists and refined two-time count | G26,G10,G12,G15,L3 | NEW 1900 |
| F-G28 | 3083–3146 groups:conclusion | encounter-entry bumps, all ordinary roots counted o(k)+O_a(p); forest excludes exceptional slower additions; bootstrap stop in k/Y | G13,G14,G17,G23,G26,G27 | NEW 750 |

Critical paths within §3: G2→G3→G4→G5, independent of G6→G7→G8→G9→G14. G10→G11→G12/13 independent once group edge tests. Full stress §10–12→G16→G17→G18–22, and independently G23→G24→G25; combine G26→G27→G28. No circularity allowed: G15's exterior estimate uses guards and capped prefixes, not G28. For stress input use occupation of complement of the FIXED final set. G27 uses fixed-start tests under likelihood, not launch independence after selection.

## Section 4 — contacts and step comparison (L3147–4170)
The full square+linear+signed work lemma is for original inner h,d. Section 7 L6061–6477 supplies genuinely different outer contact and small-pair bootstrap; only square and selected comparison estimates are needed there. Do not instantiate the inner proof with h₁,d₁. The original inner P_I=p+m_I counts actual omissions; outer P_I is separately defined L6029.

| ID | Lines | target | deps | reuse / size |
|---|---|---|---|---|
| F-C1 | 3148–3189 C:contact,C:rows | contact graph actual path, fixed U and regular vs physical components, h_c,r_+,μ_+,p_+, two reference arrays, whole-component omissions and rows | G28,L3 | D C1/5 pattern, NEW 450 |
| F-C2 | 3191–3250 C:far | regular path vs free flights, fixed-time absolute force row, free contact forest incl high-speed omissions, two tube-count tests | C1,G6,G7 | NEW 850 |
| F-C3 | 3251–3333 | U contacts: chosen contact per retained mark, speed classes/windows, transported exponential insertion and removal test, stress with jump absorption | C2,G16 | NEW 1050 |
| F-C4 | 3334–3351 | omit touching components, reference near contacts to omitted flights (both directions), no iteration, reverse integrated row omission | C2,C3 | D C11 pattern, NEW 500 |
| F-C5 | 3352–3475 ag:count | aggregate over block fixed final U, w<W, rolling test with smooth time cutoff and velocity multiplier, jump and potential-price use, P_I and sharper omission allowance | C2,G16,G18 | NEW 1300 |
| F-C6 | 3476–3515 S:step,S:lin,S:work | normalized errors d_i,R_i, reference impulses A^0, backward orientation; square and L¹ residual, uniform signed work sublists | C1–C5,C7–C17 | D C3/C12 pattern, NEW 350 |
| F-C7 | 3516–3601 S:prices | two-array spatial occupancy, reference near graph d_+, dyadic r,u cost, positive price truncation and mixed incidences, N^-2ν₁ and dflat strengthening, Ω cap | C2,F-P1,P2 | DIFFERENT D C7/8, 1150 |
| F-C8 | 3602–3668 S:ratio,internal | freeze source list, exterior displacement h²a1, simultaneous first ratio stop, self displacement weighted by time gap, near-core weighted derivative and transition | C7,X1–X5 | D C9/10 pattern; NEW 1300 |
| F-C9 | 3669–3714 S:kernel,pointwise,omitted | secant matrix B row/column sums, arbitrary omitted source displacements via speed tails, square absorption | C8,C10 | NEW 650 |
| F-C10 | 3715–3771 S:miss,missplus | omitted near/far split, refined min(1,bar B) reverse sums; J0,S0,S2 and neighbor target deletion, fixed source list | C4,C7,P2 | NEW 900 |
| F-C11 | 3772–3879 S:refined | far B^+ row² via two-time, refined near U² and Ω; conditional positive colored exterior pairing, list union and Jensen, L¹ residual | C8–C10,X1–X5 | NEW 1250 |
| F-C12 | 3880–3928 | score-increment pairing and projection gradient, inner/mid/far rows, y=D p_+^(1/3), arbitrary sublist | C9,C11 | NEW 700 |
| F-C13 | 3930–3968 | signed first variation of force at reference, exclude tiny radius, Taylor remainder integrated incl physical transition | C8,C11,C12 | A/D Taylor patterns, NEW 750 |
| F-C14 | 3969–4057 signed:main | finer exterior split dflat, self and distinct source terms and two-time repeated force cost, frozen-source comparison, main triple sum | C13,C7,C10,C11 | NEW 1100 |
| F-C15 | 4058–4101 | integrated derivative H kernel, row/op/Gram bounds, reference-only omissions, replace S' by G, missing share | C14,P2 | NEW 850 |
| F-C16 | 4102–4148 | distinct triple conditional centered variance, colours, mean decomposition and GLZ, uniform fixed symmetric multiplier | C15,P4,P5 | A centered row pattern, NEW 1000 |
| F-C17 | 4149–4170 | verify exact P_I allowance and output-only deletions, same source lists both orientations | C4,C5,C10,C16 | NEW 250 |

Critical path C2→C3/C5→C4→C7→C10 (first S:miss independent of C8, prove before C8)→C8→C9→C11→C12–C16→C17. Forward and reverse use each deterministic endpoint product law; do not test a random stop time as if it were deterministic. C5 uses fixed block U and actual aggregate counts, not replace sum P_I by number-of-steps times p_+. C13–C16 new signed derivative correction necessary because total absolute error hC_+ need not be o(ph).

## Section 5 — correction along two characteristics (L4171–5332)
Only middle force K^mid=χ_R Ktilde_ρ; all physical step errors/impulses still Kε. R=τ, ρ=N^-565751η, R1=N^-1/5 (different from sparse lemma R1). Define reference kernel centring by law f_t only. The canonical list at each array uses reference-only tests; freeze source lists. The signed correction is like D restart only in first variation; central shells require new cubic/trapezoid cancellation.

| ID | Lines | target | deps | reuse / size |
|---|---|---|---|---|
| F-LG1 | 4174–4193 outer | GLZ outer force confidence slices, C independent of confidence for N large after B, integrated Gronwall input | L2,L3,P4 | D A04/A08 pattern 500 |
| F-LG2 | 4194–4247 I:average,visit,avgsum | mid kernel plus future fine difference, two characteristic primitive transport, visit duration and shell caps, GLZ tails | S2, fine construction, P4 | A averages/D A01–03 pattern 950 |
| F-LG3 | 4248–4303 I:end | canonical row lists split R1, arbitrary target deletions, full vs list doubly omitted pair cap, primitive telescoping endpoint target | LG2,C5,C17 | DIFFERENT D L1 900 |
| F-LG4 | 4304–4349 I:der | dyadic space/lag splitting, I_ij visit majorant stable under scaled perturbations, total derivatives through 3 | LG2,S2 | D L2–3 modified C³, 1300 |
| F-LG5 | 4350–4361 I:gram | gradient centred, op/row/sup, positive Gram incl diagonal and omission bounds | LG4,P2 | D L5/A Schur pattern 500 |
| F-LG6 | 4362–4447 w:lemma,w:square | future sparse visits times past residual, matrix square tree/cycle expectation and incidence incl repeated visit | C8–C11,LG4–5,P1,P3 | NEW 1300 |
| F-LG7 | 4448–4532 w:joint,w:gain,w:all | past/future two-mark joint measure with velocity condition, repeated-source/tuple weights, shell-uniform weighted residual bound | LG6,C7,C8,LG4 | NEW 1100 |
| F-LG8 | 4533–4604 central:powers | central shell Q_r threshold, t*, ell, t_c, capped vectors and receiver-matrix transformed backward impulse | LG4,C6,S3 | NEW 500 |
| F-LG9 | 4605–4644 central:large | large impulse directed degree uniform toward all sources and reverse, energy square and point cap, speed/position localization | LG8,P2,X2,P1 | NEW 750 |
| F-LG10 | 4645–4764 central:Bmax,V,light | clipped-near row violation spatial cover and far shell bad field covers; universal union of balls and restricted future pair weight | LG9,LG4–5,P1,P5,L3 | NEW 1600 |
| F-LG11 | 4765–4813 I:coeff | clipped partial source row max + square, large/small impulse cost and symmetry restoration, reference-only G | LG9,X1–X4 | D L4 pattern, NEW 700 |
| F-LG12 | 4814–4967 central:linear,positive,I:cap | remove repeated source via joint time product, condition on colour class, signed centred and positive remainder, restore omitted targets with exceptional-cell incidence | LG5,LG9–11,P3,P5 | DIFFERENT D L6–7 1500 |
| F-LG13 | 4968–5001 | noncentral Taylor, clipped flags, small-pair secant and endpoint control for large displacement | LG7,LG12 | D L8 pattern, 600 |
| F-LG14 | 5002–5099 central:row,rare,diag | backward matrix propagation and O(h³|e|²) residual, large-edge coincidence estimates incl lag factor for shared source and repeated diagonal | LG7,LG8–12 | NEW 1100 |
| F-LG15 | 5100–5165 central:cubes | exceptional far spatial balls, small row cubic and mixed positive remainder; disjoint multi-shell atomic union tests | LG10,LG12,LG14 | NEW 1000 |
| F-LG16 | 5166–5244 central:cub,dcub,theta,defect | smooth cutoff trapezoid defect, first/third derivative bound, one-impulse centred kernel, Gram variance and arbitrary sublist extension | LG4,LG9,LG12,LG14 | NEW 1400 |
| F-LG17 | 5245–5332 | separate endpoint exceptional sets, deterministic largest-edge inequalities and product cutoff trapezoid decomposition; conclude I:end | LG13–16 | NEW 1200 |

Critical path LG2→LG4→LG5→LG6/7; independent LG8→LG9→LG10/11→LG12. LG13 noncentral, LG14–17 central. Need independently check conditional law of backward impulse matrix and signs when evaluating at z, not assume two actual arrays independent. For one impulse defect, k is fixed in conditioned class and j fresh; if j=k handle diagonal separately. The central error requires the two-endpoint algebra with cutoffs, not a third-order Taylor estimate for the whole displacement on one array.

## Section 6 — centred fine predictor (L5333–5901)
Entirely new compared to Part D. Distinguish D=fine force difference, D_spacing=N^-1/3; R=R_f, not averaging τ; local b=N^-0.09, not group radius. The lemma tests independent launch marks augmented by independent coarse offsets, not actual interacting paths. Each selected pair uses all sources except itself. A matching is chosen on coarse marks only. Restoring offsets has three layers: frozen independent signed integrals; full coupled absolute product bound via near-identity joint Jacobian at pair-dependent times; nested partitions restored using signed conditional Bernstein and a last positive-product bound.

| ID | Lines | node | deps | reuse / size |
|---|---|---|---|---|
| F-FP1 | 5333–5370 | exact smooth odd radial regularisation matching first 8 spatial moments of physical core difference, invert ordered moment matrix; force cap and auxiliary rho comparison | S1,S3 | NEW 650 |
| F-FP2 | 5371–5387 | predictor y_i^(j) actual reference acceleration excluding assigned partner, all sources and time weights, local scale conventions | S2,FP1 | NEW 150 |
| F-FP3 | 5388–5410 | independent jitter offsets; exact conditional densities/bayes; derive bounded spatial log derivative from velocity score at later time by invert short flow block; pointwise hatted density ratio | S2,P3 | NEW 900 |
| F-FP4 | 5411–5451 new:predlemma | coarse candidate graph including slow edges for removal; weights J_ij ≤J*, any truncated deterministic horizon; exact fine predictor targets and conditional selection | FP2,FP3 | NEW 350 |
| F-FP5 | 5452–5486 | weighted tree count unbounded absolute speeds (factor factorial degree, Pruefer sum), large connected components O(p), bounded matchings chosen deterministically | FP3,P1 | NEW 950 |
| F-FP6 | 5487–5562 | near velocity multiplier Ψ, two radius/speed marks, B,C row moments (1,2,4) over independent hatted marks; full unbounded speed sums | FP3,P3 | NEW 1100 |
| F-FP7 | 5563–5625 new:sumJ,sumB,sumC | symmetric truncated row omission and reverse restoration; matching-weighted pair/triple/quadruple expectations and uniform incidence; drop c cap, derivative/B_i/C_i bounds | FP5,FP6,P1,P2 | NEW 1000 |
| F-FP8 | 5626–5667 | centred far fluctuation at coarse centres with Ψ removed, partial time intervals Bernstein, exact bias, two speed-radius individual cap, uniform all-offset position/velocity and row derivatives | FP6,FP7,P3 | NEW 1000 |
| F-FP9 | 5668–5697 | freeze other matched positions (class version), conditional independence, shell crossing/impulse cap and score locality for full and frozen | FP8,FP3 | NEW 550 |
| F-FP10 | 5698–5750 | approximate frozen own-offset position map by affine reference Taylor, keep smooth K_R nonlinear; inverse maps on radius-three in R units; C^m density approximation via change of variables | FP8,FP3 | NEW 1500 |
| F-FP11 | 5751–5765 | convolution density difference, 8 moment cancellation, conditional mean/variance and Bernstein of frozen fine work | FP1,FP9,FP10 | NEW 650 |
| F-FP12 | 5766–5819 new:product | soft-core translation majorants on dyadic shells with L¹≤min(z,d), joint offset Jacobian even at different pair times, product of positive differences | FP8,FP9,FP1 | NEW 1200 |
| F-FP13 | 5820–5835 | nested freezing conditional absolute first moment and signed mean uniform outside class | FP11,FP12 | NEW 400 |
| F-FP14 | 5836–5901 | binary partition price decays by half, feasible depth from vS≪pτ², conditional variance restoration sums, final positive product exponential bound; conclude predictor lemma | FP7,FP11–13 | NEW 900 |

Critical path: moment regularisation and log-density jitter independently (FP1,FP3); FP5 and FP6 independent once hatted law. FP7→FP8→FP9→FP10→FP11. FP12 uses jointly coupled derivative control, not independence; then FP13→FP14. No physical predictor-step comparison here; §7 consumes this one-interval predictor theorem with deterministic truncation. This proof does not by itself remove the slow velocity cutoff or restore all dropped output pairs.

## Section 7 — two-level restart of fine predictor (L5902–9908)
Core new proof (no analogue in D). The exact target new:sum is signed sum over the *actual original short-step reference works* of centred D on each averaging interval, allowance O_L(P_I) omissions. Independence only at deterministic endpoint arrays and auxiliary offsets. Canonical coarse lists at same launch times agree; source lists fixed, only output restrictions change. Inner current comparison uses frozen displacement, outer suffix uses a signed propagation increment, not absolute propagation. All symbols in this section are local to h,d,ell triples and fine cutoff.
| ID | Lines | node/interface | deps | reuse / size |
|---|---|---|---|---|
| F-R1 | 5903–6005 new:sum | fixed averaging interval, predictor all sources except partner + global guard clipping, coefficient at common time, exact target reference work and canonical list changes | FP4,C17 | NEW 700 |
| F-R2 | 6006–6060 ag:suffix | two deterministic restart grids, inner h,d,ell=h1; outer h1,d1,ell=τ; actual P_I aggregate charges and common canonical lists | C5,R1 | NEW 500 |
| F-R3 | 6061–6276 | auxiliary h_m then outer contact geometry inherited from square error at preceding length; convex sorted-coordinate affine covering of omitted actual paths; reference tube closure and outer revised a1 | C2,C4,C9,G28 | NEW 1600 |
| F-R4 | 6277–6491 | outer and auxiliary smallest-pair bootstrap, sigma,u0,D' exclusions, direct near-speed tests, optional outer stronger D row, safe-source exclusion and small exterior a_small(v), square comparison only | R3,C7–C10,X1–X5 | NEW 2100 |
| F-R5 | 6492–6563 | fixed guard integral on common [a0',T], velocity at common a0', smooth row L and product multiplier c; nonzero multiplier implies no clipping, selected initial matching multiplier=1 | FP6–8,R1 | NEW 850 |
| F-R6 | 6564–6630 new:probe | augmented offset joint Jacobian for disjoint positive witness tuples, shell conditional cost (z/R)^2, small-scale auxiliary predicates unaffected by varied variable; trimming even with dependent predictor | FP12,R1,R5 | NEW 1200 |
| F-R7 | 6631–6809 new:Ashort,Along,geometry,weightedA | positive coarse tuple mass/ball geometry, repeated force source mean, conditional martingale concentration with replacement envelope, hatted offset correction, fine transfer and full-source rows | R6,X2–X5,P1,P5 | NEW 1800 |
| F-R8 | 6810–6868 | shell derivative and absolute translation weights W,U and coefficient variation; uniform positive fine weights, dyadic speeds, cap | R6,FP12,C13 | NEW 500 |
| F-R9 | 6869–7190 new:movingpowers,other | moving marker profiles and smoothed lag sup, fixed-array signed changes, disjoint nonadjacent triples, 8th-order conditional moment cancellation with multiplier, restore free offsets | R5–R8,FP10–14 | NEW 1900 |
| F-R10 | 7191–7335 new:di | large target displacement charge on own positive marker, third past-edge test, direct pair boundary two-time estimate (min(yz²,zy²)), tiny boundary exclusion and current multiplier cost | R3,4,6,8 | NEW 1250 |
| F-R11 | 7336–7432 | large third source displacement, two tube witness tests and four distinct labels, transfer auxiliary edge geometry between arrays without transferring fine support | R10,R6,G10 | NEW 950 |
| F-R12 | 7433–7553 new:arbitrary,arbitraryW | arbitrary omitted-source tube tests/windows, selective shell deletion, outer weighting of omitted paths and microstep covering/column secants | R6,R10,R11,C10 | NEW 1200 |
| F-R13 | 7554–8036 new:prop | propagated velocity errors, annular omission, near-edge distinct and coincidence cases, weighted regular matrix light/heavy expansion, omitted errors sparse/dense tube weights | R7,R10–12,C8–C11 | NEW 3000+ (split many) |
| F-R14 | 8037–8078 new:loc | local microstep third-label impulse remainder on positive common guards; keep direct pair distinct, apply propagation bound with local prefactor | R12,R13 | NEW 400 |
| F-R15 | 8079–8347 | marker excess at common profile, outer sharper marked exterior estimate with u_m and four-mark test, direct and other partner time weighting, compare exact relative positions | R9–14,R4 | NEW 1800 |
| F-R16 | 8348–8496 | common minimum multiplier, ordinary inner position and coefficient error, direct pair boundary support, separate excess multiplier small/large source witness estimates | R13–15,R8 | NEW 1300 |
| F-R17 | 8497–8777 sg:error (tail and step error) | outer signed impulse approximate Jhat with cutoff r=dplus/λ; weighted tail via refined geometry, clipping, offset discrepancy; heavy matrix additional speed exclusion and weighted step error | R7,R10–16 | NEW 2100 |
| F-R18 | 8778–9300 sg:sum (signed test and refined moments) | exact Vlasov perturbation from frozen impulse, coupled suffix shift Q, row derivatives and matching weights; signed two-moment cancellation against D′, quadratic variance, refined weighted impulse geometry | R17,FP12,R9 | NEW 2100 |
| F-R19 | 9301–9460 sg:impulseweight | weighted moment proof four trees, repeated leaves and conditional replacement concentration with tube-local mass, projection/convexity | R18,R7 | NEW 1200 |
| F-R20 | 9461–9590 | restore offsets in stages, derivative-of-shell translation majorant (integrable 1+σ power), five-vertex prices retaining same-edge dependence, bisection and product exponential | R18,R19,FP14 | NEW 1250 |
| F-R21 | 9591–9656 | translated visits on Z+Q with same independent offsets and clipped map, positive witness transfer test; exact sign of suffix predictor subtraction and final error via sg:error | R16–20 | NEW 650 |
| F-R22 | 9657–9798 | inner current frozen displacement at new r=dplus N^-0.0115, hatted exterior partial impulse and inverse-cube bounds; compare current predictor to shifted version and remove multiplier | R6,R8,R12,C7 | NEW 950 |
| F-R23 | 9799–9908 | signed shifted vs Vlasov current by 8 moment cancellation; slow-speed omission; exact telescoping nested grids, final canonical lists and projections | R2,R9,R16,R21,R22,FP14 | NEW 1000 |

Dependency note: R18's apparent use of R19 is a forward reference to independent moment estimates; R19 uses geometry based on coarse positive trees, not signed estimate R18. R17 weighted-tail refined ball mass also uses the independent weight-cover lemma in R18 before applying conditional concentration. R13 and R17 preserve S0 source array through all new output deletions. R4 is the explicit repair of the false extension of inner h²a1/ε to h1,d1. R21's translated probes require proof of the same global near-identity derivative in arbitrary-time joint map, with Jhat fixed on revealed array. This closes only fine reference work; physical comparison and closure in §8.

## Section 8 — closure, longer blocks and consequences (L9909–11572)
This is a third independent scale/selection mechanism, not the old block argument with its horizon renamed. In particular `macro:score` is signed after summing old blocks, never an absolute bound for each old block. The local T is N^(-160558/10^6), not the final physical horizon; local D is N^(-163409/10^6), not spacing.

| ID | Lines | node | deps | reuse / size |
|---|---|---|---|---|
| F-M1 | 9909–9971 | longer-block deterministic grouping, exact macro scales and interpolants | S3,G1 | NEW 500 |
| F-M2 | 9972–10081 | ordinary/secondary and mild/strong tests, common acceleration removal, trigger and pre-threshold tracking | G3–G8,M1 | NEW 1000 |
| F-M3 | 10082–10256 macro:occupation | integrated exterior occupation on tents including high absolute velocity subdivision, provisional exterior budget and old-block deferral | M2,G2,G15, stress | NEW 1400 |
| F-M4 | 10257–10445 reg:choices | four partner rows, direct cases, strict feasibility for slab/spacing parameters, deterministic-slab product erasures | M1–2,P1–5 | NEW 1100 |
| F-M5 | 10446–10519 | separated double visits to sampled erased sources, bounded per-slab catalogue, independence by disjoint witnesses | M4 | NEW 900 |
| F-M6 | 10520–10602 | small-speed capacity via new negative scalar cutoff and integrated occupation | M3, stress | NEW 950 |
| F-M7 | 10603–10679 macro:list,macro:one | large/small-speed slab lists, box refinement, secondary witness, length and probability budget | M4,M6,G10 | NEW 900 |
| F-M8 | 10680–10839 | ordinary first-attainment intervals, rescue predecessor h, three reference tree tests and separated source/target visits | M4–7 | NEW 1500 |
| F-M9 | 10840–11014 | transported phase centres, sampled source lists, fast first list and slow regular matching, chronological rooted forest | M3,M7–8 | NEW 1800 |
| F-M10 | 11015–11135 macro:moderate | arbitrary prefix moderate-impulse count with R'=D/D', one final-list factor, separate two-time position witness and velocity catalogue, continuity of exterior stop | M5–9 | NEW 1400 |
| F-M11 | 11136–11179 macro:score | compare two fixed sets on old blocks, missing versus added labels, bounded group virial and displaced charge | M10,G15,stress | NEW 700 |
| F-M12 | 11180–11273 eq:omittedabs | projections, annular absolute rows, summation of bounded omitted and exceptional regular component work | M11,C2,C5,G15 | NEW 900 |
| F-M13 | 11274–11311 main | one common list, telescoping exact endpoint primitive, fine remainder on shortened interval, signed total | M12,R23,LG17,C17 | NEW 550 |
| F-M14 | 11312–11335 I:close | mesh extension; positive likelihood stop; KL and marginal TV; constants independent of confidence B in leading term | M13,L3 | D final pattern, NEW dependency audit, 500 |
| F-M15 | 11336–11465 paths:results,paths:fixed,paths:integrated | small-distance per-step and large-distance flux count, full trajectory mean error, uncut reference force | M14,C2,C17,X1–5 | NEW 1200 |
| F-M16 | 11466–11503 corework:bound | uniform core absolute weighted work O(ε), use encounter count at ε and selected-set stress | M12,M15,stress | NEW 450 |
| F-M17 | 11504–11572 flux:eq | conditional expectation flux, density bound via common translation and spatial log Hessian, excess mass convolution, marginal weak equation | M14–15,S2 | NEW 1000 |

Proof order within M3–M11: work on every prefix satisfying provisional budgets; prove integrated occupation independent of final score; derive regular estimates and small-speed capacity, entry/forest count, moderate-impulse bound; improve exterior bound, exclude stop, then compare signed scores. No use of M11 to prove its own provisional hypotheses. M14 cannot be applied until deterministic stress/fast/long theorems in §§10–12 are proved.

## Section 9 — weak observables and Maxwellian tails (L11573–11830)
Headline weak:result: fix scalar φ with bounded continuous phase derivatives through order 4 (including 0), defined on a neighbourhood of time interval; φ and D_v²φ have continuous time derivatives; |D₀φ|≤Cφ(1+|v|), |D₀D_v²φ|≤Cφ. Let μ_N=q∑δ_Z, ν_N=μ_N−f_t, Jφ=∫f∇vφ dv, L_fφ=D₀φ+E·∇vφ−K*Jφ (scalar contraction). Under I:result, with probability ≥1−Cφ exp(−cφ p), uniform t residual |⟨ν_N(t),φ_t⟩−⟨ν_N(0),φ₀⟩−∫⟨ν_N,L_fφ⟩|≤Cφ p/N. Signed marginal flux against ∇vφ has time-primitive sup ≤Cφ p²/N. For weak:clt, additionally decay of derivatives f through 5 and bounded field derivatives through 4; for any fixed finite family times t_j and ψ^j∈C_b⁴, vector √N⟨ν_N(t_j),ψ^j⟩ converges in law to centered Gaussian with covariance Cov_f₀(φ^i₀,φ^j₀) for the backward adjoint L_fφ=0, terminal ψ^j. Allow singular covariance. Thermal: replace score assumption with bounded phase derivatives of A^b=−∇v log f−γv through 3 for fixed γ>0; all other hypotheses unchanged (including strengthened CLT regularity when used). Example exact initial density proportional to exp(−√(1+|x|²)−γ|v|²/2+ψ), arbitrary ψ∈C_b^∞, no smallness or symmetry.

| ID | Lines | node | deps | reuse / size |
|---|---|---|---|---|
| F-W1 | 11573–11643 weak:result | observable-parametric centered rows and pair work, signed weak residual and exact projection sign | M13–14,LG/FP/R,stress | Part A fluctuation patterns, NEW 1200 plus generalization of upstream |
| F-W2 | 11644–11667 | signed marginal flux via expectation and excess/bounded pieces | W1,M17 | NEW 500 |
| F-W3 | 11668–11714 weak:clt | backward Volterra adjoint on C_b⁴, uniform derivative bounds, terminal time and iid vector CLT | S2,W1 | A adjoint pattern, NEW 900 |
| F-W4 | 11715–11761 I:thermal | smooth Maxwellian perturbation local solution and modified score derivatives, spatial log bounds | S2,S4,M17 | E energy/score pattern, NEW 850 |
| F-W5 | 11762–11802 I:coretails | exact centered energy derivative, positive definite softened Coulomb, lower bound with tunable small operator norm | W4,L2,P4, shared potential | NEW 800 |
| F-W6 | 11803–11830 | thermal likelihood stop and entropy, transfer all path/weak results | W1–5,M14–17 | NEW 550 |

Use the observable-parametric interfaces from the outset for row moments, endpoint primitives, guard/weight propagation, and stress tests. Specializing score only at closure avoids duplicating dozens of fine predictor estimates; no alteration to the previously checked Part A declarations.

## Section 10 — repulsive stress (L11831–12336): exact D/F crosswalk
Compared the two frozen TeX sections directly (D L1424–1872; F L11831–12336), including unlabelled transitions. D nodes below refer to its approved PLAN. For every SAME WITH OTHER PARAMETERS row the intended general interface is D's statement with a radial-profile record replacing its hardwired `dimForce p r = p.lam * min(r^(1−sigma),r^-2)`; do not edit D. Prove comparability c g₀≤g≤C g₀, exact outer branch r≥1, exact inner branch r≤3/4, smooth/derivative bounds on positive r; constants depend on ζ. No monotonicity in transition is assumed. Generic infrastructure independent of the force can actually be shared.

| F node/label and lines | D node/lines | classification; exact difference | deps/size |
|---|---|---|---|
| F-T1 III:eq:data L11843–11854 | D1 1436–1447 | SAME WITH OTHER PARAMETERS; g instead of min, ζ constant, otherwise same N^D, kλ,E | S1 / 250 |
| F-T2 III:eq:action L11855–11880 | D1 1448–1470 | SAME WITH OTHER PARAMETERS; identical kinetic/chord density except force profile | T1 / 500 |
| F-T3 III:eq:Y and budgets L11881–11912 | D2 1472–1501 | SAME WITH OTHER PARAMETERS; excursions identical, μ F specifies 1/r beyond2 | T1,T2,V2 / 800 |
| F-T4 III:thm:goal,input L11913–11921 | D3 1503–1510 | SAME WITH OTHER PARAMETERS; J≤C₀Z and prefix input identical | T5–T12 / 250 |
| F-T5 III:eq:acc,U L11922–11959 | D4 1514–1548 | SAME WITH OTHER PARAMETERS; need F≍λμ² outside and μ derivative bounds | T2 / 750 |
| F-T6 III:eq:C L11960–12033 | D5,D6 1550–1622 | SAME WITH OTHER PARAMETERS; c₀=∫g not 1+1/(1+a), use ∫₀ʳg not r^(1+a)/(1+a), derivative and comparability | T3,T5 / 1100 |
| F-T7 III:eq:slack L12034–12044 | D7 1624–1633 | SAME; force-free convex chord variation | X / 100 |
| F-T8 determinant bound L12045–12077 | D8 1645–1666 | SAME; F explicitly clarifies clipped Lipschitz potential has same transport. D X1–X4 as shared proof | X / 500 adapter |
| F-T9 III:eq:cube L12078–12104 | D9 1668–1690 | SAME WITH OTHER PARAMETERS; actual pressure uses g, matrix identity and overlap force-free | T8 / 650 |
| F-T10 III:eq:fast L12105–12123 | D10 1692–1709 | SAME WITH OTHER PARAMETERS; F upper envelope suffices | T9 / 600 |
| F-T11 III:eq:mix, B L12124–12148 | D11 1711–1734 | SAME WITH OTHER PARAMETERS; replaces monotonicity inside core by two-sided comparability; use uniform C not monotone g | T9–10 / 800 |
| F-T12 III:eq:plane,III:eq:CIgoals L12149–12169,12049 | D12,D13 1736–1757 | SAME WITH OTHER PARAMETERS; geometric sums and continuation same | T9–11 / 750 |
| F-T13 III:cor:growing,III:eq:score,III:eq:scalar L12170–12229 | D14 1759–1817 | SAME WITH OTHER PARAMETERS; use new c and profile, no norm bound on g scalar itself | T3,T4,T6 / 950 |
| F-T14 sel:signed L12230–12281 | none | DIFFERENT; endpoint Hessian instead of chord Hessian, time jumps/free derivative weighted by s²μ with coefficient independent of L, no spatial error folded in | T13 / NEW 900 |
| F-T15 III:cor:bumps L12282–12336 | D15 1819–1871 | SAME WITH OTHER PARAMETERS; same bumps and absorption, new c; nominal T≥k | T13 / 700 |

Actual D Lean implementation ties `StressParams` to a hardwired `dimForce` in Stress/Setting.lean, `correctionC` in Stress/Correction.lean. Do not instantiate D force-specific conclusions directly. A hypothetical generalization changes that structure and the correction primitive only at the interface level, with proved profile contracts (not new headline hypotheses). Reuse force-free Coarea/Convex/Packing parts as available; otherwise create F-local wrappers/statements once approved.
