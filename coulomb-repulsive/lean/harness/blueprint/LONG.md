# G1–G13 — long excursions, full-system repulsive argument (Gate D2b)

All results concern fixed prefix s of a fixed final selected set A (n labels embedded in all N). FullStress.Valid explicitly identifies the actual exterior forces. There is no arbitrary relative acceleration hypothesis in the headline; negativeTentBudget is derived from occupation in G13. Constants uniform in paths, scale H, level rho, time prefix and tests. D48/G5 and D50/G8–G9 are blocking in audit; complete calculations below. Proofs must be split into ≤150-line sublemmas. Finite centers/groups only at fixed data and level: no measurable optimizing choices inside probability. Extended sums for actual level budgets, finite counting and compact support established by D2.

## G1/G3: tents, heights and incidence (~800 lines)
In τ=Ht time extend M_i=Σ_{l≠i∈A}(1+r_il)^-3 by zero off [0,Hs]. M_i≤n−1≤k, measurable bounded. ell>0, eta=L^-8>0. Let tent(t,h,u)=(h−|u−t|)_+. Admissible h≥0 satisfy ell h²≤eta and ell∫tent M≤eta. h=0 allowed, continuous in h and t by dominated convergence on fixed bounded h neighborhoods (M compact support); closed subset [0,√(eta/ell)] so maximum attained. h=√(eta/(k ell)) admissible since ∫ tent=h² and M≤k; h(t)≥this positive value. At maximum at least one constraint saturated, otherwise continuity allows increase. Moving center from t to t' and lowering height by |t−t'| (truncate at0), tent pointwise decreases by triangle inequality, thus admissible at t'; reverse gives 1-Lipschitz. For not-long duration d<θ max h (θ=1/200), choose max attained on compact exc, tent height≥(1−θ)max h throughout; since r_ij≤1, M_j≤C(1+M_i) and actually M_j≤C M_i on pair with M_i≥1/8 (distance compare, include i term). ell d∫_e(M_i+M_j)≤C θ eta/(1−θ)≤fixed fast c for N large.
Observation ν_t on times u and l≠i in A has density ell/eta·tent·(1+r_il)^-3 w.r.t. Lebesgue×counting, restricted prefix. Mass≤1 by first height constraint. If <1 then ell h²=eta. For t∈long excursion e, duration d≥θ max_e h≥θ h(t), so one of left/right portions of e from t of length≥θ h(t)/2. On that segment tent≥(1−θ/2)h(t)≥h/2 and companion r≤1 ⇒ weight≥1/8; mass≥(ell/eta)·h/2·θh/2·1/8=θ/32=8κ₀. If mass=1 trivial.
Fix dyadic U=2^floor(log₂h) so U≤h<2U. Cell C length θU/64; a centre of any long e in C yields one-sided companion residence length≥θ U/2. Choose side with length≥this; within C all such same-side intervals share a segment length≥θ U/2−θ U/64≥θ U/4, tent of each chosen centre≥U−(θU/2+θU/64)≥U/2 there. At most two e per fixed companion in C (their disjoint interiors and duration≥θU≫cell length); hence for side with at least half of e, at least quarter as many distinct companion labels, and on shared segment M_i≥count/(32). Pick one centre on this side; height constraint ⇒ ell·U/2·θ U/4·count/32≤eta, bound count≤C eta/(ell U²). This proves G3 observation_incidence for all possible centres, not only selected chains.

## G4 discarded-cell estimates (~600 lines)
At each scale U use expanded cells C* = [left−3U,right+3U]. At fixed scale their overlap bounded by constant depending θ; number touching interval ends O(1), at most 2k excursions per anchor cell, so boundary discard ell·count≤C ell k². For exterior threshold ∫_{C*}|f_i|/H²>L^-1, ≤L times integral count via Markov over cells and overlap, incidence ≤2k per anchor. Cost ≤C L ell k E/H≤CL ell J² by E≤Bk and J≥k. For rapid observers threshold (2ell U/eta)∫C* fastObsM_i>κ₀ use incidence G3 bound C eta/(ell U²), multiply threshold ⇒ number times ell ≤ C ell/U · sum over anchors/cells ∫ fastObsM. Time integral of fastObsM ≤C_D J²: since |W_il|>1 ⇒ original |w|>H, on dyadic B>H with B/2<|w|≤B, radius ≤R≥1 count in τ≤(2H/B)·C R J² by D10; sum R≥1 dyadic weighted R^-3, and B dyadic weighted H/B. Hence cost ≤C ell J²/U. U≥(1/2)√(eta/(k ell))≫1 for large N because kλ≤N^-Δ. U≤√(eta/ell) may be large if λ tiny, but a centre of a long e also h≤d/θ≤HT/θ≤8N^{2D}/θ; therefore number of used scales O_D(L) (lower>1). Finally discard e with ∫(|V_i'|+|V_j'|)>1: ell times count ≤C ell/H(B+kE) by disjoint excursions per pair and μ=1 on r≤1 (D4); B≤CLJ² and E≤Bk. Each discarded weight d_e+sum_b term≤C as D2. Thus long_discard_budget ≤C L^A ell J². This applies to a union of all bad cells and e; count repeated exclusions only increases upper bound.

## G5 / D48: length of observed chords — complete paper proof (~1600–2100 lines)
Fix clean long e and centre t, h=h(t), transform s=t+h y, y∈[-1,1], a0=ell h²≤eta, n0=eta/a0≥1 (positive real, not integer number of labels). Observation density per l in y = n0^-1 (1−|y|)(1+r_l)^-3. Clean ensures entire tent base inside prefix. Negative budget becomes a0∫_{-1}^1 (1−|y|)M_all,i(t+h y)dy≤δ0=L^-1. For any source l with r_l≤R, relative acceleration in y bounded C_R a0 M_all,i: if source at distance≤2R+2 of anchor then both forces bounded by absolute ell (core cap1), M term weight bounded below c_R. Other sources far, segment between anchor and l stays ≥r_j/2>1, derivative≤C r_j^-3, displacement≤R. Include mutual force using term of l (self contribution zero). This is full_relative_force, with scale h² factor after transformation. No bound on absolute velocities.
1. Labels that have r_l>1/4 somewhere in base: components of sublevel r_l<1/4 open intervals relative [-1,1], possibly touching an endpoint but each has at least one end r_l=1/4 (because elsewhere >1/4). On such component [b,d], relative vector path with both endpoint limits exists (continuous) and bounded r_l≤1/4. Its difference from affine interpolant = negative Dirichlet Green integral of vector second derivative; kernel at x,y is [(min(x,y)-b)(d-max(x,y))/(d-b)]≥0 ≤(y-b)(d-y)/(d-b)≤min(y-b,d-y)≤1−|y|. Hence uniform error ≤∫ (1−|y|)|X''| ≤Cδ0. Derive Green identity by integrating twice and subtracting affine interpolation; holds for AC first derivative, actual full forces continuous on compact relative separation, so C² on interior, endpoint extension via matching derivatives. At endpoint with r=1/4, project affine interpolant on its unit direction; affine scalar starts 1/4. If it ever lies in strip [-ρ_*-Cδ0,ρ_*+Cδ0], for N large strip half-width ε0<1/8, the absolute affine slope ≥(1/8)/(d-b). Thus time fraction in strip ≤16ε0. If no visit, cost0. Weight 1−|y| concave nonnegative, its average on interval at least half maximum: integrate triangles from maximizer to endpoints. Therefore weighted fraction ≤32ε0. On component (1+r_l)^-3 comparable to1 fixed (r≤1/4), weighted observation fraction ≤Cε0 of that component's original mass. Countably many disjoint components (rational witnesses); all small radii r≤ρ*<1/4 lie inside them. Sum all such labels, total mass≤1 ⇒ cost C(ρ*+δ0). End values exactly1/4 without any >1/4 belong to next class.
2. Labels always r_l≤1/4: at most C n0, because (1+r_l)^-3≥(5/4)^-3, ∫_{-1}^1(1−|y|)=1, mass≤1. For each, r_l>0 and C² interior. Put N_l(y)=# selected non-anchor neighbors j with r_j≤r_l, including l. Radial derivative formula r''=(|x'|²−(n·x')²)/r+n·x''; first term ≥0. For each source j, relative force radial component is a0 n·(Fcal(x_l−x_j)−Fcal(x_i−x_j)) with x_l−x_i=r n (orientation either, norm invariant). Full force uses Fcal(z)=z min(|z|^-σ,|z|^-3), Fcal(0)=0; extend sums to all j with self term 0. For r_j≤r_l the segment between these relative positions lies within radius2r_l≤1/2. Core derivative D Fcal = |x|^-σ(Id−σ n⊗n) ≥(1−σ)|x|^-σ Id ≥(1−σ)(2r_l)^-σ Id. Integrate along segment: even if it crosses 0, one-dimensional restriction absolutely continuous since derivative singularity |u-u0|^-σ integrable (σ<1), exact secant limit by splitting and joining continuous endpoint. Contribution ≥cσ a0 r_l^{1−σ} per counted closer label. For all other sources r_j≤1/2, segment within3/4 core so nonnegative (same monotonicity). For r_j>1/2, segment min radius≥r_j−r_l≥r_j/2; derivative of Fcal on either side sphere r=1 ≤Cσ (1+r_j)^-3, piecewise secant across sphere valid by continuity and at most two crossings. Contributions ≥−Cσ a0 r_l(1+r_j)^-3. Source j=i term nonnegative. Thus r_l''≥cσ a0 N_l r_l^{1−σ}−C a0 M_all,i r_l. This is radial_repulsion_lower in scaled τ, multiply by h² for y.
3. Remove negative term. f(y)=C a0 M_all,i(t+h y) continuous on compact base (full distinct paths, including endpoints one-sided), nonnegative; ∫(1−|y|)f≤Cδ0≤1/2 eventually. Dirichlet G(y,z)=(1+min(y,z))(1−max(y,z))/2≥0≤1−|z|. On C([-1,1]), K g=∫G f g, positive operator norm≤Cδ0≤1/2. Neumann series g=Σ_{j≥0}K^j1 converges uniformly by geometric tail, 1≤g≤2; satisfies g=1+Kg, endpoints1. Differentiate kernel expression splitting at z=y by FTC, boundary cancellation gives −g''=fg (C² inside and continuous endpoint derivatives). Extend C² outside via endpoint quadratic jets; not used physically. Define z(y)=∫_{-1}^y g^-2(s)ds, strictly increasing derivative in [1/4,1]; inverse C² by one-dimensional chain/inverse (endpoints one-sided), u(z(y))=r_l(y)/g(y). Differentiate: u_z=g r_l'−g' r_l, u_zz=g²(g r_l''−g''r_l)=g³(r_l''+f r_l). Then u_zz≥cσ a0 N_l u^{1−σ} since r_l=g u and g≥1. Thus u convex, u>0, dy≤4 dz.
4. Fix α∈(0,1) small. At any y the selected l with rank N_l<α n0 number ≤α n0 (sort distances; ties counted inclusively so rank≥position in sorted order). Their total mass ≤α by weighting n0^-1(1−|y|)(1+r)^-3≤n0^-1(1−|y|). For remaining l on shell R/2<u≤R and N_l≥α n0, u_zz≥cσ α eta (R/2)^{1−σ}. Put V=√(α eta) R^{1−σ/2}. Where |u_z|>V, monotone derivative means decreasing and increasing branches each traverse shell radii width≤R/2 with speed≥V; change of variable/FTC gives total length≤2R/V=2 R^{σ/2}/√(α eta) even on arbitrary measurable subset. Where |u_z|≤V, the monotone derivative can increase at most 2V on entire interval with such derivative; integrate u_zz≥0 and lower bound on indicated measurable subset to obtain length≤2V/[cσ α eta(R/2)^{1−σ}]≤Cσ R^{σ/2}/√(α eta). Rank measurable by finite comparisons of continuous distances. Therefore sum over shells R=2^-j ρ*, j≥0 covers all 0<u≤ρ*, geometric sum finite because σ>0. On r_l≤ρ* we have u≤ρ*. Multiply dy factor≤4, density≤1/n0 and at most C n0 always-small labels, giving Cσ ρ*^{σ/2}/√(α eta). Combine with leaving labels C(ρ*+δ0) and α. Choose α=κ₀/4, then c_* sufficiently small depending σ,κ₀ so Cσ c_*^{σ/2}/√α≤κ₀/4, define ρ*=c_* eta^{1/σ}. Last contribution ≤κ₀/4, first term tends 0 as N large, force total ≤κ₀. No uniformity as σ→0 asserted. This proves long_chord_lower, and all constants before data and observers.

## G6/G7: observations, chain and midpoint (~1000 lines)
Restricted ν_t drops ends tent depth<L²: tent integral on both tails each of length≤L² is ≤L⁴ total, M_i≤k, mass ≤ell k L⁴/eta=o(1). If h<L² this estimate still covers whole tent but N large h≥√(eta/(kell))≫L². Rapid velocity observers removed mass≤κ₀ by clean cell threshold (tent≤2U, base inside expanded cell). Small chords removed ≤κ₀ by G5. Initial mass≥8κ₀ leaves≥5κ₀ eventually; restriction measurable, finite, positive, normalizedObservation actual probability supported retained set (not default 0). Map to unit direction; probability and support via measurable scaledN.
For each e fixed, choose t0=p, next=min(q,t+h(t)/64); every nonterminal step length≥√(eta/(kell))/64>0, so finite (bound length/min+1), terminal q. Store predecessor Option; concatenate finite families enumerating e by V2 at fixed level. At cell length θU/64, at most two centres from one e at scale U (steps starting at these centers ≥U/64 unless terminal). Incident probability incoming: direction law based on predecessor observation, outgoing based on current; endpoints Dirac. For independent observations at each link use same sampled direction at both endpoints, telescope rank-one projectors; X5 rankOne_sine ⇒ d_e≤Σ D_t, D_t=expected |v×w| for adjacent independent laws. Finite product probability exact.
Group by U, cell midpoint t_*, unit cubes in 6 coordinates (x_i(t_*),U V_i(t_*)). For any centre t with h∈[U,2U), one-sided residence at least θ U/2, d_t≥U/2 over it. Negative weighted full M bound δ0 gives integrated relative acceleration of anchor/companion ≤C δ0/U there using full_relative_force, r≤1. Mean relative velocity over that interval ≤2/(θ U/2)=C/U from relative position endpoints; variation ≤Cδ0/U; at t hence |W|≤C/U. To extend to midpoint t_*, distance |t_*−t|≤θ U/128; entire segment inside tent where d_t≥U/2. On prefix before relative radius hits fixed R, acceleration integral ≤C_R δ0/U, displacement from affine ≤C_R δ0, choose R>2(1+C·θ) first then N large so no first hit. Thus midpoint position distance≤C and U·velocity difference≤C. In group, anchors' six marks within one unit cube, companions within C ⇒ group label diameter≤C. A label may belong to only bounded many groups per fixed scale/cell because every group's cube lies within fixed C of that label's six mark. At most two e per companion per anchor/cell and at most two centers per e, so pair at most four occurrences; each label incident ≤4n_G. (If anchor convention i<j, orientation fixed; counting ordered incidences adds factor ≤2.) This proves group_midpoint_facts.

## G8/G9 / D50: extreme tent comparison — complete paper proof (~1400 lines)
Let K group at scale U, midpoint t_*, labels S_G. Include bases of all centres and each immediate predecessor (recorded in centre family). If t' centre and t predecessor, t'−t≤h(t)/64, 1-Lip heights gives h(t')≥63 h(t)/64 and ≤65 h(t)/64, so h(t')*64/65≤h(t)≤h(t')*64/63 and |t'−t|≤h(t')/63. For centres in same cell |t'−t_*|≤θ U/128 and h'∈[U,2U). Consequently predecessor h≥64U/65, h≤128U/63, center shift≤2U/63+θU/128. All bases contain [t_*−3U/4,t_*+3U/4] (subtract shift from radius ≥.984U), inside [t_*−3U,t_*+3U] (sum<2.1U). Clean enlargement C* contains latter, so base union I_G is a single closed interval [a_G,b_G] inside prefix. Extreme left/right endpoint attained by some finite tent, anchor in S_G even if predecessor (same anchor). For u≥t_* and s between t_* and u, choose tent [a,b] with b=b_G. d_G(u)=min(u−a_G,b_G−u), so |s−u|+d_G(u)≤b_G−s; this ≤3U, and s−a≥3U/4 because t_*≥a+3U/4. Therefore |s−u|+d_G(u)≤4 min(s−a,b−s)=4 d_t(s). For u≤t_*, reverse with extreme left endpoint. This argument at u=s also gives d_G(s)≤4 d_t(s) on appropriate half of I_G.
Compare each label j to anchor i* of that extreme tent, starting at t_* where mark diameter bound gives |R|≤C0, |W|≤C0/U. Until relative separation reaches R0 choose R0 twice the max affine bound C0+3C0 plus margin. By full_relative_force, relative accel ≤C_R0 ell M_all,i*. Integrate from t_* to u twice: error in position ≤∫|s−u| C_R0 ell M ds≤4C_R0 δ0; velocity error times d_G(u) ≤4C_R0 δ0 by same geometric inequality. Thus choose N large after fixed R0 so separation stays below R0, exclude first exit by continuity. Since d_G≤3U, obtains |R|+d_G|W|≤C uniformly on both halves; triangle via anchor proves pairwise comparison. Then 1+r_jl comparable to 1+r_i*l for arbitrary l (add fixed position diameter), with self indices included via 1+M_j, so M_j+1≤C(1+M_anchor). Apply positive tent budget to each extreme: ell∫ half d_G M_j≤C ell∫ d_t M_anchor+C ell U²≤C eta; ell U²≤eta (centre h≥U). As labels close all times, 1+M_j≥c n_G. On central interval of size ≳U with d_G≳U, integral ≥c U² n_G ⇒ ell U² n_G≤C eta.
For interior I'_G where d_G≥L², contains [t_*−U/2,t_*+U/2] since U≥c√(eta/(kell))≫L². Relative |W|≤C L^-2. For any anchor i, clean C* exterior impulse≤L^-1. Internal force row ≤C ell√(k M_i) by C-S (F_H≤C ell(1+r)^-2); integrate on I'_G using weight d_G:
ell∫√(kM_i)≤√(kell) (ell∫ d_G M_i)^1/2 (∫_{I'} d_G^-1)^1/2≤C√(kell eta L).
Log integral ≤2 log(3U/L²)≤C_D L since U≤HT/θ, lower U≫L². Thus anchor velocity varies o(1) on I'; any companion compared to anchor at each time gives same O(1) bound, enough χ ratios.
For any centre/predecessor (i,t) in group, observation support uses d_t≥L², and d_G≥d_t since its base inside I_G, so supported I'_G. Retained |V_l−V_i|≤1 plus |V_j−V_i|≤CL^-2≤1 gives |V_l−V_j|≤3. Distances to l comparable after adding1; markedWeight c_jl≥ell(1+r_jl)^-3 for j≠l (inner r^-σ≥1, outer r^-3), diagonal exactly ell handles observed l=j. ν normalizing mass≥5κ₀, tent≤h(t)≤C U. Thus ω_t density≤C ell U/eta (1+r_il)^-3 ≤C U/eta c_jl on I'_G, as measure domination (nonnegative integrals). This proves G9; no extra geometric assumption or arbitrary extension across base. Common observation choose first centre by finite min, same bound; probability genuine, support interior.
Group velocities comparable absolutely ⇒ χ_G(b)=sup over finite labels and compact I' comparable to every χ_i there by logχ Lip1 and all speed differences O(1); sum over frames ≤C (choose one velocity, lattice sum). Cost a_i=κ/U+∫_{I'}(metricK+Σ c P), A_G sum. At fixed scale each time lies in bounded number of extended cells; a label in bounded number of groups per cell by G7. Thus summed χ_G·integral≤C∫Σ_b,i χ_i (metricK+Σ cP)≤CLJ (F7). κ/U term: per cell label overlap constant, at most O(1+HT/U) cells, ∑_b χ_G≤C, total ≤C κ k (1+HT)/U≤C k since U≫1 and κ(1+HT)≤1 (polynomial H,T). Hence sumA bound.

## G10 supporting gaps (~550 lines)
For fixed trimmed frame b, metric ball contains all projected path points and chords on prefix by F6. Common probability ω_G supported I',finite labels, integrable Z (compact time and finite paths), barycentre z_G in same convex closed ball by triangle integral. K_G=∂φ(z_G) compact nonempty subset B1 (X1). For i∈S_G, t∈I', observed (s,l), compare dξ(Z_i(t)) along path i to s then chord i→l at s: square triangle ≤2 of each squared increment, F6 gives ≤C(U∫_{I'}K_i+P_il(s))≤C(U a_i+P_il(s)). Integrate against any incident or common observation law; G9 domination ≤C eta^-1 U c_il gives ≤C L^8 U a_i, uniform ξ and t. If support ξ at Z_i(t), gap there 0, then E_ωG Dξ(Z_l(s))≤Cκ+C L^8 U a_i≤C L^8 U a_i by square bound. For any ξ∈K_G, its mean gap is ∫φ(Z_l)−φ(z_G), minimal among slopes by supportCost at z_G (for all ξ a(ξ)≥ ξ·z_G−φ(z_G)), hence ≤same. Compare back to Z_i(t) using square triangle integrated common law, obtaining Dξ(Z_i(t))≤C L^A U a_i uniformly every support ξ,t. Pointwise compare again to observed Z_l(s) in any incident law: sup over ξ of Dξ at observation bounded by C L^A U a_i+C P_il(s) independent of ξ, then integrate with G9. Sup finite/measurable because K_G compact and supportCost continuous jointly in ξ and z (compact max); approximate countable dense subset or max continuous. This proves group_gap_bound.

## G11 angular allocation (~650 lines)
For plane P, assign group to nearest integer frame to velocity of its first anchor at t_*; |frameVec b|≤N^{D+2} eventually and χ_G≥c absolute. Width w_G(y)=sup_{ξ,ξ'∈K_G}(ξ−ξ')·y. For any chord z−z', difference of two slopes paired with it bounded by sum of four gaps Dξ(z),Dξ(z'),Dξ'(z),Dξ'(z') (affine constants cancel exactly). y_G is difference of means at t_*±U/8 inside I'; apply uniformly to each label and average, width≤C L^A U A_G/n_G. For incident observation direction (0,Pv), chord at time s divided by length r>ρ_*; log cost 1/ρ*=c^-1 L^{8/σ}. Apply G10 for anchor and observed mark (K_G arbitrary slopes), yielding width mean ≤C L^A U a_anchor. For endpoint Dirac use anchor and companion gap, length ρ≥1/2. Each label incident ≤4 n_G, sum incident Wπ≤C L^A U n_G A_G.
Map K_G by linear functional rows y_G,(0,Pv),(0,Pw). Absolute determinant=(U/4)|Pv∧Pw| since y_G time component t_+−t_−=U/4. X5 determinant_widths gives |K_G||Pv∧Pw|≤C L^A (A_G/n_G) w_G((0,Pv)) w_G((0,Pw)). Integrate independent incident directions; D_P=E planeCross≤1. Thus sqrt(|K_G|)D_P≤sqrt(|K_G| D_P)≤C L^A sqrt(A_G/n_G) (W^-+W^+) using sqrt product ≤half sum. Sum centers q∈G to get sqrt(|K_G|)s_G≤C L^A U√n_G A_G^{3/2}; cube both sides and use ell U² n_G≤Cη≤C ⇒ (ell |K_G| s_G²)^{1/3}≤C L^A A_G. K_G subset unit ball ⇒ finite volume, Lebesgue toReal legitimate.
For fixed scale and assigned frame b, s_b=Σ_G s_G; if s_b=0 no price. Else atom weights a_G=s_G/s_b sum1. X1 atomic_support_volume yields convex Lip1 φ_b with |∂φ_b(z_G)|≥|B1|a_G; repeated barycentres allowed (merge weights, still ≥each). Finite sites, choose independently in finitely many frames with positive sums. For each G left side ≥c ell^{1/3} s_G/s_b^{1/3}; sum G gives c ell^{1/3}s_b^{2/3}. Sum b ≥ell^{1/3}(Σ_b s_b)^{2/3}; RHS cost Σ_G A_G ≤CΣ_G χ_G(b) A_G since assigned χ_G≥c, controlled by G9 sumA (arbitrary convex tests, F7). Raise power 3/2 ⇒ ell Σ_b s_b≤C L^A √ell J^{3/2} (no dependence on optimizing φ). Sum O(L) scales and three coordinate planes, use |v×w|≤Σ_{planes} |Pv∧Pw|, rank-one triangle G6. This proves long_angle_bound; n_G≥1 since group has centres.

## G12 changes of gradients and long theorem (~650 lines)
Use original given smooth tests (trim far frames by F6, cost C ell k² even after restriction). In each group and frame choose one support slope ξ_G at z_G (X1, finite selection). At entry and exit replace gradient on chord by ξ_G using D7 slack, endpoint gaps from G10, then divide by ρ≥1/2. Follow random directions from G6: for change v→w at fixed slope, vector v((0,Pv)·ξ)-w((0,Pw)·ξ) norm≤||v⊗v−w⊗w||·||Pᵀ ξ_space||≤|v×w| by X5. For change slope at fixed incident link direction v, cost |(0,Pv)·(ξ_G−ξ_G')|, bounded by four gaps at same observed chord (link uses predecessor observation, predecessor tent in successor group even different scales). G10 applicable to both group slopes; radius>ρ_* divide =log loss. Sum these costs over incidences using ≤4n_G per label, as for widths. Endpoint weight min χ^-χ^+ ≤ C χ_G at every centre of e because clean e gives ∫(|V_i'|+|V_j'|)≤1. For direction errors sum b (≤C) then G11 angle price. Remaining weighted price per scale:
ell Σ_G,b χ_G U n_G A_G ≤C√(ell k) Σ χ_G A_G (ell U² n_G≤Cη and n_G≤k), then ≤C L^A√ell J^{3/2} via G9, J≥k. Sum scales O(L). Add G4 discarded long arcs weight≤C L^A ell J². This is V:affineprices, uniform level and tests.
## G13 / D16 endgame (~350 lines)
ExteriorOccupation at each t for fixed final A gives prefix M_all−M_A≤Cocc L⁴ (H time change only). For tent height h, ell∫tent M_all≤eta + Cocc L⁴ ell h²≤(1+Cocc L⁴)L^-8≤L^-1 eventually. Full paths and distinctness inherited on prefix, same exterior bound integrable. Any retained deep e fast or long by G1 for c from F8. Nonnegative levelBudget all ≤ fast + long (possibly overlap, fine), measure integration over ρ∈[1/2,1] and sup over tests/scales; all measurable for full retained set by V2, no need choose fast/long optimizers measurably. F8 bound C L^A(N^{σ/2}√λ J^{3/2}+λJ²), G12 factor √ell≤√λ. Since σ/2<δ/4, fixed strict power gap absorbs log powers (S3), choose Cinput,N₀ after fixed δ,σ etc. Thus prefixInput for δ'=δ/4 (stronger than only Z≤2k, which is all needed). Invoke D13,D14,D15. With λ=localLambda=s²/W², W=bumpW>0, s=scatterS>0, multiply by W², √λ W²=sW, λW²=s². L+N^{δ/4}≤Cδ N^{δ/4}. This is dimensionless-to-physical estimate block_work_rescaled. The conversion of physical block trajectories and rescaled test functions to StressData and FullStress, plus occupation and exterior from actual process, belongs B1/B4/B5 in D2c, not headline hypotheses.

## Witness conventions for the exact interfaces
Z: n=1, k=1, T=1, zero constant path and zero exterior, fixed D=5, Δ=δ=1/100, 0<σ<δ/2 and λ=N^(-1-Δ), N large; zero or affine test.

S: n=2 straight distinct relative path with constant nonzero impact offset and relative speed 1/2 crossing level 3/4 deeply, exterior cancels bounded internal force; λ=N^(-1-Δ), T=5, k=2, ext bound fixed.

L: a symmetric repulsive two-body radial excursion with minimum 1/16, level 3/4, λ=N^(-δ) / (2N^ε₀) for a fixed tiny ε₀>0; energy gives duration comparable λ^-1/2. Extend before/after by >10√(eta/ell) and put remaining N−2 particles sufficiently far apart/from the pair. Smooth ODE continuous dependence away from zero preserves transverse level crossings, positive minimum, slow speeds, clean cells, small exterior and negative budget; take H=1,D=5,N large. Then rho*<1/32 for fixed small c. This is a nontrivial witness; empty family is also legitimate.

At fixed time/level all sums over actual finite families; any proof-size below is total, to subdivide into ≤150-line lemmas. No witness used as a premise in final statements. For full witness the pair scattering comes from the radial ODE r''=2λ r^(1−σ) up to r=1, energy r'^2=4λ(r^(2−σ)−r_min^(2−σ))/(2−σ), and local extension outside; choose T polynomial and extBound positive. API names checked in lean/Names-D2b.lean, output NAMES-D2b.txt.

## Exact Lean statements

### group_cost_sum

Size ~200 lines. Nonvacuity: L, convex zero tests. Constants: fixed data then C,N0 before p,a,groups,tests,scale.

```lean
theorem group_cost_sum (D Delta sigma B : ℝ)
    (hD : 0 < D) (hDelta : 0 < Delta) (hσ : 0 < sigma) (hσ' : sigma < 1/2) (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ {n d : ℕ} (p : StressParams) (a : StressPaths n),
    fixedStressParams p D Delta sigma B → N₀ ≤ p.N → StressData p a →
    ∀ full : FullStress p a, full.Valid p a → ∀ (P : CoordinateProj d) H s rho, (d=1 ∨ d=2) →
    speedScale p H → s ∈ Icc 0 p.T → rho ∈ Icc (1/2:ℝ) 1 → negativeTentBudget p a full H s rho →
    ∀ fam : CentreFamily n, fam.Valid p a H s rho →
    ∀ tests : FrameTests d, (∀ b ∈ tests.frames, ConvexLip (tests.test b)) →
      (∀ b ∈ tests.frames, ‖frameVec b‖ ≤ (p.N:ℝ)^(p.D+2)) →
    ∀ j : ℤ,
      (∑ K ∈ (groupKeys p a H s fam).filter (fun K => K.scale=j), ∑ b ∈ tests.frames,
        groupChi p a H s fam K b*groupCost p a P H s fam K b (tests.test b)) ≤
        C*logScale p.N*stressJReal p a s
```

### group_gap_bound

Size ~300 lines. Nonvacuity: L and convex zero test. Constants: fixed data,c then C,A,N0 before paths and slopes.

```lean
theorem group_gap_bound (D Delta sigma B c : ℝ)
    (hD : 0 < D) (hDelta : 0 < Delta) (hσ : 0 < sigma) (hσ' : sigma < 1/2) (hB : 0 ≤ B)
    (hc : 0 < c) :
    ∃ C A : ℝ, 0 < C ∧ 0 ≤ A ∧ ∃ N₀ : ℕ, ∀ {n d : ℕ} (p : StressParams) (a : StressPaths n),
    fixedStressParams p D Delta sigma B → N₀ ≤ p.N → StressData p a →
    ∀ full : FullStress p a, full.Valid p a → ∀ (P : CoordinateProj d) H s rho, (d=1 ∨ d=2) →
    speedScale p H → s ∈ Icc 0 p.T → rho ∈ Icc (1/2:ℝ) 1 → negativeTentBudget p a full H s rho →
    ∀ fam : CentreFamily n, fam.Valid p a H s rho → ObservationLower p a H s c fam →
    ∀ K ∈ groupKeys p a H s fam, ∀ b : Frame, ‖frameVec b‖ ≤ (p.N:ℝ)^(p.D+2) →
    ∀ φ : Space (d+1) → ℝ, ConvexLip φ →
      IsProbabilityMeasure (groupObservation p a H s c fam K) ∧
      Integrable (fun z : ℝ × Fin n => frameZ a P H z.1 b z.2)
        (groupObservation p a H s c fam K) ∧
      groupBary p a P H s c fam K b ∈ Metric.closedBall (frameCenter a P H b) (metricRadius p) ∧
      (∀ i ∈ groupLabels p a H s fam K,
        let cost := C*(logScale p.N)^A*heightUnit K.scale*
          groupLabelCost p a P H s fam K b φ i
        (∀ t ∈ groupInterior p a H s fam K, ∀ ξ ∈ groupSlopes p a P H s c fam K b φ,
          supportGap φ (frameCenter a P H b) ξ (frameZ a P H t b i) (metricRadius p) ≤ cost) ∧
        ∀ z ∈ groupTentPoints p a H s fam K,
          (∫⁻ y, ENNReal.ofReal (sSup ((fun ξ => supportGap φ (frameCenter a P H b) ξ
            (frameZ a P H y.1 b y.2) (metricRadius p)) '' groupSlopes p a P H s c fam K b φ))
              ∂normalizedObservation p a H s z.2 c z.1) ≤ ENNReal.ofReal cost)
```

### group_width_price

Size ~250 lines. Nonvacuity: L and φ=0 (slopes {0}). Constants: fixed data,c then C,A,N0 before trajectories and φ.

```lean
theorem group_width_price (D Delta sigma B c : ℝ)
    (hD : 0 < D) (hDelta : 0 < Delta) (hσ : 0 < sigma) (hσ' : sigma < 1/2) (hB : 0 ≤ B)
    (hc : 0 < c) :
    ∃ C A : ℝ, 0 < C ∧ 0 ≤ A ∧ ∃ N₀ : ℕ, ∀ {n : ℕ} (p : StressParams) (a : StressPaths n),
    fixedStressParams p D Delta sigma B → N₀ ≤ p.N → StressData p a →
    ∀ full : FullStress p a, full.Valid p a → ∀ (P : CoordinateProj 2) H s rho,
    speedScale p H → s ∈ Icc 0 p.T → rho ∈ Icc (1/2:ℝ) 1 → negativeTentBudget p a full H s rho →
    ∀ fam : CentreFamily n, fam.Valid p a H s rho → ObservationLower p a H s c fam →
    ∀ K ∈ groupKeys p a H s fam, ∀ φ : Space 3 → ℝ, ConvexLip φ →
      let b := assignedFrame p a H s fam K
      let slopes := groupSlopes p a P H s c fam K b φ
      let U := heightUnit K.scale
      let m := ((groupLabels p a H s fam K).card:ℝ)
      let A_G := groupCost p a P H s fam K b φ
      width slopes (groupTimeRow p a P H s fam K b) ≤ C*(logScale p.N)^A*U*A_G/m ∧
      (∑ q ∈ groupCentres p a H s fam K, (
        incidentWidth P slopes (incomingLaw p a H s c (fam.centre q))+
        incidentWidth P slopes (outgoingLaw p a H s c (fam.centre q)))) ≤
          C*(logScale p.N)^A*U*m*A_G ∧
      (ell p H*(volume slopes).toReal*(groupPlaneSum p a P H s c fam K)^2)^(1/3:ℝ) ≤
        C*(logScale p.N)^A*A_G
```

### long_angle_bound

Size ~300 lines. Nonvacuity: L actual linked directions; zero angle allowed. Constants: fixed data,c then C,A,N0 before full paths/family.

```lean
theorem long_angle_bound (D Delta sigma B c : ℝ)
    (hD : 0 < D) (hDelta : 0 < Delta) (hσ : 0 < sigma) (hσ' : sigma < 1/2) (hB : 0 ≤ B)
    (hc : 0 < c) :
    ∃ C A : ℝ, 0 < C ∧ 0 ≤ A ∧ ∃ N₀ : ℕ, ∀ {n : ℕ} (p : StressParams) (a : StressPaths n),
    fixedStressParams p D Delta sigma B → N₀ ≤ p.N → StressData p a →
    ∀ full : FullStress p a, full.Valid p a → ∀ H s rho, speedScale p H →
    s ∈ Icc 0 p.T → rho ∈ Icc (1/2:ℝ) 1 → negativeTentBudget p a full H s rho →
    ∀ fam : CentreFamily n, fam.Valid p a H s rho → ObservationLower p a H s c fam →
      ell p H*(∑ q, angleCost p a H s c (fam.centre q)) ≤
        C*(logScale p.N)^A*Real.sqrt (ell p H)*(stressJReal p a s)^(3/2:ℝ)
```

### long_passage_bound

Size ~350 lines. Nonvacuity: L real passage, zero test. Constants: fixed data then C,A,N0 before full paths,H,P,rho,tests.

```lean
theorem long_passage_bound (D Delta sigma B : ℝ)
    (hD : 0 < D) (hDelta : 0 < Delta) (hσ : 0 < sigma) (hσ' : sigma < 1/2) (hB : 0 ≤ B) :
    ∃ C A : ℝ, 0 < C ∧ 0 ≤ A ∧ ∃ N₀ : ℕ, ∀ {n d : ℕ} (p : StressParams) (a : StressPaths n),
    fixedStressParams p D Delta sigma B → N₀ ≤ p.N → StressData p a →
    ∀ full : FullStress p a, full.Valid p a → ∀ (P : CoordinateProj d) H s rho, (d=1 ∨ d=2) →
    speedScale p H → s ∈ Icc 0 p.T → rho ∈ Icc (1/2:ℝ) 1 → negativeTentBudget p a full H s rho →
    ∀ tests : FrameTests d, tests.Valid →
    levelBudget p a P H s rho tests (fun i _ e => longPassage p a H s i e) ≤
      ENNReal.ofReal (C*(logScale p.N)^A*
        (Real.sqrt (ell p H)*(stressJReal p a s)^(3/2:ℝ)+ell p H*(stressJReal p a s)^2))
```

### affine_green_error

Size ~100 lines. Nonvacuity: X affine on [-1,1],delta=0. Constants: exact bound.

```lean
theorem affine_green_error (X : ℝ → Pos) (hX : ContDiff ℝ 2 X)
    (b d δ : ℝ) (hb : -1 ≤ b) (hbd : b < d) (hd : d ≤ 1) (hδ : 0 ≤ δ)
    (hint : (∫ y in Icc b d, (1-|y|)*‖deriv (deriv X) y‖) ≤ δ) :
    ∀ t ∈ Icc b d,
      ‖X t-chord ((t-b)/(d-b)) (X d) (X b)‖ ≤ δ
```

### green_neumann

Size ~150 lines. Nonvacuity: f=0,g=1. Constants: exact smallness.

```lean
theorem green_neumann (f : ℝ → ℝ) (hf : ContinuousOn f (Icc (-1:ℝ) 1))
    (hpos : ∀ y ∈ Icc (-1:ℝ) 1, 0 ≤ f y)
    (hsmall : (∫ y in Icc (-1:ℝ) 1, (1-|y|)*f y) ≤ 1/2) :
    ∃ g : ℝ → ℝ, ContDiff ℝ 2 g ∧ g (-1)=1 ∧ g 1=1 ∧
      (∀ y ∈ Icc (-1:ℝ) 1, 1 ≤ g y ∧ g y ≤ 2 ∧
        g y=1+(∫ z in Icc (-1:ℝ) 1, dirichletGreen y z*f z*g z)) ∧
      ∀ y ∈ Ioo (-1:ℝ) 1, -deriv (deriv g) y=f y*g y
```

### radial_repulsion_lower

Size ~220 lines. Nonvacuity: L at turning point radius1/16. Constants: sigma then c,C before full paths,H,τ,l.

```lean
theorem radial_repulsion_lower (sigma : ℝ) (hsigma : 0 < sigma) (hsigma' : sigma < 1/2) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ {n : ℕ} (p : StressParams) (a : StressPaths n),
    p.sigma=sigma → StressData p a → ∀ full : FullStress p a, full.Valid p a →
    ∀ H s τ, speedScale p H → s ∈ Icc 0 p.T → τ ∈ Ioo 0 (H*s) →
    ∀ i l, i ≠ l → scaledR a H τ i l ≤ 1/4 →
      deriv (deriv (fun u => scaledR a H u i l)) τ ≥
        c*ell p H*(nearRanks a H τ i l:ℝ)*(scaledR a H τ i l)^(1-p.sigma) -
        C*ell p H*prefixFullM p a full H s τ i*scaledR a H τ i l
```

### convex_shell_time

Size ~120 lines. Nonvacuity: u constant positive with S empty, or positive quadratic & shell. Constants: sigma,c then C before u,R,a,S.

```lean
theorem convex_shell_time (sigma c : ℝ) (hσ : 0 < sigma) (hσ' : sigma < 1)
    (hc : 0 < c) :
    ∃ C : ℝ, 0 < C ∧ ∀ (u : ℝ → ℝ) (b d R a : ℝ),
      b < d → 0 < R → 0 < a → ContDiff ℝ 2 u → ConvexOn ℝ (Icc b d) u →
      ∀ S : Set ℝ, MeasurableSet S → S ⊆ Ioo b d →
      (∀ z ∈ S, R/2 < u z ∧ u z ≤ R ∧ c*a*R^(1-sigma) ≤ deriv (deriv u) z) →
      volume S ≤ ENNReal.ofReal (C*R^(sigma/2)/Real.sqrt a)
```

### radial_groundstate_transform

Size ~60 lines. Nonvacuity: g=1,z=id,u=r quadratic,f=0. Constants: exact transformation.

```lean
theorem radial_groundstate_transform (g r z u f : ℝ → ℝ)
    (hg : ContDiff ℝ 2 g) (hr : ContDiff ℝ 2 r) (hz : ContDiff ℝ 2 z)
    (hu : ContDiff ℝ 2 u)
    (hpos : ∀ t ∈ Ioo (-1:ℝ) 1, 0 < g t)
    (hode : ∀ t ∈ Ioo (-1:ℝ) 1, -deriv (deriv g) t=f t*g t)
    (hz' : ∀ t ∈ Ioo (-1:ℝ) 1, deriv z t=(g t)^(-2:ℝ))
    (hu' : ∀ t ∈ Ioo (-1:ℝ) 1, u (z t)=r t/g t) :
    ∀ t ∈ Ioo (-1:ℝ) 1,
      deriv (deriv u) (z t)=(g t)^3*(deriv (deriv r) t+f t*r t)
```

### negative_from_occupation

Size ~65 lines. Nonvacuity: L distant background, Cocc fixed. Constants: Cocc then N0 before full paths,H,s,rho.

```lean
theorem negative_from_occupation (C : ℝ) (hC : 0 ≤ C) :
    ∃ N₀ : ℕ, ∀ {n : ℕ} (p : StressParams) (a : StressPaths n),
    N₀ ≤ p.N → StressData p a → ∀ full : FullStress p a, full.Valid p a →
    ExteriorOccupation p a full C →
    ∀ H s rho, speedScale p H → s ∈ Icc 0 p.T → rho ∈ Icc (1/2:ℝ) 1 →
      negativeTentBudget p a full H s rho
```

### prefix_input_from_occupation

Size ~150 lines. Nonvacuity: L distant background with T polynomial≤N^5/12. Constants: D,δ,σ,B,Cocc then Cinput,N0 before data.

```lean
theorem prefix_input_from_occupation (D delta sigma B Cocc : ℝ)
    (hD : 0 < D) (hdelta : 0 < delta) (hdelta' : delta ≤ 1/100)
    (hsigma : 0 < sigma) (hsigma' : sigma < delta/2) (hB : 0 ≤ B) (hC : 0 ≤ Cocc) :
    ∃ Cinput : ℝ, 0 < Cinput ∧ ∃ N₀ : ℕ, ∀ {n : ℕ} (p : StressParams) (a : StressPaths n),
    fixedStressParams p D delta sigma B → N₀ ≤ p.N → StressData p a →
    p.T ≤ (p.N:ℝ)^(5/12:ℝ) →
    ∀ full : FullStress p a, full.Valid p a → ExteriorOccupation p a full Cocc →
      prefixInput p a (delta/4) Cinput
```

### block_work_rescaled

Size ~180 lines. Nonvacuity: L or full selection with n=0, λ=localLambda and small/zero T; exterior zero or distant. Constants: fixed δ,σ,B and occupation,score,bump,ext constants then C,N0 before full paths,lists,g,b.

```lean
theorem block_work_rescaled (delta sigma B Cocc Cscore Cbump Cext : ℝ)
    (hdelta : 0 < delta) (hdelta' : delta ≤ 1/100)
    (hsigma : 0 < sigma) (hsigma' : sigma < delta/2)
    (hB : 0 ≤ B) (hCocc : 0 ≤ Cocc) (hCscore : 0 ≤ Cscore)
    (hCbump : 0 ≤ Cbump) (hCext : 0 ≤ Cext) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ {n : ℕ} (p : StressParams) (a : StressPaths n),
    fixedStressParams p 5 delta sigma B → N₀ ≤ p.N → StressData p a →
    p.T ≤ (p.N:ℝ)^(5/12:ℝ) → p.lam=localLambda delta p.N →
    ∀ full : FullStress p a, full.Valid p a → ExteriorOccupation p a full Cocc →
    ∀ m : ℝ → Finset (Fin n), GrowingList p m →
      let W := bumpW delta p.N
      let s := scatterS delta p.N
      W^2*growingImpulse p a m ≤ C*(p.k:ℝ)^2*W*s ∧
      (∀ g : ℝ × Phase → ℝ, StressScore p Cscore g →
        W^2*|signedGrowingWork p a m g| ≤
          C*(p.N:ℝ)^(delta/4)*((p.k:ℝ)^(3/2:ℝ)*W*s+(p.k:ℝ)^2*s^2)) ∧
      ((p.k:ℝ) ≤ p.T → growingExterior p a m ≤ Cext*p.k →
        ∀ b : RemovableBumps, b.Valid p Cbump →
        W^2*|signedGrowingWork p a m (removableTest p b)| ≤
          C*(p.N:ℝ)^(delta/4)*((p.k:ℝ)^(3/2:ℝ)*W*s+(p.k:ℝ)^2*s^2))
```

### finite_centre_chains

Size ~180 lines. Nonvacuity: L actual long e, or Z empty. Constants: finite construction no constants.

```lean
theorem finite_centre_chains {n : ℕ} (p : StressParams) (a : StressPaths n) (ha : StressData p a)
    (H s rho : ℝ) (hH : speedScale p H) (hs : s ∈ Icc 0 p.T) (hrho : rho ∈ Icc (1/2:ℝ) 1) :
    ∃ fam : CentreFamily n, fam.Valid p a H s rho
```

### direction_law_facts

Size ~60 lines. Nonvacuity: L observation probability on nonzero chord. Constants: exact probability/unit support.

```lean
theorem direction_law_facts {n : ℕ} (p : StressParams) (a : StressPaths n)
    (H s t c : ℝ) (i : Fin n) (ha : StressData p a) (hH : speedScale p H)
    (hs : s ∈ Icc 0 p.T)
    (hprob : IsProbabilityMeasure (normalizedObservation p a H s t c i))
    (hsupp : normalizedObservation p a H s t c i (observationFilter p a H s t c i)ᶜ=0) :
    IsProbabilityMeasure (directionLaw p a H s t c i) ∧
    (∀ᵐ v ∂directionLaw p a H s t c i, ‖v‖=1)
```

### direction_chain_bound

Size ~120 lines. Nonvacuity: L with normalized observation mass positive. Constants: exact triangle, no adjustable constant.

```lean
theorem direction_chain_bound {n : ℕ} (p : StressParams) (a : StressPaths n)
    (ha : StressData p a) (H s rho c : ℝ) (hH : speedScale p H)
    (hs : s ∈ Icc 0 p.T) (fam : CentreFamily n) (hfam : fam.Valid p a H s rho)
    (hprob : ∀ q, IsProbabilityMeasure (normalizedObservation p a H s
      (fam.centre q).time c (fam.centre q).anchor) ∧
      normalizedObservation p a H s (fam.centre q).time c (fam.centre q).anchor
        (observationFilter p a H s (fam.centre q).time c (fam.centre q).anchor)ᶜ=0)
    (i j : Fin n) (e : ℝ × ℝ) (hij : i < j)
    (he : retainedExcursion a H s rho i j e) (hl : longPassage p a H s i e)
    (hc : cleanLong p a H s i j e) :
    excursionDirection a H i j e ≤
      ∑ q ∈ Finset.univ.filter (fun q => samePassage (fam.centre q) i j e),
        angleCost p a H s c (fam.centre q)
```

### group_midpoint_facts

Size ~260 lines. Nonvacuity: L group containing radial pair. Constants: fixed data then C,N0 before full paths/centre group.

```lean
theorem group_midpoint_facts (D Delta sigma B : ℝ)
    (hD : 0 < D) (hDelta : 0 < Delta) (hσ : 0 < sigma) (hσ' : sigma < 1/2) (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ {n : ℕ} (p : StressParams) (a : StressPaths n),
    fixedStressParams p D Delta sigma B → N₀ ≤ p.N → StressData p a →
    ∀ full : FullStress p a, full.Valid p a → ∀ H s rho, speedScale p H →
    s ∈ Icc 0 p.T → rho ∈ Icc (1/2:ℝ) 1 → negativeTentBudget p a full H s rho →
    ∀ fam : CentreFamily n, fam.Valid p a H s rho →
    (∀ K ∈ groupKeys p a H s fam,
      let U := heightUnit K.scale
      let t := longCellMid U K.cell
      let labels := groupLabels p a H s fam K
      labels.Nonempty ∧
      (∀ i ∈ labels, ∀ j ∈ labels, scaledR a H t i j+U*‖scaledW a H t i j‖ ≤ C) ∧
      (∀ i ∈ labels, ((groupCentres p a H s fam K).filter (fun q =>
        (fam.centre q).anchor=i ∨ (fam.centre q).companion=i)).card ≤ 4*labels.card)) ∧
    ∀ jScale cCell (i : Fin n),
      (((groupKeys p a H s fam).filter (fun K =>
        K.scale=jScale ∧ K.cell=cCell ∧ i ∈ groupLabels p a H s fam K)).card:ℝ) ≤ C
```

### group_tent_facts

Size ~400 lines. Nonvacuity: L with positive base depth. Constants: fixed data then C,N0 before all groups.

```lean
theorem group_tent_facts (D Delta sigma B : ℝ)
    (hD : 0 < D) (hDelta : 0 < Delta) (hσ : 0 < sigma) (hσ' : sigma < 1/2) (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ {n : ℕ} (p : StressParams) (a : StressPaths n),
    fixedStressParams p D Delta sigma B → N₀ ≤ p.N → StressData p a →
    ∀ full : FullStress p a, full.Valid p a → ∀ H s rho, speedScale p H →
    s ∈ Icc 0 p.T → rho ∈ Icc (1/2:ℝ) 1 → negativeTentBudget p a full H s rho →
    ∀ fam : CentreFamily n, fam.Valid p a H s rho → ∀ K ∈ groupKeys p a H s fam,
      let U := heightUnit K.scale
      let t := longCellMid U K.cell
      let labels := groupLabels p a H s fam K
      let base := groupBase p a H s fam K
      let inner := groupInterior p a H s fam K
      base=Icc (groupLo p a H s fam K) (groupHi p a H s fam K) ∧
      Icc (t-3*U/4) (t+3*U/4) ⊆ base ∧ base ⊆ Icc (t-3*U) (t+3*U) ∧
      base ⊆ Icc 0 (H*s) ∧ Icc (t-U/2) (t+U/2) ⊆ inner ∧
      (∀ i ∈ labels, ∀ j ∈ labels, ∀ u ∈ base,
        scaledR a H u i j+groupDepth p a H s fam K u*‖scaledW a H u i j‖ ≤ C) ∧
      (∀ i ∈ labels,
        ell p H*(∫ u in base, groupDepth p a H s fam K u*(1+localCountM a H u i)) ≤ C*tentEta p) ∧
      ell p H*U^2*labels.card ≤ C*tentEta p ∧
      ∀ i ∈ labels, ∀ u ∈ inner, ‖scaledV a H u i-scaledV a H t i‖ ≤ C
```

### group_observer_bound

Size ~180 lines. Nonvacuity: L and lower chord condition. Constants: fixed data,c then C,N0 before all groups and member.

```lean
theorem group_observer_bound (D Delta sigma B c : ℝ)
    (hD : 0 < D) (hDelta : 0 < Delta) (hσ : 0 < sigma) (hσ' : sigma < 1/2) (hB : 0 ≤ B)
    (hc : 0 < c) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ {n : ℕ} (p : StressParams) (a : StressPaths n),
    fixedStressParams p D Delta sigma B → N₀ ≤ p.N → StressData p a →
    ∀ full : FullStress p a, full.Valid p a → ∀ H s rho, speedScale p H →
    s ∈ Icc 0 p.T → rho ∈ Icc (1/2:ℝ) 1 → negativeTentBudget p a full H s rho →
    ∀ fam : CentreFamily n, fam.Valid p a H s rho →
    (∀ q, let z := fam.centre q
      observations p a H s z.time z.anchor {y | scaledR a H y.1 z.anchor y.2 ≤ observationRadius p c} ≤
        ENNReal.ofReal obsKappa) →
    ∀ K ∈ groupKeys p a H s fam, ∀ z ∈ groupTentPoints p a H s fam K,
      ∀ i ∈ groupLabels p a H s fam K,
      normalizedObservation p a H s z.2 c z.1 ≤
        ((observationBase n).restrict (groupInterior p a H s fam K ×ˢ univ)).withDensity
          (fun y => ENNReal.ofReal (C*heightUnit K.scale/tentEta p*
            markedWeight p a H y.1 i y.2))
```

### tent_height_facts

Size ~180 lines. Nonvacuity: Z or L, h positive by arithmetic. Constants: exact lower/upper, no constants.

```lean
theorem tent_height_facts {n : ℕ} (p : StressParams) (a : StressPaths n) (ha : StressData p a)
    (H s : ℝ) (hH : speedScale p H) (hs : s ∈ Icc 0 p.T) :
    ∀ i : Fin n, LipschitzWith 1 (fun t => tentHeight p a H s t i) ∧
      ∀ t : ℝ, Real.sqrt (tentEta p/(p.k*ell p H)) ≤ tentHeight p a H s t i ∧
      ell p H*(tentHeight p a H s t i)^2 ≤ tentEta p ∧
      ell p H*(∫ u, tent t (tentHeight p a H s t i) u*prefixLocalM a H s u i) ≤ tentEta p ∧
      (ell p H*(tentHeight p a H s t i)^2=tentEta p ∨
       ell p H*(∫ u, tent t (tentHeight p a H s t i) u*prefixLocalM a H s u i)=tentEta p)
```

### long_or_fast

Size ~75 lines. Nonvacuity: S or L. Constants: c then N0 before p,a,H,s,level.

```lean
theorem long_or_fast (c : ℝ) (hc : 0 < c) :
    ∃ N₀ : ℕ, ∀ {n : ℕ} (p : StressParams) (a : StressPaths n), StressData p a →
      N₀ ≤ p.N → ∀ H s rho, speedScale p H → s ∈ Icc 0 p.T → rho ∈ Icc (1/2:ℝ) 1 →
      ∀ (i j : Fin n) (e : ℝ × ℝ), i < j → retainedExcursion a H s rho i j e →
        fastPassage p a H c i j e ∨ longPassage p a H s i e
```

### observation_mass

Size ~100 lines. Nonvacuity: L at center of long e. Constants: exact κ0 fixed before input.

```lean
theorem observation_mass {n : ℕ} (p : StressParams) (a : StressPaths n) (ha : StressData p a)
    (H s rho : ℝ) (hH : speedScale p H) (hs : s ∈ Icc 0 p.T) (hrho : rho ∈ Icc (1/2:ℝ) 1)
    (i j : Fin n) (e : ℝ × ℝ) (hij : i < j) (he : retainedExcursion a H s rho i j e)
    (hl : longPassage p a H s i e) (t : ℝ) (ht : t ∈ Icc e.1 e.2) :
    ENNReal.ofReal (8*obsKappa) ≤ observations p a H s t i univ ∧
      observations p a H s t i univ ≤ 1
```

### observation_incidence

Size ~160 lines. Nonvacuity: L, cell containing one centre. Constants: C absolute before all data/cell.

```lean
theorem observation_incidence :
    ∃ C : ℝ, 0 < C ∧ ∀ {n : ℕ} (p : StressParams) (a : StressPaths n), StressData p a →
      ∀ H s rho, speedScale p H → s ∈ Icc 0 p.T → rho ∈ Icc (1/2:ℝ) 1 →
      ∀ (i : Fin n) (jScale cCell : ℤ),
        (∑ j, ∑' e : ℝ × ℝ,
          if i < j ∧ retainedExcursion a H s rho i j e ∧ longPassage p a H s i e ∧
            (∃ t ∈ Icc e.1 e.2, heightIndex (tentHeight p a H s t i)=jScale ∧
              longCellIndex (heightUnit jScale) t=cCell) then (1:ℝ≥0∞) else 0) ≤
          ENNReal.ofReal (C*tentEta p/(ell p H*(heightUnit jScale)^2))
```

### long_discard_budget

Size ~350 lines. Nonvacuity: L with no discards or boundary variant. Constants: fixed data then C,A,N0 before p,a,H,s,rho,tests.

```lean
theorem long_discard_budget (D Delta sigma B : ℝ)
    (hD : 0 < D) (hDelta : 0 < Delta) (hσ : 0 < sigma) (hσ' : sigma < 1/2) (hB : 0 ≤ B) :
    ∃ C A : ℝ, 0 < C ∧ 0 ≤ A ∧ ∃ N₀ : ℕ, ∀ {n d : ℕ} (p : StressParams) (a : StressPaths n),
    fixedStressParams p D Delta sigma B → N₀ ≤ p.N → StressData p a →
    ∀ (P : CoordinateProj d) H s rho, (d=1 ∨ d=2) → speedScale p H →
    s ∈ Icc 0 p.T → rho ∈ Icc (1/2:ℝ) 1 → ∀ tests : FrameTests d, tests.Valid →
    levelBudget p a P H s rho tests (fun i j e =>
      longPassage p a H s i e ∧ ¬cleanLong p a H s i j e) ≤
      ENNReal.ofReal (C*(logScale p.N)^A*ell p H*(stressJReal p a s)^2)
```

### full_relative_force

Size ~120 lines. Nonvacuity: L, R=1. Constants: R then C before full paths,H,u.

```lean
theorem full_relative_force (R : ℝ) (hR : 0 < R) :
    ∃ C : ℝ, 0 < C ∧ ∀ {n : ℕ} (p : StressParams) (a : StressPaths n),
    StressData p a → ∀ full : FullStress p a, full.Valid p a →
    ∀ H s τ, speedScale p H → s ∈ Icc 0 p.T → τ ∈ Icc 0 (H*s) →
    ∀ i j, scaledR a H τ i j ≤ R →
      ‖scaledAccel p a H τ i-scaledAccel p a H τ j‖ ≤
        C*ell p H*prefixFullM p a full H s τ i
```

### long_chord_lower

Size ~900 lines. Nonvacuity: L, positive r_min and ρ* smaller. Constants: fixed data then c,N0 before full paths,H,s,rho,e,t.

```lean
theorem long_chord_lower (D Delta sigma B : ℝ)
    (hD : 0 < D) (hDelta : 0 < Delta) (hσ : 0 < sigma) (hσ' : sigma < 1/2) (hB : 0 ≤ B) :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ {n : ℕ} (p : StressParams) (a : StressPaths n),
    fixedStressParams p D Delta sigma B → N₀ ≤ p.N → StressData p a →
    ∀ full : FullStress p a, full.Valid p a →
    ∀ H s rho, speedScale p H → s ∈ Icc 0 p.T → rho ∈ Icc (1/2:ℝ) 1 →
    negativeTentBudget p a full H s rho →
    ∀ i j e, i < j → retainedExcursion a H s rho i j e → longPassage p a H s i e →
      cleanLong p a H s i j e → ∀ t ∈ Icc e.1 e.2,
      observations p a H s t i {z | scaledR a H z.1 i z.2 ≤ observationRadius p c} ≤
        ENNReal.ofReal obsKappa
```

### observation_normalization

Size ~130 lines. Nonvacuity: L with lower chord event empty. Constants: fixed data and c then N0 before full paths and centres.

```lean
theorem observation_normalization (D Delta sigma B c : ℝ)
    (hD : 0 < D) (hDelta : 0 < Delta) (hσ : 0 < sigma) (hσ' : sigma < 1/2)
    (hB : 0 ≤ B) (hc : 0 < c) :
    ∃ N₀ : ℕ, ∀ {n : ℕ} (p : StressParams) (a : StressPaths n),
    fixedStressParams p D Delta sigma B → N₀ ≤ p.N → StressData p a →
    ∀ H s rho, speedScale p H → s ∈ Icc 0 p.T → rho ∈ Icc (1/2:ℝ) 1 →
    ∀ (i j : Fin n) (e : ℝ × ℝ), i < j → retainedExcursion a H s rho i j e →
    longPassage p a H s i e → cleanLong p a H s i j e →
    ∀ t ∈ Icc e.1 e.2,
      observations p a H s t i {z | scaledR a H z.1 i z.2 ≤ observationRadius p c} ≤
        ENNReal.ofReal obsKappa →
      ENNReal.ofReal (5*obsKappa) ≤ observations p a H s t i (observationFilter p a H s t c i) ∧
      IsProbabilityMeasure (normalizedObservation p a H s t c i) ∧
      normalizedObservation p a H s t c i (observationFilter p a H s t c i)ᶜ=0
```

## Difference from the paper (recorded by the chief orchestrator)

`cleanLong` asks the condition for every `t` in the excursion, i.e. for every cell which it meets; the paper (TeX 2250–2275) asks it for some centre. The Lean notion is stronger, so more excursions are discarded; `observation_incidence` holds for each `t` of the cell, and the cost count is unchanged.
