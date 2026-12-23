# Part F — Phase 1 plan (incremental)
Source: frozen Coulomb-739.tex at main d363ef499741d75ddbc7212aee6e2384bf6ead24; L denotes source lines. This file is cumulative, not yet F1-ready. No Lean statements or changes to D/E. Estimated proof lines refer to split declarations of at most 150 lines.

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
