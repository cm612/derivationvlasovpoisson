<!-- Plan of 30 December, from reading only; proposed Lean statements were not type-checked. Orders take precedence. -->
# Plan 2: Variants/ZeroDensity (cor:zero, TeX 2045-2160)
Paths relative to lean/RieszChaos. Read-only audit. Proposed statements are not type-checked.

## 0. Main conclusions
* Four sorries: Variants/ZeroDensity.lean:182 (tv), :190 (contiguity), :296 (process), :312 (overlap).
* No black-box reduction to the positive theorems exists, neither in the paper nor in Lean. The paper uses
  ftilde = (1-N^-2) f + N^-2 g: it depends on N, does NOT solve Vlasov with its own field (O(N^-2) error), and its
  log-derivatives are only <= C_lam N^{4 lam} (or <= C ftilde^{-lam} pointwise). Every existing chain lemma takes a fixed
  `BaseProfile` (bounded Lipschitz score, exact Vlasov) and returns `exists C` / a limit. It cannot be instantiated.
* So the chain must be generalised to a weighted "score field". About 260 modules of the ProcessFinal/UniformTV/
  Contiguity/MicroBelow closure mention BaseProfile (147 in VarSup), 45 use boundedness of the score directly.
  This is comparable to a second pass over the whole positive formalisation. Recommendation: do NOT start it before
  the positive headline theorems close (they themselves are still `sorry`: Main/TheoremMain.lean:154,171,189,812,863,
  Main/TheoremProcess.lean:354; micro/mid/sign open). Do now only the independent analytic jobs Z1-Z5 and Z6 (reductions).
* The empirical-only statement (process) is NOT easier: the proof of the field comparison works on the event |Lambda|<=M
  (change of measure from F_s to G_s, VarSup/ProcessFieldCost.lean:30, ProcessCriteria.lean:18), so it needs the likelihood
  of ftilde although the conclusion does not mention it.

## (a) Status
| flat-profile item | file | status |
|---|---|---|
| FlatProfile, mass one, product probability | Variants/ZeroDensityDefs.lean:22 | proved |
| LinearisedData exists (weighted Schur, f^{-1/4}) | ProofsB/Target1Closed (m3_target1_closed), Flat*.lean | proved |
| centred basis | ProofsB/ZeroBasis.lean:329 | proved |
| adjoint representative | ProofsB/FlatAdjoint.lean:200 | proved |
| empirical Gaussian model | ProofsB/I1ZeroEmpirical.lean:37 | proved |
| score L^2/weights, field bound, force weighted bounds | FlatBasic.lean:130,318; FlatOperatorBounds.lean:415,545,700,776 | proved |
| frame, measure preserving flow | FlatVlasovFrame.lean:105-192 | proved |
| strong => flat | I1StrongFlat.lean:16 | proved |
| exists_flatProfile | via exists_strongProfile (open elsewhere) | not one of the four sorries |
| HS / spectral resolution for flat A_t, any likelihood or tv statement | -- | MISSING (grep in Flat*: none) |

Where positivity / log f enters the positive chain:
 1. likelihood `pathLogRatio` and its time derivative (VarSup/OverlapSource.lean:247,273; LikelihoodParticle/Law) -- needs f_s>0
    along PARTICLE paths (not characteristics); meaningless for f.
 2. contiguity: VarSup/LikelihoodContiguity.lean:19 (limit of Lambda).
 3. TV: VarSup/UniformTV.lean:16 uses P.Joint = joint path convergence including Lambda (CylinderData.lean:67), then
    ProjectionSequence (change of measure with exp Lambda).
 4. process: VarSup/ProcessFinal.lean:19 (stopping on Lambda prefix); `VarSupExperiment` (CylinderData.lean:18) is indexed by
    `hf : BaseProfile`.
 5. overlap: VarSup/OverlapConclusion.lean:18 (hf : BaseProfile 2), Main/TheoremOverlap.lean:~138 via lemma_micro_coulomb
    (StrongProfile, itself sorry).
 6. micro: VarSup/ProcessMicroBelow.lean:13 (BaseProfile, bounded Lipschitz score in ProcessGrad*, Msh*, Ind*, Shl*).

## (b) Jobs that are useful now (independent of the rewrite)
### Z1 (medium). Propagation of flatness, TeX 2064-2065.
theorem flat_propagation {α T f} (hα : IsRieszExponent α) (h : FlatProfile α T f) (n : ℕ) (hn : 0<n) (ell) (hl : ell ∈ Ioo (0:ℝ) 1) :
 ∃ C, 0≤C ∧ ∀ t ∈ profileTimeInterval T, ∀ z, ‖iteratedFDeriv ℝ n (f t) z‖ ≤ C * f t z ^ (1-ell)
Proof: f t = f 0 ∘ Φ 0 t (density identity, FlatVlasovFrame.lean:147). All derivatives of order >=1 of Φ 0 t bounded,
because E_s = K * rho_s has bounded derivatives of all orders (rho_s uniformly Schwartz, K locally integrable) and
Gronwall on the variational equations. Faà di Bruno: finite sum of D^m f0(Φ) * products of D Φ; each |D^m f0(Φz)| <= C f t z^{1-ell}.
Splits: Z1a field jets bounded; Z1b flow jets (look at VarSup/PicardFlowJet, PicardODEHigher for reusable lemmas); Z1c Faà di Bruno.
### Z2 (easy-medium). Envelope, TeX 2066-2071.
theorem flat_envelope (h : FlatProfile α T f) : ∃ g0 : Phase → ℝ, (∀ z, 0 < g0 z) ∧ ContDiff ℝ ∞ g0 ∧ ∫ g0 = 1 ∧
 (∀ n k, ∃ C, ∀ z, japaneseBracket z ^ k * ‖iteratedFDeriv ℝ n g0 z‖ ≤ C) ∧
 (∀ n, ∃ C, ∀ z, ‖iteratedFDeriv ℝ n g0 z‖ ≤ C * g0 z) ∧ ∃ C, ∀ z, f 0 z ≤ C * g0 z ^ 2
g0 = c Σ_{k∈ℤ^6} e^{-<z-k>} a_k, a_k = sup_{|z'-k|≤3} sqrt(f 0 z') (rapidly decreasing in k; some a_k>0 by mass one).
|D^n e^{-<z-k>}| ≤ C_n e^{-<z-k>} gives the log-derivative bounds; choosing k nearest to z (distance ≤ sqrt6/2) gives f0 ≤ C g0^2.
### Z3 (medium). Uniform weighted log-derivative bounds, TeX 2079-2085, 2095-2108.
Define g t := g0 ∘ Φ 0 t, ft η t := (1-η) f t + η g t. For 0<η≤1/2 and lam∈(0,1/2):
 (i) ft>0, ∫ ft η 0 = 1, g t ≥ 0 Schwartz, f t ≤ C (g t)^2.
 (ii) ∀ n≥1, ‖iteratedFDeriv ℝ n (ft η t) z‖ ≤ C_{n,lam} (ft η t z)^(1-2*lam) * ... and therefore
      ‖D^n ft‖ / ft ≤ C_{n,lam} η^(-2 lam), C independent of η.
      Proof: |D^n f_s|/ft ≤ C (f_s/ft)^{1-2 lam} f_s^lam ft^{-2 lam}, ft ≥ η g_s, (f_s/g_s^2)^lam ≤ C, f_s/ft ≤ 2. For g_s: |D^n g_s| ≤ C g_s ≤ C ft/η is NOT enough;
      use η|D^n g_s|/ft ≤ C η g_s/ft ≤ C (chain rule with bounded flow jets: |D^n g_s| ≤ C_n g_s needs g0 log bounds and flow jets).
 (iii) score psi = ∇_v log ft: |psi| ≤ C_lam ft^{-lam}; |psi z - psi z'| ≤ C_lam ‖z-z'‖ (w z^2 + w z'^2), w = ft^{-lam}.
      (ft^lam uniformly Lipschitz; on segments shorter than half endpoint value / Lip use the derivative bound, else triangle.)
      Check: the paper's lam here is small and arbitrary; state (iii) for lam∈(0,1/4).
### Z4 (easy). TV coupling, TeX 2072-2076.
tvDistPaper (initialProductLaw (ft η 0) N) (initialProductLaw (f 0) N) ≤ N*η, and the same for productLaw at time t and for
pushforwards by S t and marginals (pushforward and marginals do not increase tvDistPaper).
### Z5 (easy). Field difference, TeX 2076-2078: ‖D^j (E[ft η t] - E[f t])‖_∞ ≤ C_j η. (E linear in density.)

### Z6 (easy-medium). Conditional closure of overlap (ORDERS 14:22 item 5).
theorem corollary_zero_overlap_of_regularised {T f} (hf : FlatProfile 2 T f)
 (g : ℕ → ℝ → Phase → ℝ)
 (hcpl : ∀ (N) (S), IsRieszParticleFlow 2 S → ∀ s t, 0≤s → s≤t → t≤T →
    tvDistPaper (particleLaw S (f s) (t-s)) (productLaw f t N) ≤
    tvDistPaper (particleLaw S (g N s) (t-s)) (productLaw (g N) t N) + 2/(N:ℝ))
 (hest : ∀ ε>0, ∃ C≥0, ∀ N S, IsRieszParticleFlow 2 S → ∀ s t, 0≤s → s≤t → t≤T →
    tvDistPaper (particleLaw S (g N s) (t-s)) (productLaw (g N) t N) ≤ C*(N:ℝ)^ε*overlapError N (t-s)) :
 ZeroOverlapEstimate T f
Proof: 1/N ≤ N^{-coulombOmega} ≤ overlapError (coulombOmega ≤ 1; check), N=0 separately (both sides: one-point space).
hcpl follows from Z4 (η=N^-2). hest is exactly the generalised theorem_overlap, i.e. the generalised lemma_micro_coulomb.
Analogous closures for tv/contiguity are possible but their hypothesis would be essentially the whole statement; not worth it.

## The generalisation (design, not writer-ready jobs)
Data: structure RegProfile := f (flat, Vlasov), g (positive transported envelope), N-dependent ft = (1-N^-2)f+N^-2 g, with
 score ψ = ∇_v log ft, weight w_lam = ft^{-lam}, |ψ|≤C w, |Δψ|≤C|Δz|(w²+w'²), field E = E[f] + O(N^-2), residual of the
 product identity eq:source: extra O(N η) = O(1/N). Characteristics unchanged.
Layers to redo, in order (each is a batch of the size of an existing prefix family):
 1 majorants/kernel bounds with weights w² per endpoint, density factor ft^{1/2} (Proofs/RegKernel*, Be*, SchurOperator;
   flat analogues of weighted Schur exist in Flat*); 2 backward solution bounds |R|≤C w² w'² and L^p, p∈(4/3,3/2);
 3 shells / independent paths (Shl*, Msh*, Ind*) with weights (weights constant along characteristics);
 4 VarSup/Process* (field, quadratic, likelihood of ft), CLT for varying bounded arrays; 5 Projection*/UniformTV/Contiguity;
 6 micro (mid, sign, micro_*) with polynomial losses η^{-2 lam}=N^{4 lam}: check every strict margin in eq:midtable and
   eq:scales (no fixed power may be lost, smallest margin N^-0.000735; lam free, so fine) -- the Lean statements of
   lemma_mid/lemma_sign currently quantify over StrongProfile and would need new N-uniform versions.
Cheapest way to make layer 6 reusable NOW: whoever writes micro/mid/sign proofs should parametrise constants by
 (flow bounds, log-derivative bound L of the density) and record polynomial dependence on L. Today they give only `∃ C`.

## (c) Suspicious
* No statement found false. ZeroOverlapEstimate includes N=0 (rhs 0^ε*0=0): true since Config 0 is a point.
* corollary_zero_overlap has α=2 and FlatProfile existence only from StrongProfile existence (open at α=2): possibly vacuous
  non-emptiness, not a falsity.
* Paper proof: the CLT step "recentring against ftilde_0 gives approximants with the same limiting error" and the
  uniformity of all weighted constants are only sketched; expect real work there.
* Since theorem_main_* are themselves open and need StrongProfile above shortProofThreshold, the flat version at
  α ≥ shortProofThreshold also needs the generalised micro lemma, not only VarSup.
