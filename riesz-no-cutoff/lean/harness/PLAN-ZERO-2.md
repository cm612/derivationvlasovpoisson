# Team D · BaseProfile dependencies for the mixture argument

## D-4. Source, stopped pair approximation, and short microscopic estimate

Read `Coulomb-subcritical-rev1.tex` at `eq:source`, `eq:stop`, `eq:approx`, `eq:independent` and `eq:affine`, and corollary proof L2072–2152. The tables use `T` for `hT`, `P` for `positive`, `C` for `classical`, `S` for `schwartz`, `E` for `field_boundedLipschitz`, `Q` for `score_boundedLipschitz`, and `M` for `initial_mass_one`. Direct projections are distinguished from narrower hypotheses needed through callees. `toC2` syntactically packages all seven fields. In a new statement replace it by the specific property in the right column. `prob₀` means initial measurability/nonnegativity and `M`, `probₛ` can be supplied directly by the family, or obtained by pushing `prob₀` through the independent transport. `P` below refers to `F N` only. Paths in the tables are relative to `ProofsB/VarSup/` and omit `.lean` unless stated.

### Source and stopped approximation

| File | Direct projections or indexed proof | Actual inputs through helpers |
|---|---|---|
| `OverlapSource` | `C`, `P`, `toC2` | Positive time-phase `C¹` density satisfying transport by the chosen `E`, and the logarithmic velocity slice identity, generic `Zero/ZplSource.zpl_source` already supplies this. |
| `ProcessCorrected` | None, the section's `hf` never enters the definitions | The cancellation is pure algebra, add the mismatch to the error and use the newly centred kernels. |
| `ProcessBackDeriv` | `T` | Frame characteristics, time integral equation for the backward kernel, joint spatial `C¹`, diagonal kernel zero. The characteristic derivative uses the generating field. |
| `ProcessTraceDeriv` | None | `prob₀`, trace integral equation, its continuous integrand, and kernel pairing representation. |
| `ProcessCorrectedPath` | `C`, `P` | Source, backward pair derivative, trace derivative, continuity of the transported correction, measurability of the likelihood. |
| `ProcessEndpoint` | `T`, `C`, `P` | Diagonal kernel and trace zero, initial-time and endpoint likelihood continuity, and corrected path/terminal identities. |
| `ProcessLevel` | `T`, `S` (density measurability only) | Initial and endpoint collision-null laws, measurable log ratio, and weighted pushforward `μ₀.withDensity (exp (-Λ))` under the particle flow. |
| `ProcessPeakMass` | None | `prob₀`, measurable likelihood, and the endpoint-law estimate from `ProcessLevel`. |
| `ProcessMaximal` | `T`, `S` (initial measurability only) | Indexed experiment replaced by particle flow, likelihood/sample identities, and `ProcessPeakMass`, the sweep calculus is generic. |
| `ProcessFixedBound` | `T`, `S` (initial measurability only) | Corrected sweep, endpoint identities, endpoint value bound on the micro correction, and an error majorant uniform in terminal time. |
| `ProcessErrorCost` | `probₛ` via frame | Product probability and measurable/a.e.-measurable error terms with five L¹ bounds, with a sixth term or an enlarged self term after adding mismatch. |
| `ProcessSelf` | `E` boundedness, `Q` boundedness, `probₛ`, `toC2` | Measurability, one-particle mean zero by velocity IBP and uniform second moment. `Zero/ZovSelf` has weighted score moment and configuration marginal lemmas, the Coulomb `zov_self_L1` gives an O(1) bound, so the centred fluctuation still needs the L² iid estimate with an integrable one-particle square. |
| `ProcessApprox` | `T` and experiment index | Fixed-cutoff corrected path, self estimate, micro, two regularisation errors, and fixed-cutoff backward remainder under current product laws. The final assembly uses only nested eventual statements. |
| `ProcessMicroLimit`, `ProcessPrefixFTC`, `ProcessSweep`, `ProcessPeak`, `ProcessPairL2`, `ProcessPairEnvelope`, `ProcessEnvelope`, `ProcessGrid`, `ProcessMesh`, `ProcessVariation` | None | Generic filter, kernel moment, or sweep results, reuse with fixed `N` and current measure. |
| `ProcessQuadratic` | None, `hf` is a section variable | Keep `VarSupQuadratic` at a fixed measure, the approximation definition and path family use the varying initial laws. |
| `ProcessRegular` | `T` | `prob₀`, weighted terminal kernel and L²/moment continuity, trace continuity and representation. |
| `ProcessRegTime` | None | Terminal kernel representation and continuity. |
| `ProcessRegTrace` | `T` | `prob₀`, fixed-cutoff kernel bound/integrability, trace identity. |
| `ProcessMoment` | `T` | `prob₀`, fixed-cutoff terminal kernel increments. |
| `ProcessSample` | `T`, indexed experiment | Likelihood continuity and projection-log measurability, field sample identity if joint. The D-4 approximation can use just the likelihood component. |

Source mismatch is `∑ᵢ ⟨ψ_N(zᵢ), E(zᵢ) − E[F_N](zᵢ)⟩` with a positive sign for the `pathLogRatio` derivative in `zpl_source`. Its uniform L¹ bound is `N * Cη_N * ∫ ‖ψ_N‖ dμ_{N,s}`. Use the weighted score moment for the order `Nη_N` with a uniform constant. The centred self term has mean zero against `μ_{N,s}` by velocity IBP with `E[F_N]` independent of velocity. Its iid average is O(N⁻¹ᐟ²) using the uniform second moment. The likelihood change of measure needs only the volume-preserving particle map and positivity of `F_N`, `Zero/ZovLik` is the existing Coulomb implementation to generalise in α.

Backward pair transport has the second field mismatch if its existing remainder is expanded in the centred discrepancy. Each endpoint contributes a first derivative against the field difference, the 1/N-normalised pair count is `(N−1)/2`, so the uniform weighted derivative moment gives O_R(Nη_N) in L¹, with the bound uniform in the terminal time. This mismatch is already included if the remainder is defined as the full transport defect and bounded in that form. `Proofs/BackwardErrorFinal.lemma_backward_error_proof` is the positive fixed-radius remainder model. It uses a terminal-integrand derivative bound and a static centred triple estimate, with an explicit `T*C_R*N^(-1/8)` bound. The `N^(-1/8)` margin can absorb a polynomial log-score bound once dependence has been exposed, this is distinct from the O_R(Nη_N) mismatch. Do not carry along an existential constant for each `F N` and claim uniformity.

### Pairing and quadratic errors used by the approximation

| File | Direct projections | Actual inputs through helpers |
|---|---|---|
| `ProcessPairError` | None | `prob₀`, force-difference small row, pullback auxiliary power row, centred integrability of pairings plus uniform regularised-backward small-cutoff bound. |
| `ProcessRegErrors` | `T`, `probₛ` | Pairing estimate and terminal-uniform quadratic envelope assembled from fixed-radius derivative/Schur/input bounds, small-cutoff force row and kernel continuity. |
| `ProcessAuxRow`, `ProcessAuxUniform` | None | Spatial-density decay majorant (`bk_weight`) for integrable Riesz rows uniformly in auxiliary exponent fixed in advance. |
| `ProcessFieldDifference` | `toC2` | Uniform weighted spatial marginal bounds, measurability and convolution representation for true and truncated fields. |
| `ProcessQSmall` | `probₛ`, `toC2` | Small force-difference row, auxiliary power domination, score bounds and kernel measurability, with `F_N` weight absorption for row estimates. |
| `ProcessRegSchur` | `toC2` | `prob₀`, regularised-field bounds and pulled-back row bounds, plus measurable regularised kernel. Use weighted Schur here. |
| `ProcessH1`, `ProcessH1Aux` | `T`, `E`, `Q`, `toC2` | H¹/time integral bound for backward driving kernel, force and score differences along characteristics, uniform spatial marginals. |
| `ProcessPBound` | `T`, `P`, `S` (latter two for measure-open positivity) | `prob₀`, fixed-radius kernel family regularity, uniform Schur and small-cutoff backward kernel bound. Replace positive-pair almost-everywhere-to-everywhere steps with the `F_N` supporting density. |
| `ProcessPLip`, `ProcessTRHS` | `T` (`PLip`), `toC2` (`TRHS`) | `prob₀`, backward terminal HS increment, weighted Schur, regularised kernel continuity. |
| `ProcessPhysData` | `T`, `P`, `S` | `prob₀`, positivity on open sets from positive continuous density, plus backward kernel diagonal properties. |
| `ProcessPhysL2`, `ProcessQuadInc`, `ProcessCompCont`, `ProcessPowerSchur` | `probₛ` | Also `prob₀` where working in pullback coordinates, then measure-preserving pullback, continuity, symmetry and centred kernels, and uniform weighted rows. |
| `ProcessCompSub`, `ProcessCompL2`, `ProcessCompCenter`, `ProcessHSIntegral`, `ProcessPropDeriv`, `ProcessULip` | None | Generic operator, norm, continuity and kernel identities. |

### Microscopic input below `9 - √51`

| File | Direct projections | Actual inputs through helpers |
|---|---|---|
| `ProcessMicroBelow` | None | A frame for the generating field with law `F_N`, shell gradient formulas, and microscopic reduction, no standalone `BaseProfile` use at the top. |
| `ProcessMicroShort` | None | Independent shell bounds `IndM1`, `IndM2`, `IndM3` and the outer estimate, assembly in `ProofsB/IndGFinal` with short-scale arithmetic and truncations. D-3 supplies the weighted independent shell/visit estimates. |
| `ProcessGradM3` | None | Shell derivative differentiability plus L¹, L² and weighted row gradient estimates, merge constants by maximum and time windows by minimum. |
| `ProcessGradPoint` | `Q` Lipschitz, `toC2` | Score bound, score derivative bound, generating-flow derivative estimates, shell-field and derivative bounds, and shell kernel calculus. Weighted inequalities replace both the sup score and its derivative majorant in leading terms. |
| `ProcessGradFormula` | `P`, `toC2` | Positive `C²` time slice of `F_N`, differentiability of shell force and centring field. |
| `ProcessGradField` | `toC2` | Integrability and uniform spatial bound of `F_N` marginal, smooth shell force differentiation under integral. |
| `ProcessGradFlow` | `T` | Generating field's Lipschitz bound (`shl_field_lip`) and generating frame flow differential, no score dependence. |
| `ProcessGradDeriv` | `T` | Shell time continuity, phase differentiability, and continuity of phase derivative on the short window. |
| `ProcessGradTon` | `T`, `probₛ` | Measurability and time/mark interchange plus transport through the frame. |
| `ProcessGradL1` | `probₛ` | Ball visit majorant and gradient row from `GradTon`, these bounds must handle the transported envelope. |
| `ProcessGradL2` | `T` | Single-ball and two-time visit majorants and a shell L² core with the transported envelope. |
| `ProcessGradW` | None | Weighted `ShlM2`, auxiliary force row, and `GradTon`. |
| `ProcessGrad`, `ProcessGradKernel`, `ProcessGradNumeric`, `ProcessGradSlice` | None | Definitions and generic derivative, norm and numerical lemmas, adapt the majorant predicates when adding endpoint weights. |
| `ProcessOuter` | `probₛ` | Assemble radial moments, Schur, smoothness, IBP projection and triple estimate. |
| `ProcessOuterCenter` | `T`, `probₛ` | Bounded and continuous shell kernel and derivative, separate centring under transported law. |
| `ProcessOuterData`, `ProcessOuterProjection`, `ProcessOuterTriple` | `probₛ` | Joint integrability of gradients and their projections, smoothness, and the centred outer-force IBP identity, with weighted row majorants. |
| `ProcessOuterIBP` | None | `be_ibp` needs positive smooth `F_N`, integrable derivatives and boundary decay, with score cancellation via `F_N ψ_N = ∇_v F_N`. |
| `ProcessOuterRad`, `ProcessOuterSchur` | `probₛ`, `toC2` | Uniform spatial marginal, convolution rows and centred force moments against the transported density/weight. |
| `ProcessOuterSmooth` | `T` | Differentiable shell and derivatives, forward and backward generating flow derivatives, shell primitive derivative bound. |
| `ProcessOuterAbs`, `ProcessOuterScaling` | None | Generic integral / scale bounds. |
| `ProcessMicroFinite` | `probₛ`, `toC2` | Optional simpler α < 3/2 route via a supplied generating frame, symmetry and separate centring, and uniform L² small force kernel. |
| `ProcessMicroL2` | `probₛ` | Auxiliary-exponent force row and small centring field, score in weighted L². |
| `ProcessMicroB` | None | Regular-measurable and separately centred singular/truncated pair kernels, `ProcessQSmall` supplies centring-field smallness. |
| `ProcessMicroZero` | None | Existing zero-correction estimate under probability and centred L² inputs. |

Important split in the short proof: constants on the terms with strict powers of `N` may grow by `N^{cλ}` for sufficiently small `λ`. The `h^{-1/2} r^d` term and the truncation/loss terms contributing an `R`-small bound need uniform weighted estimates, since a fixed outer shell radius cannot absorb `N^{cλ}`. Use one weight per endpoint as specified in the shell majorant, choosing `λ` against the largest fixed number of incidences/derivatives in the requisite moment before absorbing powers into `F_N^{1/2}`. The residual measuring `D_N P + B_N(b-b^R)` must use `F_N` for both the product law and shell centring, while `S N` remains the actual particle flow and the independent frame comes from `E`.

Required quantifier order for the stopped approximation is tolerance/prefix bound first, then `R ↓ 0`, then `N → ∞`, the fixed-R remainder uses a separate `N → ∞` limit. For the short micro statement the family of corrections may depend on `N,R`, additionally require `SmoothSymmetricCorrection` and `MicroIntegrable` for each positive radius, and `lim_{R↓0} limsup_N sup_{s≤T}` of the sum of correction sup-norm and residual first norm. Cutoff sequence versions of the likelihood approximation can use `VarSupRegErrors` as a model. D-5 handles the limiting laws, the approximation can compare to the statistic built from the regularised `F_N` quadratic kernel and its deterministic trace correction.

## D-5 — varying-array CLT, joint limit, tightness, contiguity (Zsc)
Read TeX L2045–2160, especially L2136–2156. Paths in this table are under ProofsB/VarSup. P means a probability instance for the initial/endpoint measure stated in the row. The existing initial-probability helper obtains it from hT, classical.integrable, positive (only nonnegativity is needed), and initial_mass_one (Setting/Linearised.lean:652). For f use the FlatProfile probability helper. For F_N use the mixture probability and the characteristic transport. An index in the table means that the experiment is indexed by the proof of BaseProfile and thereby introduces the hypothesis syntactically. No row uses score_boundedLipschitz directly.

| File | Direct uses and requirements hidden behind called lemmas |
|---|---|
| CylinderApprox.lean | None. |
| CylinderChaos.lean | None. |
| CylinderChoose.lean | Index, Joint and cylinder density/error results. |
| CylinderContinuity.lean | None. |
| CylinderData.lean | Experiment index only in the data and the limiting observables. Joint gets initial product P from the helper. Replace the finite law and likelihood by those of F_N, and explicitly subtract the F_N means from the sample. |
| CylinderDense.lean | Initial P only. Generalizes to an arbitrary probability on Phase. |
| CylinderDensity.lean | None. |
| CylinderDiagonal.lean | None. |
| CylinderDirection.lean | hT to place 0 in the strip plus initial P through CylinderDense. Finite measure, inverses and preservation of constants come from D. |
| CylinderEigen.lean | Index. Uses the centered directions from CylinderDirection for the approximation theorem. |
| CylinderError.lean | Index, Joint and results of CylinderSmooth, CylinderRatio and CylinderTilt. |
| CylinderExtend.lean | None. |
| CylinderMoments.lean | None. Operates on a probability measure parameter. |
| CylinderMovingLimit.lean | Initial product P. Joint and varying point evaluation. |
| CylinderOrder.lean | None. |
| CylinderOverlap.lean | Initial product P. Joint and test integrals. |
| CylinderParticle.lean | Initial product P, endpoint P (via ProjectionFlow), measurability of the initial and endpoint densities (via ProjectionFlow), and positive initial and endpoint densities (via LikelihoodLaw). The transport of the tilt uses the particle flow and product probability. |
| CylinderProcess.lean | Initial P for the ProcessTest constructor. The sample/field identities use the definitions. The centered sample equality needs the explicit F_N centering correction. |
| CylinderRatio.lean | Index and inherited limiting dependencies of CylinderEigen, CylinderChaos and CylinderTilt. |
| CylinderSmooth.lean | Initial and initial product P directly, endpoint product P and density measurability/positivity through CylinderParticle, and characteristic transport via FractionFull. Limit of varying centered test laws can use the bounded-array CLT. |
| CylinderTilt.lean | Index only. Laplace result and limiting spectral data. |
| CylinderWhite.lean | Index and D.finiteMeasure for noise restriction, white law additionally uses initial P through CylinderDense and the smooth endpoint law. |
| GaussianEndpoint.lean | Index, product-field endpoint law comes from GaussianField. |
| GaussianField.lean | Index, depends on white endpoint law. |
| GaussianLinear.lean | None. |
| GaussianOrthogonal.lean | None. |
| GaussianProduct.lean | None. |
| GaussianRecover.lean | None. |
| GaussianRotation.lean | None. |
| GaussianRotationPair.lean | None. |
| GaussianSequence.lean | None. |
| GaussianShiftLaw.lean | hT to place 0 in the strip, uses GaussianField and D.propagator, with constant preservation from D. |
| GaussianSplit.lean | None. |
| GaussianVector.lean | None. |
| LikelihoodCompact.lean | None. |
| LikelihoodConclude.lean | None. |
| LikelihoodContiguity.lean | Initial product P, hT and schwartz.contDiff at 0 (only initial density measurable for collision-null). Endpoint relies on LikelihoodParticle for exact normalized tilt and transport. Laplace normalization and generic compact-time contiguity reduction can be reused. |
| LikelihoodIneq.lean | None. |
| LikelihoodLaw.lean | hT and schwartz.contDiff at 0,t (only initial and endpoint measurable), positive at 0,t. Use F_N for both. The map identity uses volume preservation of S. |
| LikelihoodParticle.lean | Initial/endpoint P, hT and schwartz.contDiff at 0,t for measurability, positivity through LikelihoodLaw. The source proof constructs an exact own-field frame via toC2, but only calls it for endpoint P, supply the transported mixture mass directly. |
| LikelihoodReverse.lean | None. |
| LikelihoodTests.lean | None. |

Supporting path and CLT files in the positive chain:

| File | Fields and replacement |
|---|---|
| FractionCLT.lean | None. Existing finite-dimensional fixed-law array CLT. |
| ProcessCLT.lean | None. Existing fixed-law CLT identifies the isonormal finite-coordinate limit, combine with finite product TV coupling and recentering for the mixture. |
| ProcessJoint.lean | Index, initial/initial-product P. Reuse the finite-dimensional polynomial identification with the moving-law CLT and the weighted kernel approximation. |
| ProcessSpectral.lean | Index, centered eigenvectors come from CylinderEigen. Use the limiting A_t of f. |
| ProcessGridSample.lean | Index, initial P. |
| ProcessConclusion.lean | Index, initial product P, hT, initial measurability via schwartz.contDiff. Depends on stopped-process estimates. |
| ProcessReduction.lean | Index, initial/initial-product P, quantitative fixed-R likelihood approximation via ProcessQuadLog, moments, pointwise convergence and propagator limit. D-4 supplies the modified likelihood approximation, D-1 supplies the weighted kernel limits. |

For finite bounded tests g the TV distance between the F_N and f initial N-products is at most Nη_N. The finite vector of normalized sums evaluated on the same configuration differs between the two centering conventions by a deterministic O(√N η_N) vector, since the tests are bounded. Reuse ZsbTransfer.lean to transfer convergence of the unmodified statistic and then remove the deterministic shift. Pull kernels to time zero and use weighted L² convergence to transfer the finite-rank approximation after recentering each test with respect to F_N. The likelihood is evaluated on F_N throughout, transfer the resulting statements about laws using the TV bounds. Uniform increment and approximation controls are needed for tightness, since a finite-dimensional CLT does not control a path supremum.

## D-6 per-file BaseProfile audit

All paths in this table are relative to ProofsB/VarSup. “Initial probability” abstracts hT, classical.integrable at 0, positive at 0 (only its nonnegative consequence), and initial_mass_one through isProbabilityMeasure_vlasovMeasure_zero. ZsbFamily supplies initial probability. Backward measure preservation for each mixture follows by transporting its two summands along the same frame. The f-labelled limiting structures use the flat-profile constructions. The TeX 2109–2147 uses transport by the original frame, the identity F_N ψ_N = ∇_v F_N in the adjoint equation, recentering at F_N, and TV transfer at both endpoints.

| File | BaseProfile fields used and replacement |
| --- | --- |
| FractionCLT.lean | None. Fixed-measure CLT with a probability instance, centred L² observables, and covariance. The array analogue is a new input from D-5. |
| FractionCylinder.lean | Initial probability only. Smooth tests on f₀ supply fixed Gram matrix, evaluate and recenter the same tests under F_N(0), using boundedness and convergence of their means and Gram matrices. Needs the array retained/discarded and full CLTs. |
| FractionFull.lean | Generic full-CLT theorem has none. Pullback specialization uses initial probability and FractionTransport, the frame is explicit via D. |
| FractionLimit.lean | None. Fixed-measure fraction limit calls FractionPartial, which needs an array analogue, Gaussian-only moving limit is reusable directly. |
| FractionPair.lean | None. General product split for arbitrary measure and tests, reusable row by row. |
| FractionPartial.lean | None. Fixed-measure CLT plus scale lemma. Replace fixed-measure CLT with row-wise CLT, preserving small/zero block handling. |
| FractionScale.lean | None. Abstract CLT rescaling, the fixed bounded-block argument needs a uniform small-block estimate if applied to arrays. |
| FractionSplit.lean | None. General product splitting and block sum identity. |
| FractionTransport.lean | Initial probability and explicit backward measure preservation from D.frame. Use F_N measure preservation by the unchanged frame and a general product/observable transport lemma. |
| ProjectionBound.lean | None. Generic probability and likelihood-ratio hypotheses, reusable. |
| ProjectionBridge.lean | None. Generic ratio and projection, reusable. |
| ProjectionComparison.lean | None. Scalar comparison and compact uniformization, reusable. |
| ProjectionContinuous.lean | None. Product weak convergence for bounded continuous tests, reusable. |
| ProjectionCut.lean | None. Generic overlap clipping and convergence, reusable. |
| ProjectionExcess.lean | None. Generic TV excess, reusable. |
| ProjectionFlow.lean | hT and schwartz.contDiff for measurability, positive enters in the inherited likelihood map law. The packaged flow theorem also needs time-t probability derived via initial probability and explicit measure preservation. Accept measurable endpoint densities, positive F_N, probability, and the F_N likelihood pushforward identity (via particle volume preservation). |
| ProjectionGaussianCut.lean | No direct field accesses. BaseProfile indexes VarSupExperiment and Joint, proof needs limiting Gaussian likelihood tilts, Gaussian shift/pair law and field measurability via imported cylinder facts. Use the limiting Gaussian laws for f. |
| ProjectionMoving.lean | None. Abstract continuous-path weak convergence, reusable. |
| ProjectionPair.lean | None. General product/projection identity, reusable. |
| ProjectionParticle.lean | Initial and terminal probability, F_N likelihood measurability/pushforward, explicit frame preserving the single-particle laws. Lift the block-product decomposition to the law of F_N, centre the test by its F_N(0) mean in both samples. |
| ProjectionParticleCut.lean | Inherits ProjectionFlow and ProjectionParticle, use F_N likelihoods and probability, with F_N-centred cylinder fields and current-row product laws. |
| ProjectionProd.lean | None. General product-measure and density identities, reusable. |
| ProjectionRatio.lean | None. General density and probability hypotheses, reusable. |
| ProjectionSequence.lean | Inherits initial probability from FractionCylinder and particle requirements from ProjectionParticleCut, remaining inputs are joint convergence, clipped overlap limits and Gaussian endpoint laws. Needs F_{N(n)} under moving endpoints, common limiting f Gaussian laws and recentered tests. |
| ProjectionSup.lean | None. Compact sequential reduction and retained fractions in [0,1], reusable. |
| ProjectionTest.lean | None. Continuous test/evaluation lemmas, reusable. |
| ProjectionTwo.lean | None. General two-endpoint density case, reusable. |
| UniformTV.lean | No direct field accesses, uses ProjectionSequence and abstract ProjectionSup. Prove uniform TV with F_N at both finite particle endpoints and f in Gaussian covariances, then remove the mass using the coordinator's transfer. |
| ProcessFinal.lean | Initial probability for path-law and residual. Remaining inherited obligations are regularized data with shared frame, regularized operator limit and errors, the field comparison using the adjoint, and microscopic input (all exported as intermediate results in the proof). The positive regularized modules use the bounded score and cannot be called with F_N, use weighted layers and the modified likelihood. For the adjoint, derive C_b¹ estimates through ∇_v F_N, compare to the flat adjoint through O(η_N) derivative/centring changes, and scale to O(√Nη_N). The last concentration argument uses the regularized path law and the joint likelihood. |

For the initial-measure CLT, F_N(0)=(1-η_N)f(0)+η_Ng(0), so products of any retained/discarded sizes ≤N differ in TV by O(Nη_N). F_N-centering shifts each normalized block by at most O(√Nη_N) for bounded tests. This gives a route to reuse the fixed-measure fraction CLT while retaining the moving endpoints and clipping argument.
