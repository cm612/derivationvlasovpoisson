# Zpl plan 2: where BaseProfile fields enter the overlap chain (L7b)

Paths relative to /home/user/derivationvlasovpoisson/riesz-no-cutoff/lean/RieszChaos/ProofsB/VarSup unless absolute.

## 0. Done in this round (compiled, axioms [propext, Classical.choice, Quot.sound] only)
- L1 `ZplTransport.lean` (scratch SoftLead): `structure ZplTransported` (copies IsClassicalVlasovOnInterval.contDiffOn/equation);
  `zpl_G_equation` (G = g0∘Φ_{0,·} has zero transport derivative); `zpl_mix_transported` (interior AND boundary times, no shortcut):
  `ZplTransported α T (fun t z => (1-η) * f t z + η * g0 (Φ 0 t z)) (rieszField α f)` for FlatProfile h, `IsVlasovCharacteristicFamily α T f Φ`,
  g0 ∈ C^∞ with g0 > 0, 0 < η ≤ 1/2.
- L7 `ZplSource.lean` (scratch SoftLead): `zpl_slice_score` (replaces pr_score_inner, needs only DifferentiableAt + F ≠ 0),
  `zpl_sum_lt_pair`, `zpl_score_decomposition` (verbatim copy of OverlapSource:127), `zpl_log_deriv`, and
  `zpl_source` with conclusion (sign checked by compilation):
  `- pairKernelAverage (bKernel (linearisedKernel α F) t) (S t Z0) + ((N:ℝ)⁻¹ * ∑ i, ⟪ψ_i, rieszField α F t x_i⟫) + ∑ i, ⟪ψ_i, E t x_i - rieszField α F t x_i⟫`.
  The last sum is +Σ⟪ψ,E−R⟫ (not −). Hypotheses: `ZplTransported α T F E`, `IsRieszParticleFlow α S`, `0 < N`, `0 < t`, `t < T`, `IsCollisionFree Z0`.
- Axiom check file: SoftLead/ZplAx.lean.
- Not done as a file: a separate ZplTime.lean (the coordinator's L7b was a reading task; its output is this file).

## 1. The chain (theorem_overlap -> ... -> varSup_overlap_source)
theorem_overlap (Main/TheoremOverlap.lean:130, StrongProfile 2) -> lemma_micro_coulomb (Estimates/Micro.lean:44) supplies the
abstract `h` of varSup_overlap (VarSup/OverlapConclusion.lean:18-35). Inside varSup_overlap:
 varSup_overlap_self (OverlapSelf:35), varSup_overlap_choices (OverlapChoices:23) -> varSup_overlap_prob (:14),
 varSup_overlap_split (OverlapRate:53), varSup_overlap_rate (OverlapRate:11), varSup_overlap_bound (OverlapBound:16) ->
 varSup_overlap_error (OverlapError:29), varSup_overlap_residual (:62) -> varSup_overlap_weighted (OverlapDensity:47);
 varSup_overlap_flow (OverlapFlow:14) -> varSup_overlap_path (OverlapPath:15) -> varSup_overlap_source (OverlapSource:273);
 varSup_overlap_tv (OverlapTV:14); varSup_overlap_version (OverlapVersion:18), varSup_overlap_ftc, _steps, _uniform: no fields.

## 2. Field uses per lemma (line of use; replacement)
| lemma (file:line) | BaseProfile fields used, exact line | replacement for F = mixture |
|---|---|---|
| varSup_overlap_self (OverlapSelf:35) | score sup `hbψ` obtained :38, used in `hab` (:57-59, |a z| ≤ Bψ·BE) | GOOD EVENT: G_N = {∀i, ‖ψ(Z_i)‖ ≤ N^ε}. P(G_N^c) ≤ N·E|ψ|^p/N^{εp} ≤ C N^{1-εp} (Markov, moment L6 with p > 1/ε). On G_N the bound is C·N^ε·(1/N)Σ|…|: the conclusion ∀Z must become ∀Z∈G_N, a STRUCTURAL change of varSupSelfField's use in OverlapConclusion.lean:44 and varSup_overlap_bound. |
| varSup_overlap_self (OverlapSelf:40, 41, 39) | Lipschitz Lψ, LE, BE: `lψ`, `lE`, `bE` (:39-41) | Lψ only used for continuity (below); BE (field sup): E_F = (1-η)E_f + ηE_G, bounded by E_f's bound plus zlg_field_diff (L2). LE is not needed if continuity comes from C¹. |
| varSup_overlap_self (OverlapSelf:12-13, :44) | Lipschitz used only to get `Continuous (velocityScore f r)` via varSup_overlap_phase_continuous | REMOVE Lipschitz: continuity of ψ = ∇_v log F follows from ZplTransported.contDiffOn + positive (C¹ of F, F>0). No Lψ. |
| varSup_overlap_path (OverlapPath:15) | contDiffOn :42 (`hf.classical.contDiffOn`), positive :44 (`hf.positive r (hI hr) _`), source :52 | contDiffOn/positive: ZplTransported fields (same spelling). source: zpl_source (L7) with extra term Σ⟪ψ,E−R⟫ to be bounded (moments, L6). |
| varSup_overlap_source (OverlapSource:273) | equation :56 (`hf.classical.equation`), contDiffOn :38, positive, score identity | replaced by zpl_source (mine, with given field E). |
| varSup_overlap_flow (OverlapFlow:14) | hT :28,:38; schwartz.contDiff :29; isProbability via isProbabilityMeasure_initialProductLaw_of_base :27 | mixture: mass one (ZeroDensityDefs.lean:48 pattern for F), uniform Schwartz of F (zlg_mix_bounds, L3). |
| varSup_overlap_prob (OverlapChoices:14) | toC2 :16 (exists_vlasovFrame_proof), isProbabilityMeasure_vlasovMeasure :19, hT | needs the Liouville invariance of F's vlasovMeasure under Φ_{t,0}: NEW lemma (L7c, not planned). |
| varSup_overlap_choices (OverlapChoices:23) | hT :39; varSup_overlap_prob :54,57 | inherits prob replacement. |
| varSup_overlap_weighted (OverlapDensity:47) | isProbabilityMeasure_vlasovMeasure_zero :55 (FlatProfile lemma, ZeroDensityDefs.lean:33) | mixture version of the same lemma (mass one). |
| varSup_likelihood_law (LikelihoodLaw.lean) | schwartz.contDiff :23,:24; positive :33,:37,:53,:55 (log of f_0, f_t) | positive: ZplTransported.positive; measurability from F's C¹. |
| varSup_projection_log, varSup_projection_flow_map (ProjectionFlow.lean) | schwartz.contDiff :18,:19,:37 (measurability only) | same F-version of Schwartz bounds (L3). |
| varSup_weight_measurable, varSup_corrected_measurable (OverlapData.lean:50,55) | velocityScore, rieszField 2 f (:28) only | none beyond measurability; ψ measurable from continuity. |
| varSup_overlap_rate, varSup_overlap_split (OverlapRate.lean:11,53) | none (pure arithmetic) | none: already takes N^ε and N^{∓ω} rates. |
| varSup_overlap_error, varSup_overlap_residual (OverlapError:29,62) | hf passed on only (to weighted) | inherit. |
| lemma_micro_coulomb (Estimates/Micro.lean:44; StrongProfile) | outside the Overlap* files; uses sup and Lipschitz of score through VarSup/ProcessMicroBelow and ProcessGrad* (per PLAN-ZERO §2 item 6); not verified line by line | the main sup use. Replacement: moments (L6) and good event G_N (as above). This is the largest piece of work. |

## 3. Sup vs. moment: summary
- Sup of ψ is used in exactly one pointwise place in the overlap chain: OverlapSelf:57-59 (`hab`), feeding the deterministic
  bound of varSupSelfField on ALL Z. Replacement: good event G_N with ‖ψ(Z_i)‖ ≤ N^ε, probability ≥ 1 - C N^{1-εp}; needs the
  moment bound (L6) with p > 1/ε. The rate is absorbed into N^{-ω} if p is chosen large.
- Lipschitz of ψ is used only for continuity (OverlapSelf:12-13, :44). It is NOT needed: C¹ of F and positivity suffice.
- Field sup (BE, OverlapSelf:39) is replaced by the O(η) difference (zlg_field_diff, L2) plus the field bound of f.
- Positivity of F is used in log terms (OverlapPath:44, LikelihoodLaw:33-55); identical in form to BaseProfile.positive.
- Equation: only OverlapSource (:56) and its copy; handled by zpl_source with the given field E.

## 4. Consequences for the plan (corrections to zpl_plan.md)
- L7 (zpl_source) is done, so L7 is no longer the bottleneck. The bottleneck is now the L-level replacements of
  varSup_overlap_self's pointwise bound (structural change of its conclusion) and varSup_overlap_prob (Liouville for F, NEW).
- The variant of varSup_overlap whose `h` is abstract (OverlapConclusion:18) lets the chain be reused for F without change,
  provided the process-level `h` is supplied for F (this is the lemma_micro_coulomb analogue, not yet written).
- No field in the rate lemmas (OverlapRate.lean) needs to change.

## 5. Not verified
- lemma_micro_coulomb's internal uses (section 2, last row) and the VarSup/Process* files outside this list.
- Whether varSup_overlap_bound needs the self term pointwise or only under the integral (OverlapBound:41-68 suggests integral use, not checked).
- Exact form of varSup_overlap_phase_continuous's use (hL, hg) — only the signature was read (OverlapSelf:12-13).
