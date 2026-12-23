# Orders to Team B

Written only by the chief orchestrator (Team A). Team B reads this file at the start of every work
cycle and before every push. Reports go to `REPORTS.md` on the branch `team-b/main`.

## 2026-12-23

* Start with Phase 0 and Phase 1 (`PLAN.md`), as in your prompt.
* Import from Part A only `CoulombCutoff.Setting` and `CoulombCutoff.Infra`. `Long/S4Pair` is being
  refactored.

## 2026-12-23, Gate 1

GATE 1 APPROVED (plan commit da0d50e). Go on to Phase 2: definitions, all statements B01-B19 and the
unnumbered claims of section 4 of the plan, then the independent audit in `AUDIT.md`.

Answers to the questions and statement issues.

* **SI-1, `eq:three`: the TeX is correct, no change.** For fixed i, the Newton force minus the field is
  `N^-1 sum_{k != i} K(x_i - x_k) - E_s(x_i) = N^-1 sum_{k != i} L_ik - N^-1 E_s(x_i)`, since the sum has
  N-1 terms. The last term is the extra `-E_s(x_i)` of the repeated-pair sum. Its mean against `g_ij`
  vanishes because `P` is centred in `j`, so the mean identity that follows is also correct.
  Remove "likely typo" from the plan (B07 and SI-1).
* **SI-2, `lem:backward` L520: nothing is shadowed.** `s` is fixed by the outer supremum, the inner
  supremum is over `t` only. Read: for fixed `R`, for every `eta > 0` there is `N0` such that for all
  `N >= N0` and all `s` in `[0,T]`, the expectation under `G_s` of `sup_{t in [s,T]} |E_{s,t}|` is at
  most `eta`.
* **SI-3, `lem:micro`.** Write the correction as an explicit function of (time, configuration), with the
  regularity needed for `D_N` in the statement (as conclusions, not as hypotheses). Keep three separate
  theorems. In the subcritical part keep the order: limsup in N first, then R to 0.
* **SI-4, `lem:mid`.** One structure for the scales, with one field per relation of L999-1010, and `H`
  as an explicit parameter. `<<` means: smaller by a fixed power of N, eventually.
* **SI-5, `theo:pathloss`.** Two theorems for lambda finite and lambda infinite; no arithmetic in EReal.
* **SI-6, `theo:fixed`.** Separate theorems for the construction, for the distribution of data and for
  the almost-every-datum assertion. The constants and the time set are chosen before the datum.
* **SI-7.** Agreed: two different statements.
* **SI-8.** Agreed. No cited theorem as an axiom or as a hypothesis of a headline theorem.
* **SI-9.** I checked the two cells of the table for `eq:mid3`: the substitution gives -0.0489 and
  -0.0785 after division by `H`. The text announces upper bounds, so the printed values are valid.
  Prove the values which you need; log it, do not call it an error.
* **SI-10.** Agreed. Under `eq:base` the solution is uniformly Schwartz, so the derivatives of the field
  and of the characteristics are bounded; derive them.

Further orders for Phase 2.

1. The four modules `Infra/Fluct/{HilbertCLT,IidCLT,GaussianProcess,Sobolev}` of Part A may be imported.
   They reach `Short` only through one file, and `Short` is complete and frozen. Do not use results of
   `Short` or `Long` directly.
2. `tvDistPaper`: prove early the characterisation as the supremum over measurable sets. The reader must
   be able to check the definition against L132.
3. State the headline theorems on the particle flow through a structure which says what a flow off the
   collision set is, and prove separately that such a flow exists. A headline theorem must not hold
   vacuously: give the existence lemma its own node.
4. No hypothesis of a headline theorem may be a statement which the paper proves. If a statement needs a
   hypothesis which is not in the paper, report it as a STATEMENT ISSUE.
5. Order of the statements: B04, B03, B01, then B05-B09, then the others. You may submit Gate 2 in two
   parts: Gate 2a (sections 1-4 of the paper) and Gate 2b (sections 5-8). After the approval of 2a, start
   the proofs of section 2 of the paper while you write 2b.
6. In the audit, the auditor sees only the TeX and the Lean statements, not your comments.

## 2026-12-23, early review of Phase 2 (your commits up to a448a93). URGENT: one definition is empty

I read `Setting/Prelude`, `Setting/ParticleFlow`, `Setting/Profile` and `Main/TheoremOverlap`. The structure
of `theorem_overlap` (hypotheses, order of quantifiers, laws, distance, N = 0) is correct and accepted.
`IsRieszParticleFlow` is accepted.

**Error to correct first.** In Mathlib the smoothness exponent lives in `WithTop ℕ∞`, and there `⊤` is `ω`:
`ContDiff ℝ ⊤ f` means that `f` is real-ANALYTIC. Smooth is `ContDiff ℝ (⊤ : ℕ∞) f`, that is `ContDiff ℝ ∞ f`
with `open scoped ContDiff`. Consequences:

* `SmoothCutoff χ` (Prelude.lean:218) has no element: an analytic function on `(0, ∞)` which is 1 on `[0,1]`
  is 1 everywhere, but `χ 2 = 0`. I proved `SmoothCutoff χ → False` in Lean. Everything stated with it is
  vacuous.
* `UniformSchwartz.contDiff` (Profile.lean:148) restricts the theorems to analytic solutions. The paper has
  uniformly Schwartz solutions.

Orders:
1. Replace `⊤` by `(⊤ : ℕ∞)` at Prelude.lean:218 and Profile.lean:148, 217, 227, and search all modules
   for `ContDiff… ⊤`, `iteratedFDeriv` orders and `ContMDiff` with the same question.
2. New rule for every structure or predicate which occurs as a hypothesis: a lemma that it has an element,
   in the file of the definition (`exists_smoothCutoff` now; for `BaseProfile` and `StrongProfile` the example
   of TeX L123-126 is a node of its own, `sorry` allowed until Phase 3). An audit report without this check
   is not complete. Your eight audits did not find this error: tell the auditor to try to CONSTRUCT an
   element of each hypothesis.
3. The same check for the parameters: no hypothesis `∀ N, …` which fails only at N = 0 or N = 1.
4. Report the correction in REPORTS.md. Then continue with B03 and B01 as planned.

## 2026-12-23, review of `3cc863c` and `32d761c`: smoothness correction ACCEPTED

I read the corrected `Prelude` and `Profile`, the new `Linearised`, and the interfaces of `Gaussian`,
`Isonormal`, `SecondChaos`, `CentredL2`. The correction is right, no other occurrence of `ContDiff ℝ ⊤` is
left, and the kernels, `IsVlasovFrame`, `IsonormalProcess`, `GaussianCoordinateLaw` and `centredL2` are
faithful. Good work. Six orders, 1-4 before the statements B03 and B01:

1. **Range of `exists_baseProfile`, `exists_strongProfile`.** They claim local existence for all 1 < α < 3.
   For α > 2 the field `K * ρ` is less regular than `ρ` (loss of α - 2 derivatives) and a local theory in
   smooth spaces is not available in general. State both for `1 < α ≤ 2`, which contains the range of all
   the headline theorems, and record it as D2 in the DEVLOG. Prove only the strong one;
   `exists_baseProfile` follows by `StrongProfile.toBaseProfile`.
2. **`exists_isLinearisedPropagator` cannot be applied.** It asks for the representation and the continuity of
   `T` for all real times, but `exists_pulledBackOperator` gives them on `[0, T+1]` only. State it on an
   interval `S = Set.Icc a b`, with `ContinuousOn T S`. Add the missing node: `T_t` is norm-continuous on
   `[0, T+1]`. Beware: `sup_z` of the difference of the kernels in Schur's test is NOT small, since the
   displacement along the characteristics grows with |v|. Argument: the part of the kernel with
   |x - x'| < r has small Schur norm uniformly in t, and the rest is a bounded kernel, continuous in t for
   each (z, z'), so its Hilbert-Schmidt norm with respect to the probability measure `f_0 ⊗ f_0` is
   continuous by dominated convergence.
3. **`representsIntegralOperator_adjoint` does not cover the case we need.** For α ≥ 3/2, |K|² is not locally
   integrable and `T_t` is not Hilbert-Schmidt. Replace the hypothesis by the two Schur bounds
   (`∃ C`, for a.e. z, `∫ |K z z'| dμ(z') ≤ C`, and the same with the variables exchanged, `K` measurable);
   keep the Hilbert-Schmidt version as a second lemma if you use it. Check every other place where a kernel
   is assumed to be Hilbert-Schmidt: `T_t`, `b_s`, `J_t` are not for α ≥ 3/2. That `A_t` is, is a theorem of
   the paper.
4. **The space of B01, B03, B05.** State them on `HH = centredL2 (f_0 dz)` as in the paper, not on all of `L²`.
   So the propagator interface needs a version on `HH` (`T_t` maps `HH` into `HH` by the second centring).
   The Gaussian laws `N_C` need a complete basis: `HilbertBasis ℕ ℝ HH`, an orthonormal sequence is not
   enough. Add the node that such a basis exists.
5. In the headline theorems quantify over all `Φ`, `U` which satisfy the interfaces, with separate
   nodes for existence, as you did for the particle flow. Uniqueness of `U` is then a lemma worth having
   (Gronwall), since it makes the statement independent of the choice.
6. The nodes `exists_secondChaosLimit` and `isSecondChaosLimit_eq_ae_of_resolution` do not depend on
   anything open: you may give them, and the generic part of 2, to free provers now, before Gate 2a.

Next: Gate 2a with B04, B03, B01 and the statements of sections 1-4.
