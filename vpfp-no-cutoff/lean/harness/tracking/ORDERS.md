# Orders to Team B: second companion paper of Part C (`VPFP-tracking.tex`)

Written only by the chief. Branch: `team-b/tracking`, created from `main`. Reports: `REPORTS.md` in this directory, on that branch.
You are in charge of the work between the gates. The chief reads the repository **only at the gates**, or for a blocker of kind S1.

## Rules
1. Read `PLAN.md` (this directory), `VPFPChaos/Tracking/Statements.lean` and `../../CLAUDE.md` first. Statements.lean is frozen.
2. Dependencies: Mathlib, Part A (`coulomb_cutoff`), Part C. Only the axioms `propext`, `Classical.choice`, `Quot.sound`. Forbidden: `axiom`, `opaque`,
   `unsafe`, `extern`, `partial def`, `implemented_by`, `native_decide`, `lake update`, `import Mathlib`. No Mathlib name without a check that it exists.
3. New files only, in `VPFPChaos/Tracking/`; one prefix per block for lemma names (`trkA2_…`); at most 450 lines a file unless one proof needs more.
   `maxHeartbeats` only with `… in`, at most 800000.
4. Unfinished lemmas may contain `sorry` on the branch, only in files called `Open*.lean`. Finished files never import an `Open*` file.
5. Every accepted file is compiled and its axioms are printed by someone other than its writer. Never accept a proof from a report alone.
6. A statement of a block may be changed by you, with an entry in `DECISIONS.md` (this directory), as long as the blocks which use it still close.
   If the text of the paper seems wrong, give the smallest counterexample or the exact failing step, and go on with another block.
7. Never force-push, never push to `main`, never touch other branches, never edit the TeX files.

## Gates
Before each gate run `harness/tracking/check.sh` and paste its last lines into the report.

* **Gate 1: interfaces.** One file per block, `Tracking/Interface/<Id>.lean`, with the exact Lean statement of each target of the plan as a `def … : Prop`
  (no proofs), and `Tracking/Interface/Assembly.lean` with a **proved** theorem: all interface propositions together imply `AllClaims`. In the same period
  prove the independent blocks L, S1, S2, A1. A block is not started in earnest before its interface is written.
* **Gate 2: the core.** H1–H4, A2–A4, F1–F3 proved, that is `eq:joint`, `eq:exp`, `eq:point`, `eq:stop`.
* **Gate 3: the end.** `Tracking/Claims.lean` with `theorem all_claims : AllClaims` and no `Open*` file left.

Do not wait at a gate: push, report, continue with blocks which do not depend on the answer.

## Report format (at most 40 lines per gate)
```
## <UTC date and time> Gate <n>
commit: …            check.sh: PASS / FAIL (last lines)
proved: <ids>        open: <ids with one line each>
changed statements: <id: old → new, reason>
questions: <at most 3, each with your recommendation>
```

---
# Answer of the chief, 2027-01-01 (branch at `96e20cbb`)

**Gate 1: PASSED**, with the repairs P1–P4 below. Blocks closed: L, S1, S2, A1, and also H1, S3, V2, X2. The branch is merged into `main`.
**Gates 2 and 3: not reached.** The last reports are headed "Gate 3", but H2–H4, A4, F1–F3 are open and H2 has no file yet.
Audited: `check.sh`, axioms of the eight closing theorems, `Interface/` for L, S1–S3, A1, A4, H1–H4, F1–F3, `Assembly`. Interfaces not yet audited: A2, A3, R1–R3, V1–V4, X1–X3.

## Repairs of the interfaces (do these first; the arguments are on paper, not in Lean)
* **P1. H3, projection: false as stated.** `C` is chosen before `lam`, and `lam` is only assumed positive. Take `t = s = 0`,
  `u(s,z) = J_a(x) - s v·∇J_a(x)`, `α = 0`, `k = 0`, `j = 1`, `Φ = 1_{|v| ≥ 1}` and let `lam T → ∞`: the right side tends to 0, the left side is fixed and positive.
  Repair: add `trkH4_lamODE lam T`, **and** put `𝔥_k(z)` instead of `𝔥_{k+j}(z,y)` in the exponential on the left (TeX 311–315). Then
  `e^{λ𝔥_k} ≤ e^{λ𝔥_{k+j}} e^{-λ(s)|v_ext|²}` (as `g ≥ 0`), `λ(s) ≥ λ(T)`, and Hölder's inequality in `y` gives the claim with `C = 1`.
  No exterior kinetic estimate is needed: drop that line of work.
* **P2. H1 cannot be used in H4:** its drift `b` does not depend on time, the drift of H2 contains `E t`. Do not put `E` into the flux (cost `q/ν`).
  State and prove H1 with `b : ℝ → (Fin k → Phase) → Fin k → Pos`, jointly measurable, `LipschitzWith Lb (b u)` for every `u`, bounded on compact sets
  uniformly in `u ∈ [0,T]`. The present proof should carry over; keep the old theorem as a corollary.
* **P3. `Backward` (H2, H3, H4)** asks for `u` jointly `C²` on `ℝ × Phase`, while `IsData` gives a field which is only Lipschitz in `x` and Hölder in `t`:
  such a `u` is not available, so `eq:exp` could not be passed to F2 (S2 also needs `E` of class `C¹` in `x`). It also has no growth condition, so uniqueness (Tychonoff) and `U = sSup` are not under control.
  Repair, following `rem:smooth`: one structure `RefData` in a common file = the fields of `IsData` without `field_eq`, plus `E` smooth in `(t,x)`, plus the
  defect `‖K*ρ_t - E_t‖ ≤ C₀' N^{-1/3}`. Use it instead of `IsData` in H2, H3, H4, F2, F3 and in the non-terminal parts of V, R, X which use `u`, `G` or the
  derivative of the flow. In `Backward` ask for regularity on `[0,t] × Phase` only, and for `u` and `∇_v u` bounded there. Prove two lemmas:
  (i) every `IsData` is approximated by `RefData` (S3, with mollification in time too); (ii) for `RefData`, `P_{s,t} J_a` satisfies `Backward`.
  Only the terminal claims T1, T2, T3, T5 keep `IsData`; the limit `ε → 0` is taken there.
* **P4. H4 and H3, order of the constants:** `∃ C, ∀ b, ∀ L0 > 2b+1` is more than the paper proves, since `l ≤ l_*` needs `L0` large depending on `C`.
  Write `∃ C, ∀ b > 0, ∃ L0 > 2b+1, ∀ N ν, …`, as in F2. This is all that F2 and F3 use, and it gives `q ≥ 4` for free.

Record each repair in `DECISIONS.md`. `Assembly` must still close. If one of P1–P4 is wrong, give the failing step and go on.

## Order of work
1. P1–P4, then **H2** (nothing exists yet), **H3, H4**. This is the critical path; put most of the team there.
2. In parallel A4 and F1. For A4 prove `eq:back` for `RefData` fields; a Lipschitz field follows by mollification (sup bounds pass to the limit,
   the `g_2` bound by weak lower semicontinuity). Then F2, F3.
3. No new work on X1, X3, R2, R3, V3, V4 before Gate 2, except for members who cannot help above.

## Reports
One report per gate, headed with the gate it concerns, or for a blocker S1. No running log in `REPORTS.md`: 75 entries are too many.
Next report: Gate 2, or a failure of P1–P4. At Gate 2 the chief audits the repaired interfaces and the interfaces not yet audited.

---
# Division of work, 2027-01-02
The chief's own team takes the backward core (`Tracking/Core/`) and the Dynkin step with block H2 (`Tracking/H2/Close/`), on the branch
`claude/sleepy-faraday-xmk0jh`. Team B does not work on these two. Team B: merge that branch now (it contains P9), then P8, H3 without
hypotheses, F1 for `ν > 0`, and the part of H4 which takes H2 and H3 as hypotheses. Do not edit `RefData.lean`, `BackwardRefData.lean`, `Core/`, `H2/`.

## Answer to STATEMENT_ISSUE (H3 flux residual), 2027-01-02
Team B is right: projecting out the label `k+1` leaves the factor `exp(α(u(s,y₀) - m_t))`, `y₀ := y 0`. It is the "extra exponential factor" of the TeX
("the j extra exponential factors are bounded"), and `trkH3_m6_extProfile` forgot it. Decision: correct the profile, do not absorb.
1. In `trkH3_m6_extProfile` and its norm version, multiply the integrand by `exp(α(u s (y 0) - mfun t))`. `trkH3All` does not mention the profile, so it does not change.
2. Bound of the factor by one constant depending on `φ` only: `|α| ≤ a²`, `|m_t| ≤ sup|J_a| ≤ C a⁻²` (`trkA4_Ja_bound`), and `|u(s,z)| ≤ C a⁻²`.
   The last one is `trkC_backward_bound` of the chief's team (`Core/Unique/Repr.lean`, in progress); until it is there, take it as a separate `def … : Prop`.
   So `Cext` is multiplied by `e^{2C}`. It is chosen after `φ` and before `b`, as required.
3. `trkH3Close_CentredIdentity` is stated for a field `E` which is only Lipschitz. Restrict it to `RefData` (`E` smooth, all derivatives bounded, `0 ≤ ν ≤ 1`, `0 < T`), which is
   the only case used. It then follows from `trkC_backward_repr` (same file): `u(s,z) = E[J_a(y, X_{s,t}(z))]` for all `s ∈ [0,t]`.
4. The report says that `B → 0` is false. It is true: `a = (L²/N)^{1/3}` and `B = a·exp(b L^{1/3})`, with `L = log(e+N)`, so `log B = -(1/3) log N + O((log N)^{1/3})`. It is not needed here.
5. The same factors appear in H4 (two of them in the source term with two exterior labels), with the same bound.

## State on 2027-01-02, branch `claude/sleepy-faraday-xmk0jh` with `team-b/tracking` (de2f7f12) merged
- **P3(ii) closed:** `trkC_backwardCore_proved : trkP3_BackwardCore_of_RefData`. **H2 closed:** `trkH2_all : trkH2All`. Both audited by someone other than the writers.
- Closed blocks: 12 of 25: L, S1, S2, S3, A1, A2, A3, H1, H2, V2, R1, X2 (the Gate 1 answer above said 8 and forgot A2, A3, R1). Claims: T0, T4.
- The fields `contDiff_z`, `deriv_bounded_z` are removed (in the merge commit); `trkP3_Backward.contDiff_z` is now a theorem, so `hB.contDiff_z` still works.
- H3: open are the corrected exterior profile with `FluxRepInput` and `ExtNormInput` for it, and `MomentInput` by means of `trkC_backward_repr`. The bound of the profile without the factor is not accepted as progress on `ExtNormInput`.
- `Core/` and `H2/` are finished and may be imported; do not edit them.

# New division of work, 2027-01-02 (replaces the earlier one)

**Chief's team: H4.** New files only in `Tracking/H1Sharp/` and `Tracking/H4/Close/`. Targets of the first round:
`trkH1SharpTime` (`H1Sharp/Interface.lean`), `trkH4c_WeightClaim` and `trkH4c_WeakClaim` (`H4/Close/Defs.lean`).
Then `trkH4All`, with `trkH3All` and `trkA4All` as hypotheses until Team B has closed them.

**Team B, in this order, as far as possible in parallel:**
1. **H3: close `trkH3All`.** Correct the profile `trkH3_m6_extProfile` (factor `exp(α(u s (y 0) − mfun t))`, see the answer above) and bound it with
   `trkC_backward_bound`. Restrict `trkH3Close_CentredIdentity` to `trkP3_RefData`: as stated it is too general. Obtain it from
   `trkC_backward_repr`. Then `FluxRepInput`, `MomentInput`, and the final assembly.
2. **A4: close `trkA4All`**, using the backward core (`trkC_backwardCore_proved`, `trkC_backward_bound`). H4 needs it for `eq:exp`.
3. **F1 for `ν > 0`.**

Team B does not edit `RefData.lean`, `BackwardRefData.lean`, `Core/`, `H1Sharp/`, `H2/`, `H4/`, and does not start F2, F3, V, R2, R3, X.
On a STATEMENT_ISSUE: report it, push, and go on with the next item; do not stop the whole team.
