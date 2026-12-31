# Lean formalisation of Part C

This package covers **Part C** of the [repository roadmap](../../README.md): the mean-field limit for the
Vlasov–Poisson–Fokker–Planck equation with the full Coulomb or Newton interaction, without cutoff, on `ℝ³` and `𝕋³`
([`VPFP-rev1.tex`](../VPFP-rev1.tex) and the companion note [`VPFP-occupation.tex`](../VPFP-occupation.tex)).

[`Challenge.lean`](Challenge.lean) states all the claims with Mathlib's notions, without importing the library; it ends with
a deliberate `sorry`. The theorem `VPFPChaos.Remark3.all_claims` in
[`VPFPChaos/Remark3/Claims.lean`](VPFPChaos/Remark3/Claims.lean) proves them: the library contains no `sorry`, and the proof uses
only Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`). The seven claims are

* `VPFPMainStatement`: the main theorem, for both signs: existence and uniqueness for the limit equation, the bound for
  independent data with its rate, propagation of chaos for data of bounded entropy per particle, the empirical measures, the
  forward equation;
* `RepulsionNoExplosionPart`: for repulsion almost surely no collision and no explosion;
* `RepulsiveIIDBoundClaim`: the bound for independent data and repulsion;
* `OccupationClaim`: the companion note: bound on path space, occupation of close pairs, range `k = o(N^{1/3})`;
* `Remark3Claim`: a prescribed smooth probability solution `h` with a local `L¹` initial trace satisfies `h ≤ ‖f_in‖_∞` for a short
  time, has a bounded tenth moment and a bounded field, and is the solution of the main theorem;
* `Remark3ForwardClaim`: hence the forward equation converges to `h` in total variation, for `k = o(N^{8/25})`;
* `ForwardRangeClaim`: the forward equation in the range `k = o(N^{1/3})`.

The library also proves the estimates of the companion note for one and the same stopping time: its probability, the shell bound,
the `r^{-4}` occupation bound of close pairs and the expected number of active labels (`occupation_shell_claim`,
[`Endgame/OccupationShell.lean`](VPFPChaos/Endgame/OccupationShell.lean)).

## What is not formalised

The smoothness of the limit for `t > 0`, and that the constants are computable; neither is used in the proofs. In Remark 3 the class of
the prescribed solutions is made precise in `IsSmoothProbSolution` (smooth for `0 < t < T`, unit mass, the equation almost everywhere, a local
`L¹` initial trace, no decay in `v`); the hypotheses of Feng and Wang themselves are not in the paper and are not formalised.
[`harness/AUDIT-FINAL.md`](harness/AUDIT-FINAL.md) compares the statements with the two papers line by line and lists every
difference, for example that solutions of the forward equation are weakly continuous in time by definition.

## Check the results

The package needs the Lean package of Part A at `../../coulomb-cutoff-below-sqrtN/lean`. With Lean and Mathlib installed:

```sh
lake build VPFPChaos
bash scripts/audit.sh
```

The script looks for forbidden words, checks that the claims of `Challenge.lean` and of the library are the same terms,
definition by definition, and checks the axioms.
