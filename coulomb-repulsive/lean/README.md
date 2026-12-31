# Lean formalisation of Part D

This package covers **Part D** of the [repository roadmap](../../README.md): the three-dimensional Vlasov–Poisson limit in the
repulsive case with cutoff `N^{-2/3+δ}` ([`Coulomb-repulsive.tex`](../Coulomb-repulsive.tex)).

**Status.** Complete: no `sorry`, only Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`).

| Result | Lean |
|---|---|
| Main theorem (Theorem `I:result`) | `repulsive_main`, [`Final/Headline.lean`](RepulsiveChaos/Final/Headline.lean) |
| Extension to all exponents `0 < σ < δ/2` of the core (remark after the theorem) | `repulsive_main_extended`, same file |
| Convergence in total variation for `m = o(N^{5/6+δ/8})` particles, uniformly on `[0,T]` (remark after the theorem) | `repulsive_chaos`, [`Final/ChaosCorollary.lean`](RepulsiveChaos/Final/ChaosCorollary.lean) |
| Example: the solution with datum proportional to `exp(-√(1+|x|²+|v|²))` satisfies the assumptions on some interval `[0,T]`, `T > 0`, and is not stationary there | `repulsive_example`, [`Final/ExampleHeadline.lean`](RepulsiveChaos/Final/ExampleHeadline.lean) |
| Two particles which stay in a linear core on `[0,T]` | `linear_core_residence` |

[`Challenge.lean`](Challenge.lean) states the claims with Mathlib's notions, without importing the library; it ends with a
deliberate `sorry`. The same theorem in the library is `RepulsiveChaos.repulsive_claims`
([`RepulsiveChaos/Final/Claims.lean`](RepulsiveChaos/Final/Claims.lean)). The line-by-line
comparison with the paper is in [`harness/AUDIT-FINAL.md`](harness/AUDIT-FINAL.md).

## What is not formalised

That the constants can be computed: Lean states that they exist and depend only on `δ, σ, T` and the bounds and the interval in the data.

## Check the results

The package needs the Lean package of Part A at `../../coulomb-cutoff-below-sqrtN/lean`. With Lean and Mathlib installed:

```sh
lake build RepulsiveChaos
bash scripts/audit.sh
```

The script looks for forbidden words, checks that the claims of `Challenge.lean` and of the library are the same terms,
definition by definition, and checks the axioms.
