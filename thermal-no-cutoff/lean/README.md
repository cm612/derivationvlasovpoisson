# Lean formalisation of Part E

This package covers **Part E** of the [repository roadmap](../../README.md): the Vlasov–Poisson limit without cutoff for thermal
data, attractive and repulsive, on the torus and in a harmonic trap ([`Coulomb-attractive.tex`](../Coulomb-attractive.tex)).

**Status.** Complete: no `sorry`, only Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`).

The theorem `ThermalChaos.thermal_claims` ([`Final/Claims.lean`](ThermalChaos/Final/Claims.lean)) is the conjunction of twelve claims, defined in
[`Final/ClaimDefs.lean`](ThermalChaos/Final/ClaimDefs.lean).

| Result | Claim |
|---|---|
| The Green function of the torus exists and is unique | `GreenClaim` |
| The examples of thermal data: `ρ = 1` on the torus; the trap with `βω² = 1` and small `β` | `ExamplesClaim` |
| Attraction (Theorem `theo:main`): entropy on a set of initial conditions of probability at least `1 - C N^{-α}`, marginals | `AttractionClaim` |
| Repulsion (Proposition `prop:repulsion`): the centred partition function; global flow, entropy, marginals for all times | `PartitionClaim`, `RepulsionClaim` |
| Trajectories and close encounters, both signs (Theorem `theo:paths`) | `PathsClaim` |
| No encounter at distance `o(1/N)` (whole system) and `o(N^{-1/2})` (tagged particle); the empirical measure on trajectories | `EncountersClaim`, `EmpiricalClaim` |
| Moving profiles (Remark `rem:motion`) | `MotionClaim` |
| The partition function with prescribed positions (Remark `rem:fixed`) | `FixedMarksClaim` |
| Attraction up to times of order `log log N` (Remark `rem:time`) | `LongTimeClaim` |
| The order `N^{-1/3}` is attained by the acceleration term (Remark `rem:sharp`) | `SharpClaim` |

The library also contains the statement that for attraction the Gibbs measure has infinite mass
(`attractive_gibbs_diverges`, [`Final/Divergence.lean`](ThermalChaos/Final/Divergence.lean)), and three more
results for the moving profiles of Remark `rem:motion`, uniform in the profile: no encounter at distance `o(1/N)` and `o(N^{-1/2})`
(`moving_encounters`), the empirical measure on trajectories (`moving_empirical`), and global existence almost surely for repulsion
(`moving_global`), in `Final/MotionEncounters.lean`, `MotionEmpirical.lean` and `MotionGlobal.lean`.

[`Challenge.lean`](Challenge.lean) states the claims with Mathlib's notions, without importing the library; it ends with a
deliberate `sorry`. The line-by-line audit of the paper is in [`harness/AUDIT-TEX.md`](harness/AUDIT-TEX.md), the choices made in
the statements are in [`harness/DECISIONS.md`](harness/DECISIONS.md).

## Conventions

* `ζ_N` is the supremum of the times up to which a solution with distinct positions exists. A configuration which has failed is in a cemetery state, and a failure
  before or at `T` belongs to every exceptional event.
* Positions on the torus are the representatives in `[0,1)³`; the equations of motion are solved for lifts to `ℝ³`, distances are periodic.
* Mathlib's `tvDist` is the total variation norm, twice the supremum over events; the statements divide it by two.
* The constants depend only on the geometry, on `β`, on a bound of `ρ`, and on `T` for the estimates on `[0,T]`.

## What is not formalised

* That the constants can be computed: Lean states that they exist and what they depend on.
* The remark that without confinement in `ℝ³` there is no thermal density.
* The discussion of previous results.

## Check the results

The package needs the Lean package of Part A at `../../coulomb-cutoff-below-sqrtN/lean`. With Lean and Mathlib installed:

```sh
lake build ThermalChaos
bash scripts/audit.sh
```

The script looks for forbidden words, checks that the claims of `Challenge.lean` and of the library are the same terms,
definition by definition, and checks the axioms.
