# Team D · Corollary 11

## First cycle, 2026-12-30

Started from main f6379273c, including the 20:42 orders. The first build is running.
The six Sol 6.2 writers and the auditor share three simultaneous subagent slots
in rotation. The prescribed setup script started an internal Lake update during
bootstrap. We interrupted it and used the checked-in revisions to populate the
cache. Both manifests and the toolchain are unchanged.

The family proof needs a spatial derivative estimate in addition to
`zlg_field` (ZlgField.lean, line 108), which controls the field values.
We are generalising the spatial and field estimates from ZflSpatial and
ZflField to `UniformSchwartz`, then applying linearity to the transported
envelope. The first gate is in progress. No contradiction of the manuscript
or the frozen statements has been found.

| Job | Status |
|---|---|
| D-1 | Open, fixed-radius kernels and spectral resolution |
| D-2 | Open, weighted backward equation |
| D-3 | Open, independent shells and weighted visits |
| D-4 | Open, pair sums, stopped approximation and lower-range microscopic bound |
| D-5 | Open, joint convergence and contiguity |
| D-6 | Open, projection and empirical process |
| Upper microscopic estimate | Awaiting Team C for the mixture |
| Coulomb | Conditional on `ZovMicro` for the mixture by `zov_corollary` |

No new heartbeat overrides. The definitive list of skeleton inputs will follow
after the first gate compiles.
