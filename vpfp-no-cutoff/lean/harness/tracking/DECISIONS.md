# Interface decisions for Team B tracking

## S1: the `n/N` interaction strength and kernel

`trkS1_forceFactor_eq` uses `I.c = n/N` and `I.K = (n/N) • kC`.
Part C's `force` divides the sum of `I.K` by the actual particle count `n`, so this gives
`(1/n)(n/N) kC = (1/N) kC`, exactly the stopped subsystem in PLAN.md.  An earlier draft
paired `I.c = n/N` with `I.K = kC`; that was incompatible with `wholeInteraction`, whose
kernel already contains the strength `c`, and was corrected before Gate 1.

## S2: Carathéodory and differentiability hypotheses

The fixed-noise `C¹` flow is stated for fields which are bounded and spatially Lipschitz on
`[0,T]`, and additionally `C¹` in space and measurable in time.  Spatial Lipschitzness alone
does not make the endpoint map `C¹`, and time measurability is needed for the integral equation.
The initial density in `trkS2FInDensity` is measurable, as in frozen `IsData`.  Constants are
chosen before `ν`, uniformly for `0 ≤ ν ≤ 1`.
