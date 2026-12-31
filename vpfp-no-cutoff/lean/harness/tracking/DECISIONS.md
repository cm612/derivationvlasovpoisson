# Interface decisions for Team B tracking

## S1: the `n/N` interaction strength and kernel

`trkS1_forceFactor_eq` uses `I.c = n/N` and `I.K = (n/N) • kC`.
Part C's `force` divides the sum of `I.K` by the actual particle count `n`, so this gives
`(1/n)(n/N) kC = (1/N) kC`, exactly the stopped subsystem in PLAN.md.  An earlier draft
paired `I.c = n/N` with `I.K = kC`; that was incompatible with `wholeInteraction`, whose
kernel already contains the strength `c`, and was corrected before Gate 1.
