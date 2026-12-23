# Orders for dot W2 (writer): separate lemmas of Part C

Written only by the chief orchestrator. Common rules: `COORDINATION.md` in this folder. Package: `vpfp-no-cutoff/lean`, namespace `VPFPChaos`.

**Goal.** Prove the parts of the end of Part C which do not depend on the stopping estimates now being written by Team A.
Blueprint: `harness/blueprint/ENDGAME.md`; statements in `harness/blueprint/lean/Endgame.lean` (compiles with `sorry` only).
Read first: `CLAUDE.md` of the package, `harness/DECISIONS.md`, sections 0, 5, 6, 7 and 9 of `ENDGAME.md`. For you, the orders here replace the sentences of `CLAUDE.md` on git commands and on `lake build`.

**Files, in this order** (each file is one commit):

1. `VPFPChaos/Endgame/Arith.lean`: `gronwall_source`, `exponents`.
2. `VPFPChaos/Endgame/Columns.lean`: `deleted_columns`, `force_decomposition` (group E-F). First put the definitions which they need (those of section E4 only) in `VPFPChaos/Endgame/DefsForce.lean`. Search the library before defining; do not copy the namespace `Blueprint`.
3. `VPFPChaos/Endgame/IidQ.lean`: `iid_Q_bound`, `Vfun_bounded` (group E-F).
4. `VPFPChaos/Endgame/Thin.lean`: `thin_inequality`, `thin_exp_bound` (group E-G; uses `Infra/Matching/`).
5. `VPFPChaos/Endgame/Transfer.lean`: `transfer_small`, `particle_klDiv_le`, `particleLaw_symmetric`, `block_variance` (first half of group E-J; uses `Infra/Entropy/`). Do not start `entropy_case_part` or `empirical_part`.
6. `VPFPChaos/Occupation/*.lean`: `OccStar` (group E-N, 400-600 lines; paper `VPFP-occupation.tex`). Prove it as a theorem `occStar_holds : OccStar`. Model: `VPFPChaos/Stops/Angular*.lean`, where `angular_holds` is proved. Many `AngularBounds` lemmas hold for general `d`.
7. `VPFPChaos/Infra/Torus/*.lean`: an `Interaction` with `geom = .torus` exists, for each `c, σ > 0` and each sign (`VPFPChaos/Setting/Kernel.lean`). This shows that the torus theorems are not empty. Before you write proofs, put the route in the report (Ewald sum, or `χ(x) c/|x|` periodised plus a smooth periodic solution of a Poisson equation by Fourier series) and prove the route with fewer lines.

If an item needs `CompSetting` or anything from `Stops` which is not in the library, skip it and say so.

**Report** in `harness/orders/REPORT-W2.md` after each file. Push each finished file; do not wait for the review.
