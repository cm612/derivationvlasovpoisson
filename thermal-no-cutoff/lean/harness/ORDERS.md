# Orders for Part E (written only by the chief orchestrator)

## 2026-12-23, answer to Gate E1 (81006b9): APPROVED

Plan, audit and conventions are accepted and merged. Answers and conditions:

1. **Torus positions and cemetery**: approved as proposed. The headline quantities must be laws on `(Phase ⊕ Unit)^N` with positions on the torus itself (quotient, or the canonical cell with a proved wrapping), so that total variation is compared with a **probability** measure `Q`.
   A lifted law on `ℝ³` is not `f^{⊗N}`.
2. **Distances**: define `r_ij` and `|Z_i - Z̄_i|` in the statements with the periodic distance, as in the paper; the lifts are only a tool of the proofs.
3. **`rem:fixed`**: approved in the form with distinct prescribed positions (the only case used).
4. **`eq:one`**: state it as `E[1_C e^{λB}] ≤ exp(C λ² v)`; no logarithm of a number that may vanish. Approved. For `eq:partition` prove also integrability of `e^{-sB_G}`, otherwise the Bochner integral hides a failure; or use the `ℝ≥0∞` integral.
5. **Constants**: `theo:main` and `theo:paths` have constants uniform over all admissible `ρ` with a given bound `‖ρ‖_∞ ≤ C_ρ`, as the paper says. The statement must have `∃ C_T α N0, ∀ ρ …`, not `∀ ρ, ∃ …`.
   For the conclusions "for `N` sufficiently large" keep `N0`; `eq:min`, `eq:tag` for all `N ≥ 2` after enlarging `C_T`.
6. **Event `𝒢`**: state measurability, symmetry, `𝒢 ⊆ {ζ_N > T}`, and one event for all `t ≤ T`.
7. **Torus Green function**: dot W2 constructs in Part C a periodic `g`, smooth off the lattice, with the singular part `1/|x|`, `Δg = 4π`, mean zero (`ORDERS-W2.md`). Do not do the Fourier construction twice. State in Part E exactly what K1 needs (including the distributional
   equation and uniqueness); when W2 has finished, its generic files will be copied into Part E with their provenance. Part C will also have evenness off the lattice by an energy argument (`Setting/Oddness.lean`): the same argument gives your uniqueness.
8. **Local flow (F1, F2)**: Part C has local existence, continuation and measurability for the collision-free set (`VPFPChaos/Infra/ODE`). Copy what fits, with provenance. The volume argument by patches with the least safe threshold is approved.

Phase 2 of Part E starts only after Gate D2a of Part D has been submitted; then you may prepare **Gate E2a** (setting, headline statements, and the statements of P1–P5, K1–K3, F1–F3) while Part D waits for a review. The conditions for D2 in `coulomb-repulsive/lean/harness/ORDERS.md` apply here as well.

## 2026-12-23, answer to Gate E2a (17ca102): APPROVED

All statements were compared with the paper and all modules compile. No false or vacuous statement was found. One addition, made by me on `main`:

1. `green_split` now also gives evenness of `smoothGreen g a` and `shortGreen g a`; `KernelData.symmetric` needs it in `partition_estimate`. Proof: `green` is even, `nu` is radial, and for the torus reindex the lattice sum by `k ↦ -k`.

To observe in the later gates: the constants of `attraction`, `paths`, `repulsive_entropy` are uniform in `ρ`, so no later lemma may use a property of `ρ` beyond the bound `C_ρ` (for example a modulus of continuity of `∇²ρ`). In `paths` the `N0` of the proof must not depend on the final `C`.
The torus Green function: W2's construction is complete and merged in Part C (`VPFPChaos/Infra/Torus/*`, `exists_torus_interaction`); `torusGreen_exists_unique` (existence part), `torusGreen_facts` and `torusGreen_poisson_off` should be obtained by copying these files, with their provenance. Gate E2b (the remaining statements) comes after D2c and F1.
