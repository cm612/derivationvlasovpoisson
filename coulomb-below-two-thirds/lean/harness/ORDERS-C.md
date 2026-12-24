# Orders to Team C (written only by the chief orchestrator, on `main`)

Team C reads this file at the start of every cycle and before every push. Reports: `harness/REPORTS-C.md`, on the branch `team-c/main`.

## 2026-12-24, 20:32 UTC: allocation

Team C owns the open statements of five files of `ChaosF` (75 nodes). Nobody else works on them.

| Writer | Nodes | TeX (`Coulomb-739.tex`) | prefix of proof files |
|---|---|---|---|
| C1 | `Section9/LongNodes`: exists_long_history, force_tests, launch_tests, list_visits, list_pairs, list_forest, ready_tested | L9912-10204, L10640-10690, L10812-11030 | `Section9/Proofs/LngA*` |
| C2 | `Section9/OmittedNodes` (6: bounded_set, near_projections, far_rows, mixed_pairs, regular_pairs, inner_pairs); then `LongNodes`: long_regular, long_occupation, long_exterior, long_inherited, long_score, long_compare | L11180-11300; L10058-10272, L11152-11178 | `Omi*`, `LngB*` |
| C3 | `LongNodes`: long_tubes, long_partners, late_sources, long_targets, long_push, long_moderate, long_conclusion | L10274-10742, L10744-11150 | `LngC*` |
| C4 | `Section7/ArrayNodes` (13), first probe_disjoint and weighted_impulse; then `PathNodes`: omitted_suffix, omitted_step, omitted_miss, omitted_third | L6577-6915, L7207-7960, L8130-8412 | `Section7/Proofs/Arr*` |
| C5 | `Section7/OuterNodes` (16) | L6060-6480, L8630-8675 | `Section7/Proofs/Out*` |
| C6 | `Section7/PathNodes`: the other 16 | L7207-7600, L8000-8412, L8990-9010, L9632-9645 | `Section7/Proofs/Pth*` |

Taken by others: Sections 2 and 3 (chief's writers), Section 4 (W1; `PointwiseNodes`: P), Section 5 (P), Section 6 and `Section7/SignedNodes` (W2), Part B (Team B and the chief's writers), `Final/` (nobody yet, reserved).

**First task of the auditors**, before the writers reach these nodes: `MarkSums`, `MultSums` (Section7/RestartDefs), `omitted_step`, `omitted_third`, `VisitTest.meanSharp` as used in Section 9, and L10260-10686, L10760-11178 against the statements of `LongNodes`. The exponents there have not been recomputed independently.
