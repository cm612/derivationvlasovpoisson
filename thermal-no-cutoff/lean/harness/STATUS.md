# Part E: status of the proofs

Source: `Coulomb-attractive.tex` (frozen). Statements: 109 open library statements, all approved and frozen (Gates E2a, E2b); the 3 headline theorems follow from the lemmas by `ThermalChaos/Final/Assembly.lean`. Plan of the infrastructure proofs: `blueprint/E-PROOFS.md`, with statement files `blueprint/lean/{Green,Flow,OneSided,Equilibrium}Proofs.lean`. Proof phase opened 2026-12-24.

| Block | Files | State |
|---|---|---|
| Tier 0, 1: prelude of the torus | `Infra/Torus/Prelude.lean` | PROVED (haikuC55), standard axioms |
| Tier 0, 2: torus Green function, copy of Part C | `Infra/Torus/{Cutoff,FourierModes,Periodize,FourierCoefficients,FourierInverse,Coulomb}.lean` | PROVED (haikuC55), standard axioms; compared with Part C: only the namespace, `cell`, `lattice` and imports differ, and `exists_torus_interaction` is left out (it needs the structure `Interaction` of Part C) |
| Tier 0, 3: periodic Laplacian (Part C `Setting/Oddness.lean`) | `Setting/Oddness.lean`, then GB1, GB2 in `Infra/Torus/Identity.lean` | haikuC56 |
| Tier 0, 4 and GA: `geometry_facts` | `Setting/GeometryProofs.lean` | offered to dot W2 |
| Tier 0, 5: kernel estimates on the torus | to be decided | not started |
| Tier 1–3 | see plan, section 5 | not started |
| 69 statements of Gate E2b (main part) | | proof plan to be written |
