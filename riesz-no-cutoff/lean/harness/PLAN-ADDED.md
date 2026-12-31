# Part B: statements added after the audit of 31 December (00:58 UTC)

An audit of all frozen statements for clauses without content, junk values and omissions found the following. The first three concern the text of theorems and remarks, the others are consequences stated after the theorems. The drafts below compile; they go into the library together with their proofs.

| Item | TeX | State |
|---|---|---|
| `eq:maxwell` and convergence for γ > ω/3 (`Variants/MaxwellLayer.lean`) | 2154–2233 | proved, without further hypothesis |
| concentration criterion and weak chaos (`Variants/Concentration.lean`) | 2234–2272 | proved |
| `lemma_micro_symbol`: `BaseProfile` too strong (polynomial growth of ∇ log f must be allowed, also for the first derivative) | 408–417 | proved for every flat profile: `micro_symbol_flat` (`Variants/MaxwellLayer.lean`); the frozen statement with `BaseProfile` is unchanged |
| `lemma_micro_symbol`: the locality clause has little content, since the corrections are chosen after f and a | 415–417 | not strengthened; no proof uses it (see README) |
| random perturbation in `cor:dense`, law independent of u (`ProofsB/VarCor/VarCorDenseMain.lean`, `ProofsB/DenseData/DenseLawData.lean`) | 2804–2807 | proved |
| existence of the family of data X in `cor:dense` (`ProofsB/DenseData/DexMain.lean`) | 2793–2807 | proved |
| path maximum and TV: necessary condition t_N log N → 0 (`ProofsB/VarCor/VarCorPath.lean`) | 2316–2319 | proved |
| TV → 1 in `eq:fixed` (`ProofsB/VarCor/VarCorFixed.lean`) | 2511 | proved |
| full law close to the product iff tℓ → 0; transition at N/√(log N) (`ProofsB/VarCor/VarCorSoft.lean`) | 3043–3046 | proved |
