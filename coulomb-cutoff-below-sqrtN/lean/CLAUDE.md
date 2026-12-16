# Lean formalisation of "The three-dimensional Vlasov–Poisson limit and its fluctuations below the square root scale" and "Mean-field derivation of the three-dimensional Vlasov–Poisson system with cutoff below N^{-1/2}"

Main session: this project is run under LEAN_FORMALISATION_HARNESS.md. Read it before acting, then harness/STATUS.md for the current phase. You decide on your own; see its section 2.
Subagents: do not read the harness. Follow your brief and the rules below.

Rules for everyone:
1. Mathlib is the only dependency. Import specific Mathlib modules and this project's modules.
2. Standard axioms only. No axiom, opaque, unsafe, extern, partial def, implemented_by, native_decide.
3. No sorry or admit in finished work. The one exception is the last line of Challenge.lean.
4. Do not change definitions or theorem statements unless you are the main session. If a statement looks wrong, stop and report STATEMENT_ISSUE.
5. Never use a Mathlib name you have not confirmed with #check, exact?, or grep.
6. Lean files are `module` files with a module docstring and docstrings on declarations; library CoulombCutoff, namespace CoulombCutoff.
7. Check single files with `lake env lean <file> 2>&1 | head -40`. Do not run `lake update`.
8. Report every place where your statement or argument differs from the paper's.
9. Do not ask the user anything. If you face a choice, take the option you recommend and say which.
10. Keep returns short and in the standard report format.
