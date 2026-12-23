# Lean formalisation of Part C (Vlasov-Poisson-Fokker-Planck without cutoff, both signs)

Read `harness/DECISIONS.md` (binding) and the section of `harness/PLAN.md` for your task. Rules:
1. Dependencies: Mathlib and the Part A package `coulomb_cutoff` (generic modules only). Import specific modules. Never edit Part A from here.
2. Standard axioms only. No axiom, opaque, unsafe, extern, partial def, implemented_by, native_decide. No sorry or admit in finished work.
3. Do not change definitions or theorem statements given to you. If a statement looks wrong, stop and report STATEMENT_ISSUE.
4. Never use a Mathlib name you have not confirmed with #check, exact? or grep.
5. Lean files are `module` files with a module docstring and docstrings on declarations; library and namespace `VPFPChaos`.
6. Check single files with `timeout 550 lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false <file> 2>&1 | head -40`; one Lean process at a time;
   to write an olean add `-o .lake/build/lib/lean/<M>.olean -i .lake/build/lib/lean/<M>.ilean` (create the directory). Never `lake build` or `lake update`.
7. Report every place where your statement or argument differs from the paper's. No git commands that write.
8. Do not ask anything; take the option you recommend and say which. Keep reports short.
