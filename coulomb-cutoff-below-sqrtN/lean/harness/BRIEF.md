# Brief for all workers (provers and auditor)

Setup, in every shell call:
`cd /home/user/derivationvlasovpoisson/coulomb-cutoff-below-sqrtN/lean && export PATH="$PWD/scripts:$PATH"`

Check a file (always with a time limit):
`timeout 550 lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false <file> 2>&1 | head -60`

Rules
1. Read `CLAUDE.md` first. No `sorry`, `axiom`, `native_decide`, `opaque`, `unsafe`, `extern`,
   `partial def`, `implemented_by` in finished work; no `lake update`; no new dependency.
2. Never change an existing definition or theorem statement. If one looks false or unprovable, stop
   and report `STATEMENT_ISSUE` with the precise reason (a counterexample if you have one).
3. Never use a Mathlib or project name you have not confirmed: `#check`, `exact?`, `grep -rn` in
   `.lake/packages/mathlib/Mathlib` or `CoulombCutoff`. The project already has about 4000 proved
   lemmas; grep it before proving anything general.
4. Edit only the files your task names, plus new auxiliary files your task allows. Develop in your own
   scratch directory (given in the task): copy the file there, or write a scratch file importing the
   module; install into `CoulombCutoff/` only a version that compiles. Never write into `.lake`.
   Never run `lake build`, never use git, never touch another worker's files, never kill processes
   you did not start.
5. The machine has 4 cores and 15 GB shared by everybody: at most ONE `lean` process per worker.
   Split long proofs into named lemmas (each with a one-line docstring) and check the lemma you are
   working on alone in a scratch file.
6. Work on paper first: write the informal proof in your scratch directory as a list of steps, each
   with the lemma that proves it. Then formalise one step at a time, with `sorry` for the others,
   and keep the file compiling at every stage.
7. `set_option maxHeartbeats` only on one declaration at a time, at most 1000000, and report it.
8. Files are `module` files (`public import`, `@[expose] public section`). A docstring on every
   declaration, naming the paper line when there is one. Line length at most 100.
9. Every place where your argument differs from the paper's is reported and noted in the docstring.

When stuck: after three really different attempts on one goal, send the auditor a message
(`SendMessage`, to `auditor`; load the tool with ToolSearch `select:SendMessage`): the goal state, the
file path, what you tried, and the error. Go on with another part of the task meanwhile. If no
answer comes and nothing else is left, finish with a report.

Final report (at most 25 lines; this is the only thing the orchestrator sees):
`PROVED:` names. `OPEN:` names with the exact remaining obstacle. `FILES:` changed or created.
`CHECK:` the last compile command and its output. `AXIOMS:` output of `#print axioms` for each main
lemma. `DEVIATIONS:` / `STATEMENT_ISSUE:` if any. Report honestly: a lemma with a `sorry` left
in it or in one of its new helpers is OPEN.
