A.I6.4 glz_decoupled_moment — L1 attempt 1 blocker (Sonnet), 2026-12-16
No edits. Needs:
1. ROSENTHAL(q): independent centred ξ_i, q ≥ 2: ‖Σξ_i‖_q ≤ C(√q (Σ E ξ_i²)^{1/2} + q ‖max_i|ξ_i|‖_q), C absolute (Pinelis / Latała / Johnson–Schechtman–Zinn).
2. Conditional version of 1 via Fubini on Measure.pi: for F with E_X F(y,X) = 0, apply 1 to ξ_i = F(y, X_i) for each y, then L^q(Y).
3. TALAGRAND-moment: independent Y_j, countable class 𝒜: ‖sup_f |Σ_j (f(Y_j) − E f)|‖_q ≤ C(E sup + √q σ + q ‖max_j sup_f |f(Y_j)|‖_q), σ² = sup_f Σ Var f(Y_j) (Bousquet / Klein–Rio / Adamczak, moment form; e.g. Boucheron–Bousquet–Lugosi–Massart 2005 entropy method).
4. Operator-norm representation sup_{‖a‖₂≤1} and the bound on the off-diagonal canonical part of Σ_{j,j'} g(Y_j,Y_j'), g(y,y') = ∫ h(x,y)h(x,y') dμ(x): decoupled order-2 chaos; 3 twice (GLZ Prop 3.2 style).
5. Row/sup: E_X H(x,Y_j)² ≤ ‖H‖_row²; norm comparisons from Norms.lean.
6. Assembly: q/2-moment of N Σ g via 4 gives √q‖H‖₂ and q‖H‖_op; the max term via 1 and 5 gives q^{3/2}N^{−1/2}‖H‖_row and q²N^{−1}‖H‖_∞.
