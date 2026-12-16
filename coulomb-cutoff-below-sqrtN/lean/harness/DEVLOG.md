# Deviation log (terse; rendered into DEVIATIONS.md by repo-scribe)

Format: paper label | what the paper does | what the Lean does | effect | declarations
Planned at Phase 1 (details in PLAN.md §7.2; identifiers there are provisional, DEVIATIONS.md assigns final ones):
- S4/D1 | theo:main (rev4), theo:main (rev3) | f solves VP for t ≥ 0; [−1,0] by time reversal in the proof | IsClassicalVPSolution on all t ∈ ℝ | narrower (equivalent given existence on ℝ, I5) | IsClassicalVPSolution
- S8/D2 | eq:tv | ‖·‖_TV total variation mass | Mathlib tvDist | different form (factor absorbed in C) | marginalLaw, tvDist
- S7/D3 | theo:main | "with probability ≥ 1 − C_D N^{−D}" | outer measure of the bad set ≤ C_D N^{−D} | different form
- D4 | theo:main | class of f unstated | any IsClassicalVPSolution with f 0 = f_in; eq:bounds derived | choice
- D5 | theo:main | eq:log and eq:tv "with probability" | eq:log probabilistic, eq:tv deterministic | choice (reading)
- D6 | theo:main | N large | ∀ N ≥ 2 | different form
- D7 | prop:fixed | o(p), N large depending on A | explicit quantifiers ∀A ∀δ ∃N₀ | different form
- D8 | lem:omit | 0 ≤ H ≤ 1, used once, 𝒢 implicit | H ≤ 2, finite family, explicit 𝒢 | stronger/choice
- D10 | eq:transfer | λ ≤ Bp | every B > 0 | different form
- D11 | eq:force (3.3b) | any prescribed I | each fixed I | different form
- D12 | rev4 §1.1 dichotomy | sketch | theorem for independent characteristics | choice
- D13 | rev4 Remark 6(d), Remark 7 (H^{−r}) | cited from rev3 | delivered in Stage B | choice
- D15 | rev3 Thm 1(b) | +∞ convention | positivity clause | different form
- D16 | rev3 N^{o(1)} | N^{o(1)} | ∀σ>0, ≤ C_σ N^σ | different form
- D17 | rev3 extended range | if eq:disp | DispersionHyp as hypothesis | as stated
- D19 | S3 | the particle flow | all flows Φ with Φ 0 = id and the ODE | different form
