# Lean formalisation of Part F

This package covers **Part F** of the [repository roadmap](../../README.md): the Vlasov–Poisson limit for the repulsive
Coulomb force with a regularised core of radius `N^{-β}`, `7/10 ≤ β ≤ 739/1000`, below the exponent `N^{-2/3}`
([`Coulomb-739.tex`](../Coulomb-739.tex)). The library is `ChaosF`; it imports the Lean packages of Part A
([`coulomb-cutoff-below-sqrtN`](../../coulomb-cutoff-below-sqrtN/lean)) and of Part D ([`coulomb-repulsive`](../../coulomb-repulsive/lean)).

[`Challenge.lean`](Challenge.lean) states the main claims with Mathlib's notions, without importing the library. Each claim
ends with a deliberate `sorry`; the proofs are in the library. [`scripts/audit.sh`](scripts/audit.sh) checks that the
statements of `Challenge.lean` and of the library are the same terms, definition by definition, and that the theorems use
only Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`).

## What is proved

Each row is a theorem of the library, with its file in `ChaosF` and its place in [`Coulomb-739.tex`](../Coulomb-739.tex).
Line numbers are those of the current `Coulomb-739.tex`.

| Lean name | File | Paper: section, label, lines |
|---|---|---|
| `ChaosF.exponent_899685` | `ChaosF/Final/Statement.lean` | Introduction, Main result: the exponents `p = N^{0.100315}` (L130) and `o(N^{0.899685})` (L155) |
| `ChaosF.main_result` | `ChaosF/Final/Statement.lean` | Main result, Theorem `I:result`, L138–152 |
| `ChaosF.main_chaos` | `ChaosF/Final/Statement.lean` | Main result, the propagation of chaos in total variation after `I:result`, L154–156 (no label) |
| `ChaosF.main_trajectories` | `ChaosF/Final/Statement.lean` | Trajectories, close encounters and fluctuations, display L179–185; proof of `paths:results` (L11344) in "Trajectories and encounters on the Newtonian flow", L11336 |
| `ChaosF.main_thermal` | `ChaosF/Final/Statement.lean` | Maxwellian tails, Corollary `I:thermal`, L11717–11731, with Remark `rem:tail` (L163–173) |
| `ChaosF.thermal_all` | `ChaosF/Final/Statement.lean` | Maxwellian tails, L11717–11733: the conjunction behind `I:thermal` and the thermal forms of the statements below |
| `ChaosF.main_flux` | `ChaosF/Final/Extras.lean` | Flux correction for the first marginal, `flux:eq`, L11504–11517 (proof L11518–11575) |
| `ChaosF.main_core_work` | `ChaosF/Final/Extras.lean` | The contribution of the core, `corework:bound`, L11466–11485 (label L11471) |
| `ChaosF.main_weak` | `ChaosF/Final/Extras.lean` | Weak observables, Corollary `weak:result`, L11583–11600 |
| `ChaosF.small_input` | `ChaosF/Final/Extras.lean` | Auxiliary: the small-scale pair counts used in the proof of the trajectory statement (no label of its own) |
| `ChaosF.main_example` | `ChaosF/Final/Further.lean` | The example `f_0` proportional to `exp(-√(1+|x|²+|v|²))`, L154–161 |
| `ChaosF.main_tagged_core` | `ChaosF/Final/Further.lean` | A tagged particle enters the core of another one with probability at most `C N ε²`, L186–189 |
| `ChaosF.main_tagged_radius` | `ChaosF/Final/TaggedRadius.lean` | A tagged particle at radius `r`: the probability of meeting another particle within `r` is at most `C N max(r,ε)² + C e^{-cp}`, L186–189 and L11349–11352 |
| `ChaosF.main_tagged_radius_tendsto` | `ChaosF/Final/TaggedRadius.lean` | A tagged particle at radius `r = o(N^{-1/2})`: the supremum over the labels tends to zero, L11349–11352 |
| `ChaosF.main_smooth_core` | `ChaosF/Final/Further.lean` | Smooth cores, L208–231 |
| `ChaosF.smooth_core_exists` | `ChaosF/Final/SmoothCoreExists.lean` | Smooth cores exist: every `N ≥ 2` admits a `SmoothCore` with `C₁ = 4`, L209–216 |
| `ChaosF.main_signed_flux` | `ChaosF/Final/Further.lean` | Signed effect of the flux, L11641–11667 |
| `ChaosF.main_clt` | `ChaosF/Final/Further.lean` | Limit of the fluctuations, Corollary `weak:clt`, L11669–11684 |
| `ChaosF.main_thermal_further` | `ChaosF/Final/Further.lean` | Corollary `I:thermal`: flux, weak observables and signed flux under the thermal condition, L11717–11733 |
| `ChaosF.main_thermal_clt` | `ChaosF/Final/Further.lean` | Corollary `I:thermal`: fluctuations under the thermal condition, L11717–11733 |
| `ChaosF.main_thermal_example` | `ChaosF/Final/Further.lean` | Corollary `I:thermal`: the example with any `ψ ∈ C_b^∞(ℝ⁶)`, L11717–11733 |
| `ChaosF.flow_general` | `ChaosF/Final/Barrier.lean` | The flow of a repulsive force regular away from the origin: existence off a null set, uniqueness, volume preservation, density version; L394–408 (bounded core) and L13206–13208 (no regularisation) |
| `ChaosF.density_general` | `ChaosF/Final/Barrier.lean` | Density version of the law for any continuous density `f_0`; Section "A limitation on the probability bound", L13164 |
| `ChaosF.tail_barrier` | `ChaosF/Final/Barrier.lean` | Theorem `thm:tailbarrier`, L13171 |
| `ChaosF.tail_barrier_pair` | `ChaosF/Final/Barrier.lean` | The single-pair bound (second case of `thm:tailbarrier` and its remark), L13375–13380 |
| `ChaosF.tail_barrier_at_q` | `ChaosF/Final/Barrier.lean` | Remark at `ε = q`, L13371–13375 |
| `ChaosF.gaussian_barrier` | `ChaosF/Final/Barrier.lean` | Corollary `thm:gaussianbarrier`, L13314 |
| `ChaosF.gaussian_barrier_uncut` | `ChaosF/Final/Barrier.lean` | The second bound of `thm:gaussianbarrier` without cutoff, L13314 |
| `ChaosF.gaussian_barrier_at_q` | `ChaosF/Final/Barrier.lean` | Final remark of the section, Maxwellian case at `ε = q`, L13314–13405 |
| `ChaosF.barrierForce_flowKernel` | `ChaosF/Final/Barrier.lean` | Auxiliary: the forces of Section 13 belong to the class of `flow_general`, for every `ε ≥ 0` |
| `ChaosF.gaussian_barrier_exp` | `ChaosF/Final/BarrierMore.lean` | The exponential clause of `thm:gaussianbarrier` (Maxwellian case): the confidence `exp(-κp)` holds for every `κ > 0`, L13187 and L13314–13323 |
| `ChaosF.tail_barrier_confidence` | `ChaosF/Final/BarrierMore.lean` | Remark for `thm:tailbarrier`: for `ε = o(q/p²)` the confidence `exp(-c'p)` is violated, L13307–13312 |

`Challenge.lean` contains every theorem of the table except `ChaosF.small_input`, which is auxiliary: 31 theorems in all, with
their definitions. 
## Conventions

* `N ≥ 2` in all the theorems about `N` particles. The exponent `β` lies in `[7/10, 739/1000]`, `η = 10^{-6}`, and the core
  transition `ζ` is a parameter with `Cutoff ζ`: it is fixed before the constants, which depend on `ζ`, `β`, `T`, the padding,
  and the constants of the datum (`ChaosData`), as in the paper.
* The core force is `K_ε(x) = ε^{-2} g(|x|/ε) x/|x|` with `g(r) = ζ(r) r^{1-σ*} + (1-ζ(r)) r^{-2}`, `σ* = η`, and `K_ε(0) = 0`.
* Total variation is half Mathlib's `tvDist` (the `L¹` distance of the densities). Relative entropy is `klDiv` in `ℝ≥0∞`.
* Bad events are measured by outer measure, `productLaw f 0 N (bad) ≤ ENNReal.ofReal (...)`. In the statements of Section 13
  (`Barrier.lean`) a lower bound on a probability is given by a measurable set of at least that probability.
* `ChaosData` is the datum class of the paper: smooth (`C^∞`) positive solutions of `eq:vp` on a padded window, with
  exponential decay of the derivatives up to order three and bounds on `E` and `∇_v log f`. `ChaosData.toRepulsive` gives
  the `C⁴` class of Part D.

## Differences to the paper

Only facts found in the library and in `harness/` are listed here.

* **The supremum in time.** `Λ_t` and the trajectory bound are given as a bound on `sup_t` through the bad set
  `{Z | ∃ t ∈ [0,T], C p < |Λ_t(Z)|}`, and through a family `s i` with `sup_t ‖Z_i(t) - Z̄_i(t)‖ ≤ s i` and
  `(1/N) ∑ s i ≤ C N^{-1/3}`. These are the paper's statements: the bad set is the set where the supremum exceeds the bound,
  and the family can be taken to be the suprema.
* **The reference flow.** `main_trajectories` and `main_thermal` state the trajectory bound for every reference flow `φ` with
  `ReferenceFlow T pad f φ`. Existence of such a `φ` for every datum of `ChaosData` is a separate result of Part D
  (`RepulsiveChaos.referenceFlow_exists`), not part of the statements here.
* **The norm on phase space.** The norm on `ℝ³ × ℝ³` in the trajectory bound is the product norm (the sup norm), not the
  Euclidean norm. This changes only the constant `C`.
* **The core and the constants.** Earlier internal statements of the library had constants independent of the transition
  `ζ`. That is false (the constants must depend on the steepness of `ζ`), and it was corrected in `harness/DECISIONS.md`
  (entry of 2026-12-24, 20:45 UTC): `ζ` is fixed first, with the bound `CutoffBound`. The headline statements have this order.
* **The thermal condition.** `ThermalData` replaces `∇_v log f` by `∇_v log f + γ v` in the bounded quantity, as in
  Remark `rem:tail`; the bounds on `E` and on the derivatives of `f` are kept. The constants depend also on `γ`.
* **The data class in the intermediate results.** The internal results of Sections 2 to 9 use `BaseData` (bounds on the
  derivatives of the score of order one to three, not on the score itself), and `ChaosData` only where the paper compares with
  the likelihood under the true score (`harness/DECISIONS.md`, entry of 2026-12-30). The headline statements are unchanged.
* **Intermediate hypotheses.** Some internal statements were corrected by adding hypotheses which the paper states, for instance
  nonnegativity of a remainder (`S5.noncentral_shell`), `0 ≤ B` (`S7.weighted_impulse`) and the maximal exterior bound `ext:max`
  (`S7.long_ext_disp`). `harness/DECISIONS.md` records each one and states that the paper is not affected.
* **Citation.** The header of `ChaosF/Final/Statement.lean` cites Theorem `I:result` as L124–139. In the current
  `Coulomb-739.tex` it is at L138–152; the statement is the same.
* **The paper's own proof.** `harness/AUDIT-TEX.md`, a line-by-line audit of the paper, marks several steps as OPEN or BLOCKING
  (for instance F23, F42, F71, F92, F95 and F106). The Lean library proves the statements of this table; it does not depend on
  that audit, and the audit states what the paper's text does not yet prove in detail.

## What is not formalised

* That the constants can be computed: Lean states that they exist and what they depend on.
* The discussion of previous results and the remarks on the examples which are not theorems.

## Check the results

The package needs the Lean packages of Part A (`../../coulomb-cutoff-below-sqrtN/lean`) and of Part D
(`../../coulomb-repulsive/lean`), as in [`lakefile.toml`](lakefile.toml). With Lean and Mathlib installed:

```sh
lake build ChaosF
bash scripts/audit.sh
```

The script looks for forbidden words in the library, compiles `Challenge.lean`, checks that its 31 theorems are the
library's theorems term by term, and checks the axioms of the library's theorems.
