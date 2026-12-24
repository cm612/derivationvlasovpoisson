import Mathlib
import RepulsiveChaos.Blocks.Impulse
import RepulsiveChaos.Infra.Product

/-!
# Part F, Level 0 (items 0.3, 0.4, 0.5 of `ISOLATED-PROOFS.md` section 17): statements

Shared tools T2-T5 and the finite lemmas of the isolated proofs.  Everything here is a STATEMENT checked by the
Lean elaborator; the proofs are `sorry` except where marked `proved`.  Every docstring gives the route of the proof
and an estimate of its size in lines.  Truth checks at the edges (empty families, `b = 0`, `N = 0`, zero
denominators, non-measurable or non-integrable data, `ENNReal.toReal` of `∞`) are recorded in the docstring of each
statement under "Edges".  Names of Part D used: `RepulsiveChaos.radialLog`, `RepulsiveChaos.velocityJ`,
`RepulsiveChaos.radialLog_facts`, `RepulsiveChaos.rlog_hessian_ne`, `RepulsiveChaos.rlogCoef_bounds`
(`Blocks/Impulse.lean`), `RepulsiveChaos.disjoint_tuple_test` (`Infra/Product.lean`, T1, reused verbatim, not restated).
Mathlib names used by the routes were `#check`ed (see the end of the file).
Generalisations G1, G4, G5, G6: none is needed by any statement of this file.
-/

open MeasureTheory ProbabilityTheory Set Metric
open scoped ENNReal

namespace PartF.Level0

universe u v

/-! ## 0.3  T2: disjoint witnesses -/

/-- **T2 `disjoint_witness_tail`** (ISOLATED-PROOFS section 0, T2).  `W a` is an event depending only on the marks
of the tuple `support a`.  The probability that there exist `b` pairwise disjoint witnessed tuples is at most
`m^b / b!`, `m = ∑ a, P (W a)`.
Route: expected number of unordered `b`-sets of indices with pairwise disjoint supports and all `W` true is
`(1/b!) · E ∑_{ordered distinct} ∏ 1_{W}` `≤ (1/b!) m^b` by independence on disjoint blocks (the ordered-tuple
computation of `Infra/Product/P1.lean`, `Measure.pi` factorisation `Measure.pi_pi`/`iIndepFun` over disjoint
coordinate blocks), then Markov.  About 150 lines.
Edges: `b = 0`: the set is everything, both sides are `1` (`0^0 = 1`, `0! = 1`).  `m = 0` and `b ≥ 1`: every `W a` is
null, so is the union.  `support a = ∅`: then `W a` is `∅` or `univ`; independence still holds and the empty support
is disjoint from every other.  Non-measurable `W a` is excluded by `hW`; `toReal` of the measure is harmless because
`μ` is a probability measure (all values `≤ 1`).  The paper's use: `b = ⌈p/L^{1/2}⌉`, `(e m/b)^b ≤ e^{-b}` when
`m ≤ b/e²`, from `b! ≥ (b/e)^b`. -/
theorem disjoint_witness_tail {α : Type u} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    {N : ℕ} {ι : Type v} [Fintype ι] (support : ι → Finset (Fin N))
    (W : ι → Set (Fin N → α)) (hW : ∀ a, MeasurableSet (W a))
    (hdep : ∀ a (Z Z' : Fin N → α), (∀ i ∈ support a, Z i = Z' i) → (Z ∈ W a ↔ Z' ∈ W a)) (b : ℕ) :
    Measure.pi (fun _ : Fin N => μ)
        {Z | ∃ s : Finset ι, s.card = b ∧ (s : Set ι).PairwiseDisjoint support ∧ ∀ a ∈ s, Z ∈ W a}
      ≤ ENNReal.ofReal
          ((∑ a, (Measure.pi (fun _ : Fin N => μ) (W a)).toReal) ^ b / (b.factorial : ℝ)) := by
  sorry

/-! ## 0.4  T3, T4, T5 -/

/-- **T3 `near_identity_pushforward`**: a `C¹` map on a convex open set of `ℝ^k` whose derivative is within `δ < 1`
of the identity in the operator norm of the sup norm (= maximal absolute row sum) is injective, has Jacobian
`≥ (1-δ)^k`, and pushes a density bounded by `M` to a measure with density `≤ M (1-δ)^{-k}`.
Route: injectivity from `Convex.norm_image_sub_le_of_norm_fderivWithin_le` applied to `Φ - id` (Lipschitz constant
`δ`); `|det DΦ| ≥ (1-δ)^k` from the spectral radius of `DΦ - I` (complexification keeps the row-sum norm;
`det = ∏ (1+λ_i)`); then `MeasureTheory.lintegral_image_eq_lintegral_abs_det_fderiv_mul`.  About 120 lines.
Edges: `k = 0` (`Fin 0 → ℝ` is a point, `volume = 1`, `det = 1`, `(1-δ)^0 = 1`): the claim is
`g(Φ x) π x ≤ M ∫ g`, true since `Ω ⊆ {pt}` and `π ≤ M`.  `Ω = ∅`: both sides `0`.  `M = ∞`: `∞ · 0 = 0` in `ℝ≥0∞`; if
`∫ g = 0` then `g = 0` a.e., hence `g ∘ Φ = 0` a.e. on `Ω` by the change of variables with `det ≠ 0`, so the left side
is `0`, consistent.  `δ = 0`: `Φ` is a translation on each component.  `π` need not be measurable (lintegral
monotonicity); `g` is assumed measurable (Mathlib's change of variables does not need it, kept for the application).
Not claimed: Lipschitz `Φ` (F107 uses `C²` maps on the open set where the multiplier is positive). -/
theorem near_identity_pushforward {k : ℕ} {Ω : Set (Fin k → ℝ)} (hc : Convex ℝ Ω) (ho : IsOpen Ω)
    {Φ : (Fin k → ℝ) → (Fin k → ℝ)} (hΦ : ContDiffOn ℝ 1 Φ Ω) {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ < 1)
    (hD : ∀ x ∈ Ω, ‖fderiv ℝ Φ x - ContinuousLinearMap.id ℝ (Fin k → ℝ)‖ ≤ δ)
    (π : (Fin k → ℝ) → ℝ≥0∞) {M : ℝ≥0∞} (hM : ∀ x ∈ Ω, π x ≤ M)
    (g : (Fin k → ℝ) → ℝ≥0∞) (hg : Measurable g) :
    Set.InjOn Φ Ω ∧
      ∫⁻ x in Ω, g (Φ x) * π x ≤ M * ENNReal.ofReal (((1 - δ) ^ k)⁻¹) * ∫⁻ y, g y := by
  sorry

/-- **T4 `faa_di_bruno_scaling`**: derivatives of a kernel `K` (with `‖D^r K z‖ ≤ C_r (R+‖z‖)^{-2-r}`) composed with
`x ↦ x + w x - X`, where `‖Dw‖ ≤ 1/2`, `‖D^a w‖ ≤ A R^{1-a}` (`2 ≤ a ≤ j`) on the ball `B(x̂,3R)`, and
`R + ‖y - X‖ ≥ c (R + ‖x̂ - X‖)`: `‖D^j [K (y - X)]‖ ≤ C R^{1-j} (R + ‖x̂ - X‖)^{-3}`, `C = C (j, (C_r), A, c)` independent of
`R`, `K`, `w`, `x̂`, `X`.
Route: Faà di Bruno over set partitions of `{1..j}` into `r` blocks (Mathlib `FormalMultilinearSeries.taylorComp`
/ `ftaylorSeries` composition, `HasFTaylorSeriesUpToOn.comp`, or hand induction on `j`); blocks of size 1 cost
`3/2`, blocks of size `a ≥ 2` cost `A R^{1-a}`; exponent identity `(1 - r) + (r - j) = 1 - j`, using
`(R+‖x̂-X‖)^{-(r-1)} ≤ R^{-(r-1)}` for `r ≥ 1`.  About 250 lines (the combinatorics of partitions is the cost).
Edges: `j ≥ 1` is necessary (for `j = 0` the claimed bound `R·(R+d)^{-3}` is false when `R < d`).  `A = 0` and `R`
arbitrarily small are covered.  `E` arbitrary normed space (no dimension in the constant).  The bound is on the
within-derivative on the open ball, which is a unique-diff set. -/
theorem faa_di_bruno_scaling {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (j : ℕ) (hj : 1 ≤ j) (Cs : ℕ → ℝ) (A c : ℝ) (hA : 0 ≤ A)
    (hc : 0 < c) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (R : ℝ), 0 < R → ∀ (K : E → F), ContDiff ℝ j K →
      (∀ r ≤ j, ∀ z, ‖iteratedFDeriv ℝ r K z‖ ≤ Cs r * (R + ‖z‖) ^ (-(2 : ℝ) - r)) →
      ∀ (xh X : E) (w : E → E), ContDiffOn ℝ j w (ball xh (3 * R)) →
        (∀ x ∈ ball xh (3 * R), ‖fderivWithin ℝ w (ball xh (3 * R)) x‖ ≤ 1 / 2) →
        (∀ a, 2 ≤ a → a ≤ j → ∀ x ∈ ball xh (3 * R),
          ‖iteratedFDerivWithin ℝ a w (ball xh (3 * R)) x‖ ≤ A * R ^ ((1 : ℝ) - a)) →
        (∀ x ∈ ball xh (3 * R), c * (R + ‖xh - X‖) ≤ R + ‖x + w x - X‖) →
        ∀ x ∈ ball xh (3 * R),
          ‖iteratedFDerivWithin ℝ j (fun y => K (y + w y - X)) (ball xh (3 * R)) x‖ ≤
            C * R ^ ((1 : ℝ) - j) * (R + ‖xh - X‖) ^ (-(3 : ℝ)) := by
  sorry

/-- **T5a `moment_cancellation`**: `D : ℝ³ → ℝ³` integrable, supported in `B_ρ`, `∫‖D‖ ≤ C_D ρ`, with vanishing moments
`∫ L(x,…,x) D(x) dx = 0` for every continuous `j`-linear form `L`, `j < m`.  If `π = π₁ + π₂` with
`‖D^m π₁‖ ≤ C_π R^{-3-m}` and `|π₂| ≤ C_π R^{-3} η` on `B_ρ`, then
`‖∫ π D‖ ≤ C_D ρ C_π R^{-3} ((ρ/R)^m + η)`.
Route: subtract the Taylor polynomial of order `m-1` of `π₁` at `0` (annihilated by the moments), Lagrange/integral
remainder on the convex ball (`taylor_mean_remainder_lagrange` along segments, or the multi-variable Taylor formula
via `Convex`/`HasFTaylorSeriesUpToOn`), `1/m! ≤ 1`.  About 100 lines.
Edges: `m = 0` (no moment condition): remainder is `π₁` itself, bound `C_π R^{-3}`.  `ρ > 0` needed only for the ball
to have interior (the statement is stated for `ρ > 0`).  Non-integrable `D` is excluded by `hDi`; if the integrand is
not a.e. strongly measurable the Bochner integral is `0`, consistent.  `C_D ≥ 0`, `C_π ≥ 0`, `η ≥ 0` follow from the
hypotheses (the ball is nonempty). -/
theorem moment_cancellation (m : ℕ) {ρ R Cπ CD η : ℝ} (hρ : 0 < ρ) (hR : 0 < R)
    (D : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (hDi : Integrable D)
    (hsupp : ∀ x, ρ < ‖x‖ → D x = 0) (hDn : ∫ x, ‖D x‖ ≤ CD * ρ)
    (hmom : ∀ j < m, ∀ L : ContinuousMultilinearMap ℝ (fun _ : Fin j => EuclideanSpace ℝ (Fin 3)) ℝ,
      ∫ x, L (fun _ => x) • D x = 0)
    (π₁ π₂ : EuclideanSpace ℝ (Fin 3) → ℝ) (h1 : ContDiffOn ℝ m π₁ (closedBall 0 ρ))
    (h1b : ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin 3)) ρ,
      ‖iteratedFDerivWithin ℝ m π₁ (closedBall 0 ρ) x‖ ≤ Cπ * R ^ (-(3 : ℝ) - m))
    (h2b : ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin 3)) ρ, |π₂ x| ≤ Cπ * R ^ (-(3 : ℝ)) * η) :
    ‖∫ x, (π₁ x + π₂ x) • D x‖ ≤ CD * ρ * Cπ * R ^ (-(3 : ℝ)) * ((ρ / R) ^ m + η) := by
  sorry

/-- **T5b `generalized_vandermonde_pos`**: for `0 < u₀ < … < u_{n-1}` and `0 < s₀ < … < s_{n-1}` the generalised
Vandermonde determinant `det (u_l ^ s_j)` is strictly positive.
Route: induction on `n` by Descartes' rule of signs / total positivity of `(u, s) ↦ u^s` (Pólya-Szegő, or the
Rolle argument: a nonzero real exponential sum `∑ c_j e^{s_j t}` has at most `n-1` zeros, so the determinant never
vanishes; continuity along the deformation to `s_j = j`, where it is the ordinary Vandermonde `Matrix.det_vandermonde`
`> 0`).  About 150 lines.
Edges: `n = 0`: `det = 1 > 0`; `n = 1`: `u^s > 0`.  Strictness of both orders and positivity `s_j > 0`, `u_l > 0`
are all needed (equal `u`'s give a zero determinant; `rpow` of a nonpositive base is not an exponential). -/
theorem generalized_vandermonde_pos {n : ℕ} (u s : Fin n → ℝ) (hu0 : ∀ l, 0 < u l) (hu : StrictMono u)
    (hs0 : ∀ j, 0 < s j) (hs : StrictMono s) :
    0 < (Matrix.of fun (j l : Fin n) => (u l) ^ (s j)).det := by
  sorry

/-- **T5c `moment_matrix_det_pos`** (existence of `D` in F88, L5352-5372): four (or `n`) non-zero continuous bumps
`ψ_l ≥ 0` supported in pairwise disjoint ordered intervals `(a_l, b_l)`, `0 < a_0`, `b_l ≤ a_{l+1}`, and exponents
`0 < s_0 < … < s_{n-1}`: the moment matrix `M_{jl} = ∫ u^{s_j} ψ_l(u) du` has positive determinant.
Route: multilinearity `det M = ∫…∫ det[u_l^{s_j}] ∏ ψ_l(u_l) du` (`Matrix.det_apply`, `integral_prod`/`Finset.prod`
of integrals, Fubini), the integrand is `> 0` where all `ψ_l(u_l) ≠ 0` because `u_0 < … < u_{n-1}` on the supports
(T5b), and the set where it is non-zero has positive measure by continuity.  About 120 lines.
Edges: `n = 0`: `det = 1`.  A bump that vanishes identically gives a zero column (`hψne` excludes it).  Intervals
must be disjoint and ordered (`hb`); overlapping supports can make the determinant `0`. -/
theorem moment_matrix_det_pos {n : ℕ} (ψ : Fin n → ℝ → ℝ) (a b s : Fin n → ℝ)
    (hψc : ∀ l, Continuous (ψ l)) (hψ0 : ∀ l u, 0 ≤ ψ l u)
    (hψne : ∀ l, ∃ u, ψ l u ≠ 0) (hsupp : ∀ l u, ψ l u ≠ 0 → a l < u ∧ u < b l)
    (ha0 : ∀ l, 0 < a l) (hab : ∀ l, a l < b l) (hb : ∀ l l' : Fin n, l < l' → b l ≤ a l')
    (hs0 : ∀ j, 0 < s j) (hs : StrictMono s) :
    0 < (Matrix.of fun (j l : Fin n) => ∫ u, u ^ (s j) * ψ l u).det := by
  sorry

/-! ## 0.5  Finite lemmas -/

/-- **`row_sum_tail`** (Chernoff for `[0,1]`-valued independent sums, F116/F44 row counts):
`P(∑ X_l ≥ t) ≤ (e m / t)^t` when `∑ E X_l ≤ m` and `t ≥ e m`.
Route: `E e^{λX} ≤ 1 + (e^λ - 1) E X ≤ exp((e^λ-1) E X)` (convexity of `exp` on `[0,1]`, `Real.add_one_le_exp`),
independence (`iIndepFun.mgf_sum`), Markov for `exp(λ S)` with `e^λ = t/m` (valid since `t/m ≥ e > 1`), and
`exp(t - m - t log(t/m)) ≤ (e m/t)^t`.  About 70 lines.
Edges: `t = 0` forces `m = 0` (since `m ≥ ∑ E X ≥ 0`): the bound is `(0/0)^0 = 1`.  `m = 0`, `t > 0`: all `X_l = 0`
a.s., probability `0 = 0^t`.  `n = 0`: the sum is `0 < t` unless `t = 0` (then `1 ≤ 1`).  `t` real, not integer
(`Real.rpow`), `t ≥ e m ≥ 0`.  Hypotheses `h01` pointwise (not a.e.) to avoid measure-zero side conditions. -/
theorem row_sum_tail {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] {n : ℕ}
    (X : Fin n → Ω → ℝ) (hm : ∀ l, Measurable (X l)) (h01 : ∀ l ω, 0 ≤ X l ω ∧ X l ω ≤ 1)
    (hind : iIndepFun X P) {m t : ℝ} (hmean : ∑ l, ∫ ω, X l ω ∂P ≤ m) (ht : Real.exp 1 * m ≤ t) :
    P {ω | t ≤ ∑ l, X l ω} ≤ ENNReal.ofReal ((Real.exp 1 * m / t) ^ t) := by
  sorry

/-- **`colour_decoupling`** (F109 M3, two colours + Jensen): `Φ` convex with `Φ 0 = 0`, `τ` a tuple of `t` labels,
`ξ` supported off `τ`.  With a uniformly random colouring `c : ι → Bool`,
`Φ(∑ ξ_v) ≤ E_c[ 1_{c ≡ true on τ} · Φ(2^{t+1} ∑_{c v = false} ξ_v) ]`.
Route: `E_c[1_A 2^{t+1} ∑_{c v = false} ξ_v] = ∑ ξ_v` because `P(A ∧ c v = false) = 2^{-(t+1)}` for `v ∉ τ`; then
`Φ(2^{-t} ȳ) ≤ 2^{-t} Φ(ȳ)` (convexity, `Φ 0 = 0`) and Jensen for the conditional law given `A` (finite
`ConvexOn.map_sum_le`).  About 60 lines.
Edges: `t = 0` (`τ = ∅`): `A` is everything, plain Jensen with `Y = 2 ∑_{c v=false} ξ_v`.  `ι = ∅`: both sides
`Φ 0 = 0`.  The hypothesis `ξ = 0` on `τ` is necessary (otherwise the identity `E[...] = ∑ ξ` fails).  `Φ` may take
negative values (only convexity and `Φ 0 = 0` are used). -/
theorem colour_decoupling {ι : Type u} [Fintype ι] [DecidableEq ι] (Φ : ℝ → ℝ)
    (hΦ : ConvexOn ℝ Set.univ Φ) (h0 : Φ 0 = 0) (τ : Finset ι) (ξ : ι → ℝ) (hξ : ∀ v ∈ τ, ξ v = 0) :
    Φ (∑ v, ξ v) ≤
      ((Fintype.card (ι → Bool) : ℝ))⁻¹ *
        ∑ c : ι → Bool, if (∀ i ∈ τ, c i = true) then
          Φ (2 ^ (τ.card + 1) * ∑ v ∈ Finset.univ.filter (fun v => c v = false), ξ v) else 0 := by
  sorry

/-- **`bisection_levels`** (F110, window of the bisection): if `v S ≤ p h²/4` and `4 v ≤ h` there is a power of two
in `[1 + S/(p h), h/v]`.
Route: `x = 1 + S/(ph) ≥ 1`, `2x ≤ 2 + h/(2v) ≤ h/v`; every interval `[x, 2x]`, `x ≥ 1`, contains a power of two
(`Nat.find` on `2^m ≥ x`, or `Real.logb`/`Nat.ceil`).  About 25 lines.  (The ledger conditions `s_*² S ≪ p h²`
and `s_*² ≪ h` give `c ≤ 1/4`, `4 v ≤ h` for `N ≥ N_0`; the constants `1/4`, `4` are the choice made here.)
Edges: `S = 0`: `m = 0`.  `p, h, v > 0` are needed (zero denominators excluded).  `4 v ≤ h` cannot be weakened to
`v ≤ h` (for `v = h` the interval is `[1+S/(ph), 1]`). **proved** -/
theorem bisection_levels {S p h v : ℝ} (hp : 0 < p) (hh : 0 < h) (hv : 0 < v) (hS : 0 ≤ S)
    (hvh : 4 * v ≤ h) (hwin : v * S ≤ p * h ^ 2 / 4) :
    ∃ m : ℕ, 1 + S / (p * h) ≤ (2 : ℝ) ^ m ∧ (2 : ℝ) ^ m ≤ h / v := by
  have hx : 1 + S / (p * h) ≤ 1 + h / (4 * v) := by
    have : S / (p * h) ≤ h / (4 * v) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    linarith
  have h2x : 2 * (1 + S / (p * h)) ≤ h / v := by
    have e : h / v = 4 * (h / (4 * v)) := by field_simp
    have h4 : 1 ≤ h / (4 * v) := by rw [le_div_iff₀ (by positivity)]; linarith
    nlinarith
  have hex : ∃ m : ℕ, 1 + S / (p * h) ≤ (2 : ℝ) ^ m := by
    obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (1 + S / (p * h)) (by norm_num : (1 : ℝ) < 2)
    exact ⟨m, hm.le⟩
  classical
  refine ⟨Nat.find hex, Nat.find_spec hex, ?_⟩
  have h1 : (1 : ℝ) ≤ h / v := by rw [le_div_iff₀ hv]; linarith
  rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | h0
  · rw [h0]; simpa using h1
  · have hlt := Nat.find_min hex (Nat.pred_lt h0.ne')
    push_neg at hlt; rw [Nat.pred_eq_sub_one] at hlt
    have : (2 : ℝ) ^ Nat.find hex = 2 * 2 ^ (Nat.find hex - 1) := by
      rw [← pow_succ']; congr 1; omega
    rw [this]; linarith

/-- **`induced_matching_colouring`** (F107 (S2), F97 `greedy_induced_matching`): in a graph of maximal degree `≤ D` a
set `E` of edges can be coloured with `2D(D+1)+1` colours so that two different edges of one colour are vertex
disjoint and no graph edge joins them (induced matching).
Route: greedy colouring of the conflict graph: `e = {i,j}` conflicts with `f` iff `f` has a vertex in
`N[i] ∪ N[j]` (at most `2(D+1)` vertices, each in at most `D` edges), so degree `≤ 2D(D+1) - 1`; choose a colour
different from all earlier conflicting edges (`Finset.exists_not_mem` on `Fin (2D(D+1)+1)`), induction on a list of
`E`.  About 100 lines.
Edges: `D = 0`: `E` must be empty (`E ⊆ G.edgeSet`), one colour.  Diagonal `s(a,a)` is not an edge of a simple graph.
`E ⊆ G.edgeSet` is necessary: for arbitrary pairs the number of edges through a vertex is unbounded. -/
theorem induced_matching_colouring {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (E : Finset (Sym2 V)) (hE : ∀ e ∈ E, e ∈ G.edgeSet) (D : ℕ)
    (hdeg : ∀ v, (G.neighborFinset v).card ≤ D) :
    ∃ col : Sym2 V → Fin (2 * D * (D + 1) + 1), ∀ e ∈ E, ∀ f ∈ E, e ≠ f → col e = col f →
      ∀ x ∈ e, ∀ y ∈ f, x ≠ y ∧ ¬ G.Adj x y := by
  sorry

/-- **`moderate_charge_sum`** (M10 charge): counts `cnt j ≤ C p D/D'_j` at the dyadic levels `D'_j = D/2^j` give
`∑_{j ≤ J} 2 D'_j cnt j ≤ 2 C p D (J+1)` (the factor `2` is absorbed in `C` in the paper).
Route: `2 D'_j cnt_j ≤ 2 D'_j C p (D/D'_j) = 2 C p D`, `Finset.sum_le_card_nsmul`.  About 15 lines.
Edges: `J = 0`: one term.  `D > 0` needed (`D/D'_j` with `D'_j = 0` would be `0` in Lean); `C, p` of any sign
(the inequality is termwise, `2 D'_j > 0`). **proved** -/
theorem moderate_charge_sum (C p D : ℝ) (hD : 0 < D) (J : ℕ) (cnt : ℕ → ℝ)
    (hcnt : ∀ j ≤ J, cnt j ≤ C * p * (D / (D / 2 ^ j))) :
    ∑ j ∈ Finset.range (J + 1), 2 * (D / 2 ^ j) * cnt j ≤ 2 * C * p * D * (J + 1) := by
  have key : ∀ j ∈ Finset.range (J + 1), 2 * (D / 2 ^ j) * cnt j ≤ 2 * C * p * D := by
    intro j hj
    have hj' : j ≤ J := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    have h1 := hcnt j hj'
    have hpos : 0 < 2 * (D / 2 ^ j) := by positivity
    have e : D / (D / 2 ^ j) = 2 ^ j := by field_simp
    rw [e] at h1
    calc 2 * (D / 2 ^ j) * cnt j ≤ 2 * (D / 2 ^ j) * (C * p * 2 ^ j) := mul_le_mul_of_nonneg_left h1 hpos.le
      _ = 2 * C * p * D := by field_simp
  calc _ ≤ ∑ j ∈ Finset.range (J + 1), 2 * C * p * D := Finset.sum_le_sum key
    _ = 2 * C * p * D * (J + 1) := by simp [Finset.sum_const]; ring

/-- **`boundary_probability_le`** (F102, boundary estimate): `v³ w³ min(1, z²/v²) ≤ z² v w³`.
Route: `rcases le_total (z^2) (v^2)` and `min_eq_left/right`, `field_simp`, `nlinarith`.  5 lines.
Edges: `v = 0`: both sides `0` (`z²/0 = 0`).  `w ≥ 0` is necessary (for `w < 0` and `z > v > 0` the inequality
reverses); `v ≥ 0` is necessary (`v < 0`, `z > |v|`, `w > 0` is a counterexample).  `z` of any sign. **proved** -/
theorem boundary_probability_le (v w z : ℝ) (hv : 0 ≤ v) (hw : 0 ≤ w) :
    v ^ 3 * w ^ 3 * min 1 (z ^ 2 / v ^ 2) ≤ z ^ 2 * v * w ^ 3 := by
  rcases hv.eq_or_lt with h | h
  · subst h; simp
  have hw3 : 0 ≤ w ^ 3 := pow_nonneg hw 3
  rcases le_total (z ^ 2) (v ^ 2) with hz | hz
  · have : z ^ 2 / v ^ 2 ≤ 1 := (div_le_one (by positivity)).2 hz
    rw [min_eq_right this]
    have : v ^ 3 * w ^ 3 * (z ^ 2 / v ^ 2) = z ^ 2 * v * w ^ 3 := by field_simp
    linarith
  · have : 1 ≤ z ^ 2 / v ^ 2 := (one_le_div (by positivity)).2 hz
    rw [min_eq_left this]
    have h1 : v ^ 3 ≤ z ^ 2 * v := by nlinarith [pow_pos h 2]
    nlinarith [mul_le_mul_of_nonneg_right h1 hw3]

/-- **`case_inequality_gg`** (F44, exact case `f+g-v ≥ ξ`): with `c = 10722/10000`, `E = 21473/10000`,
`ξ = 30/10000` and `0 ≤ f, g ≤ E`, `0 ≤ v`, `2f - g - 3v ≥ 0`, `f + g - v ≥ ξ`:
`max(2c - f, 0) - g + max(v, f - g - ξ) ≤ E - ξ`.
Route: the left side is convex piecewise linear, so its maximum on the polytope is attained at a vertex; the
ledger `check_isolated_proofs.py` (section `F44`) enumerates the vertices exactly (maximum `2.1414…` against
`E - ξ = 2.1443`, margin `2.9e-3`).  In Lean: `rcases le_total` on the three `max`es and `linarith`/`nlinarith`
(about 8 cases; 40 lines).
Edges: the constraint set is nonempty and bounded; `v = 0`, `g = 0`, `f = 0` boundary points are included.  The margin
`2.9e-3` is the slack.  **proved** (the hypotheses `0 ≤ f`, `g ≤ E`, `0 ≤ v` turn out not to be needed). -/
theorem case_inequality_gg (f g v : ℝ) (hf0 : 0 ≤ f) (hf1 : f ≤ 21473 / 10000) (hg0 : 0 ≤ g)
    (hg1 : g ≤ 21473 / 10000) (hv : 0 ≤ v) (hc1 : 0 ≤ 2 * f - g - 3 * v)
    (hc2 : 30 / 10000 ≤ f + g - v) :
    max (2 * (10722 / 10000) - f) 0 - g + max v (f - g - 30 / 10000) ≤ 21473 / 10000 - 30 / 10000 := by
  rcases le_total (2 * (10722 / 10000) - f) 0 with h1 | h1 <;>
  rcases le_total v (f - g - 30 / 10000) with h2 | h2 <;>
  simp only [max_eq_left, max_eq_right, h1, h2] <;> linarith

/-- **`median_separation`** (F44): if every window `{p | |t_p - x| < D}` has at most `w` (= `ε m`) elements then some
`x` has at least `n/2 - w` points `≤ x - D` and at least `n/2 - w` points `≥ x + D`.
Route: `x` a median value of `t` (`#{t ≤ x} ≥ n/2` and `#{t ≥ x} ≥ n/2`, by sorting `Finset.sort` or the
`Finset.exists_median`-type argument via `Finset.max'` of the lower half); `(x-D, x]` and `[x, x+D)` lie in the
window.  About 60 lines.
Edges: `n = 0`: any `x`, `0 ≥ -w` since `w ≥ 0` follows from `hwin` (a cardinality is `≥ 0`).  `D > 0` is needed
(for `D = 0` the window is empty and the statement `#{t ≤ x}+#{t ≥ x}` double counts: still true, but the
paper's use needs `D > 0`).  Ties in `t` are allowed. -/
theorem median_separation {n : ℕ} (t : Fin n → ℝ) (D w : ℝ) (hD : 0 < D)
    (hwin : ∀ x : ℝ, ((Finset.univ.filter (fun p => |t p - x| < D)).card : ℝ) ≤ w) :
    ∃ x : ℝ, (n : ℝ) / 2 - w ≤ ((Finset.univ.filter (fun p => t p ≤ x - D)).card : ℝ) ∧
      (n : ℝ) / 2 - w ≤ ((Finset.univ.filter (fun p => x + D ≤ t p)).card : ℝ) := by
  sorry

/-- **`sampling_miss_prob`** (F44 existence sampling): each label is selected independently with probability
`π = min 1 (L2/m)`; the probability that a set `S` of at least `c m` labels contains no selected label is
`(1 - π)^{|S|} ≤ exp(-c L2)`.  Stated for the finite quantity `(1-π)^{|S|}` (the product measure identity
`P(no selection in S) = (1-π)^{|S|}` is `Measure.pi_pi` for `bernoulli`, one line once the measure is chosen).
Route: `1 - π ≤ exp(-π)` (`Real.add_one_le_exp`), `|S| π ≥ c m π`; if `π = L2/m` this is `c L2`, if `π = 1` the
left side is `0` (or `1 ≤ exp(-c L2)` when `S = ∅`, because then `c m ≤ 0`).  About 30 lines.
Edges: `S = ∅`: `c ≤ 0` forced by `hS`, so `exp(-c L2) ≥ 1` (needs `L2 ≥ 0`).  `L2 < 0` is excluded (`π` would be
negative).  `L2 ≥ m`: `π = 1`.  `c < 0`: the bound is `≥ 1`, trivial. **proved** -/
theorem sampling_miss_prob (m : ℕ) (hm : 0 < m) (L2 c : ℝ) (hL2 : 0 ≤ L2) (S : Finset ℕ)
    (hS : c * m ≤ S.card) :
    (1 - min 1 (L2 / m)) ^ S.card ≤ Real.exp (-(c * L2)) := by
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  set π := min 1 (L2 / m) with hπ
  have hπ0 : 0 ≤ π := le_min zero_le_one (div_nonneg hL2 hmR.le)
  have hπ1 : π ≤ 1 := min_le_left _ _
  have hk : (1 - π) ^ S.card ≤ Real.exp (-(π * S.card)) := by
    calc (1 - π) ^ S.card ≤ (Real.exp (-π)) ^ S.card := by
          apply pow_le_pow_left₀ (by linarith)
          have := Real.add_one_le_exp (-π); linarith
      _ = Real.exp (-(π * S.card)) := by rw [← Real.exp_nat_mul]; congr 1; ring
  rcases le_total (L2 / m) 1 with h | h
  · rw [hπ, min_eq_right h] at hk ⊢
    refine hk.trans (Real.exp_le_exp.2 ?_)
    have : L2 / m * (c * m) = c * L2 := by field_simp
    nlinarith [mul_le_mul_of_nonneg_left hS (div_nonneg hL2 hmR.le)]
  · rw [hπ, min_eq_left h] at *
    rcases Nat.eq_zero_or_pos S.card with h0 | h0
    · rw [h0]
      have : c * m ≤ 0 := by simpa [h0] using hS
      have hc : c ≤ 0 := by nlinarith
      simp; nlinarith
    · simp [h0.ne']; exact (Real.exp_pos _).le

/-- **`ref_position_difference`** (F104 (K2), exact identity): for `x' = v`, `v' = F` (continuous) and reference
paths `x^s(t) = x s + (t - s) v s + ∫_s^t (t-u) E^s(u) du`:
`x^{s'}(t) - x^s(t) = ∫_s^{s'} (t-u)(F u - E^s u) du + ∫_{s'}^t (t-u)(E^{s'} u - E^s u) du`, for all real `s, s', t`
(oriented interval integrals).
Route: Taylor with integral remainder for `x`, `v` (fundamental theorem of calculus,
`intervalIntegral.integral_eq_sub_of_hasDerivAt`), `(s'-u) + (t-s') = t-u`, `integral_add_adjacent_intervals`,
`integral_sub`.  About 50 lines.
Edges: any order of `s, s', t` (orientation handles `s' < s`); `s = s'`: the first integral vanishes; `V` is a
Banach space so the vector-valued integrals exist; continuity of `F`, `E^s` (needed for interval integrability, not
for the algebra). -/
theorem ref_position_difference {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    (x v F : ℝ → V) (hx : ∀ u, HasDerivAt x (v u) u) (hv : ∀ u, HasDerivAt v (F u) u) (hF : Continuous F)
    (E : ℝ → ℝ → V) (hE : ∀ s, Continuous (E s)) (s s' t : ℝ) :
    (x s' + (t - s') • v s' + ∫ u in s'..t, (t - u) • E s' u) -
        (x s + (t - s) • v s + ∫ u in s..t, (t - u) • E s u) =
      (∫ u in s..s', (t - u) • (F u - E s u)) + ∫ u in s'..t, (t - u) • (E s' u - E s u) := by
  sorry

/-! ### Impulse inequalities of F119 (Part D definitions `radialLog`, `velocityJ`) -/

open RepulsiveChaos in
/-- **`velocityJ_norm_le`**: `‖velocityJ U v‖ = ‖v‖/(U²+‖v‖²) ≤ 1/(2U)`.  Route: `nlinarith [sq_nonneg (‖v‖ - U)]`
after `norm_smul` (`velocityJ U v = (U²+‖v‖²)⁻¹ • v`, `Blocks/ImpulseDefs.lean`).  10 lines.
Edges: `U > 0` needed (for `U = 0`, `v ≠ 0` the left side is `1/‖v‖` unbounded as `‖v‖ → 0`, and `1/(2·0) = 0` in Lean). **proved** -/
theorem velocityJ_norm_le (U : ℝ) (hU : 0 < U) (v : Pos) : ‖velocityJ U v‖ ≤ 1 / (2 * U) := by
  unfold velocityJ
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 (by positivity))]
  set a := ‖v‖
  have ha : 0 ≤ a := norm_nonneg v
  rw [inv_mul_le_iff₀ (by positivity), mul_one_div, le_div_iff₀ (by positivity)]
  nlinarith [sq_nonneg (a - U)]

open RepulsiveChaos in
/-- **`mixed_summand_nonpos`**: `⟨radialLog ε x, velocityJ U v⟩ - (C_G/2) L / U ≤ 0` if `‖radialLog ε x‖ ≤ C_G L`.
Route: `real_inner_le_norm`, `velocityJ_norm_le`, `mul_le_mul`.  10 lines.
Edges: needs `C_G L ≥ 0` only through `‖·‖ ≥ 0` (automatic from `hG`); `U > 0`; `ε` plays no role. **proved** -/
theorem mixed_summand_nonpos (ε U CG L : ℝ) (hU : 0 < U) (x v : Pos)
    (hG : ‖radialLog ε x‖ ≤ CG * L) :
    inner ℝ (radialLog ε x) (velocityJ U v) - (CG / 2) * L / U ≤ 0 := by
  have h1 := real_inner_le_norm (radialLog ε x) (velocityJ U v)
  have h2 := velocityJ_norm_le U hU v
  have h3 : ‖radialLog ε x‖ * ‖velocityJ U v‖ ≤ (CG * L) * (1 / (2 * U)) :=
    mul_le_mul hG h2 (norm_nonneg _) (le_trans (norm_nonneg _) hG)
  have e : (CG * L) * (1 / (2 * U)) = (CG / 2) * L / U := by field_simp
  linarith

open RepulsiveChaos in
/-- **`rlog_transport_lower`** (F119): for `U/2 ≤ ‖v‖ ≤ 2U` and `‖e‖ ≤ d`,
`⟨D radialLog(x)(v+e), velocityJ U v⟩ ≥ (1/5)/(ε+‖x‖) - d · (2(1+log(1+‖x‖/ε))/(ε+‖x‖)) / (2U)`.
Route: linearity of `fderiv`; main term `⟨D r v, v⟩/(U²+‖v‖²) ≥ ‖v‖²/((ε+‖x‖)(U²+‖v‖²)) ≥ (1/5)/(ε+‖x‖)` from
`RepulsiveChaos.radialLog_facts` (Hessian lower bound for all `x`) and monotonicity of `s ↦ s²/(U²+s²)`
(value `1/5` at `s = U/2`); error `|⟨D r e, J v⟩| ≤ ‖D r‖ d /(2U)` with
`‖D r‖ ≤ 2 rlogCoef ε ‖x‖ ≤ 2(1+log(1+‖x‖/ε))/(ε+‖x‖)` (D: `fderiv_rlog_opNorm_le`,
`rlogCoef_mul_add_le` in `Blocks/MixedBounds.lean`, source present, `.olean` not built at the time of writing).
About 60 lines.
Edges: `ε, U > 0`; `x = 0` is covered by `radialLog_facts`; `d` may be `0`; the bound is meaningful only for
`d ≤ U/20`-type regimes, but it is a valid inequality for all `d ≥ 0`.
Audit note (auditor 2, 2026-12-24): TRUE, but NOT via D's `fderiv_rlog_opNorm_le` (`‖Dr‖ ≤ 2 rlogCoef`) which gives `4(1+log)/(ε+‖x‖)`, twice the constant claimed.  The exact norm is `‖Dr(x)‖ = rlogCoef ε ‖x‖` (eigenvalues `c` tangential, `1/(ε+a) ≤ c` radial; from `fderiv_rlog_apply_ne`, `|κ|‖x‖² = c - 1/(ε+a) ≤ c`), so a ~30-line lemma `‖Dr‖ ≤ rlogCoef` is needed, then `rlogCoef_mul_add_le`. -/
theorem rlog_transport_lower (ε U d : ℝ) (hε : 0 < ε) (hU : 0 < U) (hd : 0 ≤ d) (x v e : Pos)
    (hv : U / 2 ≤ ‖v‖ ∧ ‖v‖ ≤ 2 * U) (he : ‖e‖ ≤ d) :
    (1 / 5) / (ε + ‖x‖) -
        d * (2 * (1 + Real.log (1 + ‖x‖ / ε)) / (ε + ‖x‖)) / (2 * U) ≤
      inner ℝ (fderiv ℝ (radialLog ε) x (v + e)) (velocityJ U v) := by
  sorry

end PartF.Level0

/-! ### Name checks (all of these elaborate; run with `lake env lean`) -/
#check @MeasureTheory.lintegral_image_eq_lintegral_abs_det_fderiv_mul
#check @Convex.norm_image_sub_le_of_norm_fderivWithin_le
#check @taylor_mean_remainder_lagrange
#check @ProbabilityTheory.iIndepFun
#check @MeasureTheory.Measure.pi_pi
#check @Matrix.det_vandermonde
#check @ConvexOn.map_sum_le
#check @Real.add_one_le_exp
#check @intervalIntegral.integral_eq_sub_of_hasDerivAt
#check @intervalIntegral.integral_add_adjacent_intervals
#check @intervalIntegral.integral_sub
#check @Finset.sum_le_card_nsmul
#check @RepulsiveChaos.radialLog_facts
#check @RepulsiveChaos.rlog_hessian_ne
#check @RepulsiveChaos.rlogCoef_bounds
#check @RepulsiveChaos.disjoint_tuple_test
