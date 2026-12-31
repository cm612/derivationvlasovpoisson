module

public import ChaosF.Level0.Proofs.MomentCancellation
public import ChaosF.Level0.Proofs.FaaScaling
public import ChaosF.Level0.Proofs.NearIdentity
public import ChaosF.Level0.Proofs.Vandermonde
public import ChaosF.Level0.Proofs.DisjointWitness
public import ChaosF.MathlibImports
public import RepulsiveChaos.Blocks.Impulse
public import RepulsiveChaos.Infra.Product

@[expose] public section

/-!
# Part F, Level0: T2-T5: disjoint witnesses, near-identity push-forward, Faa di Bruno scaling, moment cancellation, generalised Vandermonde, moment matrix

Statements and docstrings VERBATIM from `harness/blueprint/lean/Level0.lean` (library split by topic).
Every theorem of this file is proved, with no `sorry` in the library: the proofs are in
this file or reduce to lemmas of the modules imported above.  6 theorems.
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
          ((∑ a, (Measure.pi (fun _ : Fin N => μ) (W a)).toReal) ^ b / (b.factorial : ℝ)) :=
  ChaosF.Proofs.disjoint_witness_tail_proof μ support W hW hdep b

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
      ∫⁻ x in Ω, g (Φ x) * π x ≤ M * ENNReal.ofReal (((1 - δ) ^ k)⁻¹) * ∫⁻ y, g y :=
  ChaosF.Proofs.near_identity_pushforward_proof hc ho hΦ h0 h1 hD π hM g hg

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
            C * R ^ ((1 : ℝ) - j) * (R + ‖xh - X‖) ^ (-(3 : ℝ)) :=
  ChaosF.Proofs.faa_di_bruno_scaling_proof j hj Cs A c hA hc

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
    ‖∫ x, (π₁ x + π₂ x) • D x‖ ≤ CD * ρ * Cπ * R ^ (-(3 : ℝ)) * ((ρ / R) ^ m + η) :=
  ChaosF.Proofs.moment_cancellation_proof m hρ hR D hDi hsupp hDn hmom π₁ π₂ h1 h1b h2b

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
    0 < (Matrix.of fun (j l : Fin n) => (u l) ^ (s j)).det :=
  ChaosF.Proofs.generalized_vandermonde_pos_proof u s hu0 hu hs0 hs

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
    0 < (Matrix.of fun (j l : Fin n) => ∫ u, u ^ (s j) * ψ l u).det :=
  ChaosF.Proofs.moment_matrix_det_pos_proof ψ a b s hψc hψ0 hψne hsupp ha0 hab hb hs0 hs

end PartF.Level0
