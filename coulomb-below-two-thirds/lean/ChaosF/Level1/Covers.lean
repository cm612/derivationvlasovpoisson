module

public import ChaosF.Level1.Proofs.FarCover
public import ChaosF.Level1.Proofs.NearCover
public import ChaosF.Level1.Proofs.MeanBias
public import ChaosF.Level1.Proofs.RandomSubset
public import ChaosF.Level1.Proofs.TwoVisit
public import ChaosF.MathlibImports
public import ChaosF.Level1.Defs
public import RepulsiveChaos.Blocks.Impulse
public import RepulsiveChaos.Infra.Product
public import RepulsiveChaos.Step.Exterior.Cover
public import RepulsiveChaos.Step.Exterior.Bernstein
public import RepulsiveChaos.Infra.Convex.DeterminantIntegrability
public import RepulsiveChaos.Blocks.MixedBounds

@[expose] public section

/-!
# Part F, Level1: 1.3-1.4: exceptional spatial cover, recipients of impulse from displaced labels

Statements and docstrings VERBATIM from `harness/blueprint/lean/Level1.lean` (library split by topic).
Every theorem of this file is proved, with no `sorry` in the library: the proofs are in
this file or reduce to lemmas of the modules imported above.  8 theorems.
-/

open MeasureTheory ProbabilityTheory Set Metric
open scoped ENNReal

namespace PartF.Level1

open RepulsiveChaos

universe u v

/-! ## 1.3  F71: exceptional spatial cover (L4645-4764) -/

/-- **1.3a `grid_interpolation`** (R2, "polynomial grids with smooth interpolation").  `F` is `Λ`-Lipschitz on `S`, `Γ` is a `δ`-net of `S` and
`‖F γ‖ ≤ B/2` on `Γ`: then `‖F s‖ ≤ B/2 + Λ δ` on `S`, hence `≤ B` once `Λ δ ≤ B/2`.  Route: triangle inequality.  Edges: `S = ∅`; `Γ = ∅` forces `S = ∅`;
`δ = 0` means `S ⊆ Γ`.  INSTANCE: `F` the centred shell field on `[b,b+h] × B(0,CL²)`, `Λ = N^{c₁}` (`|∂_t F| + |∇_x F| ≤ N^{c₁}`), spacing `N^{-c₁}B/2`.  **proved** -/
theorem grid_interpolation {α E : Type*} [PseudoMetricSpace α] [NormedAddCommGroup E] (F : α → E) {Λ : NNReal}
    (S Γ : Set α) (hF : LipschitzOnWith Λ F S) (δ B : ℝ) (hΓS : Γ ⊆ S)
    (hnet : ∀ s ∈ S, ∃ γ ∈ Γ, dist s γ ≤ δ) (hΓ : ∀ γ ∈ Γ, ‖F γ‖ ≤ B / 2) :
    ∀ s ∈ S, ‖F s‖ ≤ B / 2 + Λ * δ := by
  intro s hs
  obtain ⟨γ, hγ, hd⟩ := hnet s hs
  have h1 : ‖F s - F γ‖ ≤ Λ * dist s γ := by
    have := hF.dist_le_mul s hs γ (hΓS hγ)
    rwa [dist_eq_norm] at this
  have h2 : (Λ : ℝ) * dist s γ ≤ Λ * δ := mul_le_mul_of_nonneg_left hd (NNReal.coe_nonneg _)
  calc ‖F s‖ ≤ ‖F γ‖ + ‖F s - F γ‖ := by
        have := norm_add_le (F γ) (F s - F γ); simpa using this
    _ ≤ B / 2 + Λ * δ := by linarith [hΓ γ hγ]

/-- **1.3b `mean_bias_bound`** (R3, L4700-4720): the mean field of the cut-off particle differs from the Coulomb mean field by `O(q + ε²)`.
`Kε` and `Δ` are the cut kernel and the odd remainder `K - Kε` (odd, supported in `B_ε`, `∫ ‖Δ‖ |u| ≤ C_Δ ε²`), `ρ` an `ℓ`-Lipschitz density,
`E x = ∫ (Kε + Δ)(u) ρ(x-u) du`, `|Kε * ρ| ≤ C_K`.  Then `‖E x - (1-q) (Kε * ρ) x‖ ≤ q C_K + C_Δ ε² ℓ`.
Route: `∫ Δ(u) ρ(x) du = 0` by oddness, then `|ρ(x-u) - ρ(x)| ≤ ℓ|u|`.  About 40 lines.
Edges: `ε > 0` (support of `Δ`); `ℓ ≥ 0`; `Δ` integrable is part of `hΔint` (else the Bochner integral is `0`, still consistent); `q` of any sign.  **ABSTRACTED**: the
paper writes `E_t = K * ρ_t` and the particle projection `(1-q) K_ε * ρ_t`. [no risk]
Correction (auditor 2, 2026-12-24): hypothesis `0 ≤ ℓ` added; for `ℓ < 0` (`toNNReal ℓ = 0`) the statement is false (`Kε = Δ = ρ = 0`, `CΔ = 1`, `ℓ = -1`: `0 ≤ -1`), refuted in Lean (`aud3/c1.lean`). -/
theorem mean_bias_bound {ε q CΔ CK ℓ : ℝ} (hε : 0 < ε) (hℓ : 0 ≤ ℓ) (Kε Δ : Pos → Pos) (ρ : Pos → ℝ)
    (hΔint : Integrable (fun u => ‖Δ u‖ * ‖u‖)) (hΔs : ∀ u, ε < ‖u‖ → Δ u = 0) (hΔodd : ∀ u, Δ (-u) = -Δ u)
    (hΔm : ∫ u, ‖Δ u‖ * ‖u‖ ≤ CΔ * ε ^ 2) (hρ : LipschitzWith (Real.toNNReal ℓ) ρ)
    (hKint : ∀ x, Integrable (fun u => ρ (x - u) • Kε u)) (hΔint' : ∀ x, Integrable (fun u => ρ (x - u) • Δ u))
    (hK : ∀ x, ‖∫ u, ρ (x - u) • Kε u‖ ≤ CK) (x : Pos) :
    ‖(∫ u, ρ (x - u) • (Kε u + Δ u)) - (1 - q) • ∫ u, ρ (x - u) • Kε u‖ ≤ |q| * CK + CΔ * ε ^ 2 * ℓ :=
  ChaosF.Proofs.mean_bias_bound_proof hε hℓ Kε Δ ρ hΔint hΔs hΔodd hΔm hρ hKint hΔint' hK x

/-- **1.3c `clipping_bias`** (R4): clipping a random vector `a` at radius `s > 0` (`cl s a = a` if `‖a‖ ≤ s`, else `(s/‖a‖) a`) changes the mean by at most
`E‖a‖²/s` (Chebyshev: `‖a - cl a‖ = (‖a‖ - s)₊ ≤ ‖a‖²/s`).  Needs `‖a‖² ∈ L¹` (else the right side is the junk value `0`).  **proved** (auditor 2, 12 lines).
Edges: `s > 0` (for `s = 0`, `cl = 0`); `μ` any measure.  **ABSTRACTED**: `a = a_ik` with `N E‖a_ik‖² ≤ C_L q h`, so the bias is `C_L q h/t_*`. -/

theorem clipping_bias {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {s : ℝ} (hs : 0 < s) (a : Ω → Pos)
    (ha : Measurable a) (h2 : Integrable (fun ω => ‖a ω‖ ^ 2) μ) :
    ∫ ω, ‖a ω - clipVec s (a ω)‖ ∂μ ≤ (∫ ω, ‖a ω‖ ^ 2 ∂μ) / s := by
  rw [← integral_div]
  refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun ω => norm_nonneg _)
    (h2.div_const s) (Filter.Eventually.of_forall fun ω => ?_)
  show ‖a ω - clipVec s (a ω)‖ ≤ ‖a ω‖ ^ 2 / s
  rw [le_div_iff₀ hs]
  unfold clipVec
  by_cases h : ‖a ω‖ ≤ s
  · rw [if_pos h]; simp
  · rw [if_neg h]
    push_neg at h
    have hn : 0 < ‖a ω‖ := lt_trans hs h
    have : a ω - (s / ‖a ω‖) • a ω = (1 - s / ‖a ω‖) • a ω := by rw [sub_smul, one_smul]
    rw [this, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by rw [sub_nonneg, div_le_one hn]; exact h.le)]
    have : (1 - s / ‖a ω‖) * ‖a ω‖ = ‖a ω‖ - s := by field_simp
    rw [this]
    nlinarith [sq_nonneg (‖a ω‖ - s)]

/-- **1.3d `near_cover_probability`** (F71 (i): near cover, L4645-4700; R1 + Bernstein step + union bound).
ABSTRACTED: the clipped near impulse `a_ik` of the paper is a measurable function `a z z'` of the mark `z` of the receiver and `z'` of the source at
time `b` (straight flights of one step); `Bad Z` is the set of slow receivers (`‖v‖ ≤ L²`) whose centred clipped near row `Σ_{k≠i}(a(Z_i,Z_k) - m(Z_i))`,
`m z = ∫ a z z' dμ`, exceeds `thr`.  Hypotheses (all inputs of the proof): `‖a‖ ≤ 2 t_*` (clip), fast sources contribute `0` (they are treated by the arclength cover, `O_a(p)` further balls),
locality `a z z' ≠ 0 → ‖x - x'‖ ≤ ℓ` for slow receivers (`ℓ = (1+2L²)h`), variance `N ∫‖a z ·‖² ≤ σ2` (`σ2 = C_L q h`), mean `‖m z‖ ≤ mInf ≤ t_*/n`, separation `ρs > 2ℓ`.
If `λ > 0` satisfies `3(√(2 σ2 λ) + 2 t_* λ) + t_* ≤ thr` then
`P(Bad is not covered by fewer than n balls of radius ρs centred at members of Bad) ≤ 6 (6N)^n e^{-nλ}`.
Route: `bad_cover` (Part D, `Step/Exterior/Cover.lean`; the covering is exactly its conclusion); for a fixed separated `n`-tuple `i`, signs `σ_r` and coordinates `e_r` (`6^n` choices) put `Y(z') = (Σ_r σ_r e_r·(a(z_r,z') - m z_r)) e₀`,
condition on the marks of `i` (Fubini over `Fin N = I ⊔ Iᶜ`), at most one `r` has `a(z_r, z') ≠ 0` (separation), so `|Y| ≤ 3 t_*`, `∫‖Y‖² ≤ nσ2/N`, and `fibre_signed_vector` (Part D, `Step/Exterior/Bernstein.lean`) with `t = nλ`
gives `6 e^{-nλ}`; the mutual interaction of the receivers is `0` and their centring costs `(n-1) mInf ≤ t_*`; union over `N^n · 6^n`.  About 200 lines.
INSTANCE: `n = ⌈p⌉`, `thr = L^C t_*`, `σ2 = C_L q h`, `t_*² ≥ N^{c} q h` (the binding row `q h/t_*² ≪ 1`, gap `5.8e-5`), `λ = c L^{C}`, `C ≥ 3`: the bound is `≤ e^{-a p}` for `N ≥ N₀(a, C)`.
Edges: `n ≤ N` is not assumed (if `n > N` no `n`-tuple exists and the probability is `0`); `n ≥ 1`; `σ2 = 0` allowed; `t_* > 0`; `thr` large.  Non-vacuous: `a` supported where `‖x-x'‖ ≤ ℓ`.
Compare the paper: the paper says "contained in `≤ ⌈p⌉` balls"; here `n = ⌈p⌉` and `card < n`, as in `bad_cover`. [R] -/
theorem near_cover_probability {N n : ℕ} (hn : 1 ≤ n) (μ : Measure Phase) [IsProbabilityMeasure μ]
    (a : Phase → Phase → Pos) (ha : Measurable (Function.uncurry a))
    {L ℓ ts σ2 mInf thr ρs lam : ℝ} (hts : 0 < ts) (hclip : ∀ z z', ‖a z z'‖ ≤ 2 * ts)
    (hfast : ∀ z z', L ^ 2 < ‖z'.2‖ → a z z' = 0)
    (hloc : ∀ z z', ‖z.2‖ ≤ L ^ 2 → a z z' ≠ 0 → ‖z.1 - z'.1‖ ≤ ℓ) (hρs : 2 * ℓ < ρs) (hℓ : 0 ≤ ℓ)
    (hvar : ∀ z, ‖z.2‖ ≤ L ^ 2 → (N : ℝ) * ∫ z', ‖a z z'‖ ^ 2 ∂μ ≤ σ2) (hσ2 : 0 ≤ σ2)
    (hmean : ∀ z, ‖z.2‖ ≤ L ^ 2 → ‖∫ z', a z z' ∂μ‖ ≤ mInf) (hmn : n * mInf ≤ ts)
    (hlam : 0 < lam) (hthr : 3 * (Real.sqrt (2 * σ2 * lam) + 2 * ts * lam) + ts ≤ thr) :
    have Bad : (Fin N → Phase) → Finset (Fin N) := fun Z => Finset.univ.filter (fun i =>
      ‖(Z i).2‖ ≤ L ^ 2 ∧ thr < ‖∑ k ∈ Finset.univ.erase i, (a (Z i) (Z k) - ∫ z', a (Z i) z' ∂μ)‖)
    (Measure.pi fun _ : Fin N => μ)
      {Z | ¬ ∃ M ⊆ Bad Z, M.card < n ∧ ∀ k ∈ Bad Z, ∃ b ∈ M, ‖(Z k).1 - (Z b).1‖ ≤ ρs} ≤
        ENNReal.ofReal (6 * (6 * (N : ℝ)) ^ n * Real.exp (-(n * lam))) :=
  ChaosF.Proofs.near_cover_probability_proof hn μ a ha hts hclip hfast hloc hρs hℓ hvar hσ2 hmean hmn hlam hthr

/-- **1.3e `far_cover_probability`** (F71 (ii): far cover, dyadic `y ∈ [h,1]`, `B ≥ a_th`, L4720-4764).  Same mechanism with fixed test points: `Γ` a finite (polynomial) grid of
space-time points with positions `pos γ`; `a γ z'` the shell-field response of a source of mark `z'` at `γ` (slow sources only), centred `m γ = ∫ a γ dμ`; `Bad Z = {γ : thr < ‖Σ_{k} (a γ (Z k) - m γ)‖}`.
Hypotheses: `‖a γ z'‖ ≤ b₀` (`b₀ = C q/y²`), locality `a γ z' ≠ 0 → ‖x' - pos γ‖ ≤ ℓ` (`ℓ = (1+L²) y`), variance `N ∫‖a γ‖² ≤ σ2` (`σ2 = C q/y`),
`ρs > 2ℓ`; if `3(√(2 σ2 λ) + (2/3)·... )` — precisely `3(√(2σ2λ) + 2 b₀ λ) ≤ thr` — then
`P(Bad not covered by fewer than n balls of radius ρs around points of Bad) ≤ 6 (6|Γ|)^n e^{-nλ}`.
Route: as 1.3d, no receiver conditioning (the points are deterministic), maximal separated subfamily argument (the same as `bad_cover`, for points); `|Γ| ≤ N^C`.  About 150 lines.
INSTANCE: the numbers of balls `n = ⌈C_a (p/(N y B²) + p/(N y² B))⌉`; the binding corner is `N h a_th² = N^{5.8e-5}`; volume `n y³ = p q (y²/B² + y/B)`.
Edges: `Γ = ∅` (probability `0`); `n > |Γ|`; fast sources excluded here and counted separately (`≤ C a p/(N y² B)` balls). [R] -/
theorem far_cover_probability {N n : ℕ} (hn : 1 ≤ n) {Γ : Type*} [Fintype Γ] (pos : Γ → Pos)
    (μ : Measure Phase) [IsProbabilityMeasure μ] (a : Γ → Phase → Pos) (ha : ∀ γ, Measurable (a γ))
    {ℓ b₀ σ2 thr ρs lam : ℝ} (hb₀ : 0 < b₀) (hbd : ∀ γ z', ‖a γ z'‖ ≤ b₀)
    (hloc : ∀ γ z', a γ z' ≠ 0 → ‖z'.1 - pos γ‖ ≤ ℓ) (hρs : 2 * ℓ < ρs) (hℓ : 0 ≤ ℓ)
    (hvar : ∀ γ, (N : ℝ) * ∫ z', ‖a γ z'‖ ^ 2 ∂μ ≤ σ2) (hσ2 : 0 ≤ σ2)
    {mInf : ℝ} (hmean : ∀ γ, ‖∫ z', a γ z' ∂μ‖ ≤ mInf) (hmn : n * mInf ≤ b₀)
    (hlam : 0 < lam) (hthr : 3 * (Real.sqrt (2 * σ2 * lam) + 2 * b₀ * lam) ≤ thr) :
    have Bad : (Fin N → Phase) → Finset Γ := fun Z => Finset.univ.filter (fun γ =>
      thr < ‖∑ k : Fin N, (a γ (Z k) - ∫ z', a γ z' ∂μ)‖)
    (Measure.pi fun _ : Fin N => μ)
      {Z | ¬ ∃ M ⊆ Bad Z, M.card < n ∧ ∀ γ ∈ Bad Z, ∃ γ' ∈ M, ‖pos γ - pos γ'‖ ≤ ρs} ≤
        ENNReal.ofReal (6 * (6 * (Fintype.card Γ : ℝ)) ^ n * Real.exp (-(n * lam))) :=
  ChaosF.Proofs.far_cover_probability_proof hn pos μ a ha hb₀ hbd hloc hρs hℓ hvar hσ2 hmean hmn hlam hthr

/-! ## 1.4  F44: recipients of impulse from displaced labels (L2874-3082) -/

/-- **1.4a `random_subset_hits`** (K2 existence sampling here, and W1 of 1.13: probabilistic method).  Finite set `T` of tests ((partner, slab) pairs), each kept independently with
probability `π = min 1 (L2/m)`.  Recipients `r ∈ R` carry two sets `A r, B r ⊆ T` (the two time-separated sets of 1.4 K1) of size `≥ c₂ m`; tests are
partitioned in slabs `slab : T → S`, `λ s ≥ π |slab⁻¹ s|`.  If `2|R| e^{-c₂ L2} + 1/4 + Σ_s 2^{-2eλ_s} < 1`, there is a selection `Sel` which hits both sets of every recipient,
has `|Sel| ≤ 4 π |T|` and fewer than `2eλ_s` tests in each slab `s`.
Route: product of Bernoulli (`PMF.bernoulli`, `Measure.pi`), `(1-π)^{|A|} ≤ e^{-π|A|} ≤ e^{-c₂L2}` (Level 0 `sampling_miss_prob`), Markov for the total (`P(X > 4E) ≤ 1/4`), `row_sum_tail`
(Level 0) with `t = 2eλ_s`, `(e λ/t)^t = 2^{-t}`, union bound, `∃` from positive probability.  About 120 lines.
Edges: `m > 0`; `L2 ≥ 0`; if `L2 ≥ m` then `π = 1` and `Sel = T`; `R = ∅`; `λ_s > 0` (needed: for `λ_s = 0` the strict slab bound `< 0` is impossible); `A r` with `c₂ m > |T|`
is impossible; the hypothesis `hfail` then fails (with `c₂ ≤ 0` the first term is `≥ 2|R| ≥ 1` unless `R = ∅`).  **ABSTRACTED**: `T` is the finite set of tests (the paper's lists have `O_L(m)` elements per
partner pair); INSTANCE: `L2 = L²`, `2|R| e^{-c₂ L²} ≤ 2N^{1-c₂ L} ≤ N^{-A}`.  Used also by 1.13 (W1) with `π = ρ_Q`. [R] -/
theorem random_subset_hits {T R S : Type*} [Fintype T] [DecidableEq T] [Fintype R] [Fintype S] [DecidableEq S] (slab : T → S)
    (A B : R → Finset T) (m c₂ L2 : ℝ) (hm : 0 < m) (hL2 : 0 ≤ L2)
    (hA : ∀ r, c₂ * m ≤ (A r).card) (hB : ∀ r, c₂ * m ≤ (B r).card) (lam : S → ℝ) (hlam0 : ∀ s, 0 < lam s)
    (hlam : ∀ s, min 1 (L2 / m) * ((Finset.univ.filter (fun t => slab t = s)).card : ℝ) ≤ lam s)
    (hfail : 2 * (Fintype.card R : ℝ) * Real.exp (-(c₂ * L2)) + 1 / 4 +
      ∑ s, (1 / 2 : ℝ) ^ (2 * Real.exp 1 * lam s) < 1) :
    ∃ Sel : Finset T, (∀ r, (Sel ∩ A r).Nonempty ∧ (Sel ∩ B r).Nonempty) ∧
      (Sel.card : ℝ) ≤ 4 * min 1 (L2 / m) * (Fintype.card T : ℝ) ∧
      ∀ s, ((Sel.filter (fun t => slab t = s)).card : ℝ) < 2 * Real.exp 1 * lam s :=
  ChaosF.Proofs.random_subset_hits_proof slab A B m c₂ L2 hm hL2 hA hB lam hlam0 hlam hfail

/-- **1.4b `case_inequality_small`** (K3 (ii), exact case `f+g-v < ξ`, L2990-3010): if `0 ≤ f, g, v`, `3v ≤ 2f - g`, `f + g - v < ξ ≤ 1/100` and `r ≥ 2`
then `2 max(f,g) < 2r + 3g + v`.  Route: `f + 4g < 3ξ` from the two constraints, so `f < 3ξ`, `g < 3ξ`; `linarith` after `max_cases`.  10 lines.
Edges: the hypothesis `3v ≤ 2f - g` is not used by the proof (`f + g - v < ξ` and `v ≥ 0` already give `f, g < ξ`); it is kept for fidelity with the paper's case.
The paper's values are `ξ = 0.003`, `r ≥ 2.17`; `r ≥ 2` and `ξ ≤ 1/100` are the weakest used. **proved** -/
theorem case_inequality_small {f g v ξ r : ℝ} (hf : 0 ≤ f) (hg : 0 ≤ g) (hv : 0 ≤ v) (h3 : 3 * v ≤ 2 * f - g)
    (hξ : f + g - v < ξ) (hξ1 : ξ ≤ 1 / 100) (hr : 2 ≤ r) :
    2 * max f g < 2 * r + 3 * g + v := by
  rcases le_total f g with h | h
  · rw [max_eq_right h]; nlinarith
  · rw [max_eq_left h]; nlinarith

/-- **1.4c `two_visit_mean_bound`** (K4, "two-visit mean", L3040-3082, time-dyadic form).  ABSTRACTED: one label with mark law `ν`; `V a ⊆ Ω` the event that its path passes within `y` of the test point `a`
at the test time `t a` (finite set `A` of mesh tests).  Two-time input (Part D `Infra/Product/P3.lean` `two_time_mass_proof`, `I:twotime`): `ν(V a ∩ V b) ≤ K y⁶/|t a - t b|³`.  Counting input: for each `a` and each dyadic window
`[D''/2·2^k, D''/2·2^{k+1})` of time separations, at most `ν₁ · (D''/2·2^k)` tests `b` (`ν₁ = C_L m̄ U/y`).  Then
`Σ_a Σ_{b : |t a - t b| ≥ D''/2} ν(V a ∩ V b) ≤ |A| ν₁ K y⁶ · 16/(3 D''²)`.
Route: dyadic decomposition of the separations, `Σ_k l_k·l_k⁻³ = Σ_k l_k⁻² = (4/D''²)(4/3)`.  About 60 lines.  INSTANCE: `|A| = C_L m̄ H U/y`, multiply by `N` labels: `C_L N m̄² H U² y⁴/D''²`.
Edges: `D'' > 0`; `t a = t b` pairs are excluded by the separation filter; `ν₁ ≥ 0`; `K ≥ 0`; `y > 0`; `A = ∅`.  Non-vacuous: `|A| = 1`. [no risk] -/
theorem two_visit_mean_bound {Ω A : Type*} [MeasurableSpace Ω] (ν : Measure Ω) [IsProbabilityMeasure ν] [Fintype A]
    (t : A → ℝ) (V : A → Set Ω) {y K D2 ν₁ : ℝ} (hy : 0 < y) (hD2 : 0 < D2) (hK : 0 ≤ K) (hν₁ : 0 ≤ ν₁)
    (hpair : ∀ a b, t a ≠ t b → ν (V a ∩ V b) ≤ ENNReal.ofReal (K * y ^ 6 / |t a - t b| ^ 3))
    (hcount : ∀ a, ∀ k : ℕ, ((Finset.univ.filter (fun b => D2 / 2 * 2 ^ k ≤ |t a - t b| ∧
        |t a - t b| < D2 / 2 * 2 ^ (k + 1))).card : ℝ) ≤ ν₁ * (D2 / 2 * 2 ^ k)) :
    ∑ a, ∑ b ∈ Finset.univ.filter (fun b => D2 / 2 ≤ |t a - t b|), ν (V a ∩ V b) ≤
      ENNReal.ofReal ((Fintype.card A : ℝ) * ν₁ * K * y ^ 6 * (16 / (3 * D2 ^ 2))) :=
  ChaosF.Proofs.two_visit_mean_bound_proof ν t V hy hD2 hK hν₁ hpair hcount

end PartF.Level1
