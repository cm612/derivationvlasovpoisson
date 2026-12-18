module

public import CoulombCutoff.Long.S6Visits.SumProb
public import CoulombCutoff.Long.S6Visits.UnionAux
public import CoulombCutoff.Long.S6Visits.Flux
public import CoulombCutoff.Long.S4Pair.Assembly
public import CoulombCutoff.Long.S5Paths.ProofPaths
public import CoulombCutoff.Long.S6Visits.UstatAux
public import CoulombCutoff.Long.S6Visits.CylinderRowAux

/-!
# Concentration of the pair counts (rev3 §6.1)

Realises the last two paragraphs of the proof of Theorem 3 before the grid (rev3 L2113-2126; node
B.6.5, R3.6.5): the number of pairs `i < j` satisfying a cylinder test concentrates around
`binom(N,2) m_j` with error `C_A (N √(p m_j) + p²)` outside probability `e^{-A p}` (by `eq:glz` for the
centred kernel, Schur's test and Bernstein), and, after the transfer `eq:transfer` and summation
over the subintervals by Cauchy-Schwarz, the error after division by `N² ε²` is
`≲_D √(p/H)/(Nε) + p²/(H N² ε²) = d_* + p d_*² ≲ d_*`.

Lean form:
* `pair_count_exponents`: the exact identities `√(p/H)/(Nε) = d_*` and `p²/(H N² ε²) = p d_*²`;
* `pair_count_concentration`: for every `A ≥ 1`, test start `t ∈ [0, T]` and length `l ∈ [0, H]`, and
  `σ = ±1`, under `μ_t^{⊗N}` (`μ_t = g_t dz`, the reference measure; the independent configuration at
  the start, B.2.8) the exceptional set has outer measure `≤ e^{-A p}`;
* `pair_count_sum`: along the true flow, outside an `initialLaw`-set of outer measure `≤ C N^{-D}`,
  `|∑_k (#tests_k - binom(N,2) m_k)| ≤ C N² ε² d_*` (the sum over the partition of `I`),
  for the upper and lower tests.

* `extra_count_concentration` (G40, "for each indicator", L2113-2121): the same bound for the
  endpoint tests `|y| ≤ ε` and the slow tests `|y| ≤ C₃ ε`, `|u| < C₁ η` of the upper bound in
  `cylinder_tests` (their row probabilities are `O(ε³) ≤ O(ε²)`, so the `eq:glz`/Schur/Bernstein
  argument is the same);
* `extra_count_sum` (G40): along the true flow, outside an `initialLaw`-set of outer measure
  `≤ C N^{-D}`, the endpoint counts at `a` and at `b` and the sum over the partition of the slow
  counts are within `C N² ε² d_*` of `binom(N,2) m`.

Reading of the constants: `C_A` depends on `A` and `C₁, C₂` only through the data; in
`pair_count_sum`, `C` depends on `D`, `C₁, C₂, h₀` and the data, and is chosen before the
solution (the paper's `≲_D`). All for `N ≥ 2` (D6) and with outer measure (D3); `binom(N,2)` is
`N (N - 1)/2` in `ℝ`.

Proof status: `pair_count_exponents` is proved. `pair_count_concentration` and
`extra_count_concentration` are proved from the abstract U-statistic bound `pair_ustat_concentration`
and the cylinder row bound `cylinder_row_le` (the endpoint/slow row bounds are proved in
`SumProb.lean`); these two are proved in `UstatAux.lean` (`ustat_concentration`: Hoeffding
decomposition, `bernstein_signed`, `glz_tail`) and `CylinderRowAux.lean` (`cylinder_row_core`:
Harnack average over unit balls, volume of cylinder ∩ unit ball). `pair_count_sum` is proved from `pair_count_sum_union` (transfer, union bound, likelihood) and
`collisionRate_le_flux` by Cauchy-Schwarz and the exponent identities; `extra_count_sum` from
`extra_count_sum_union` likewise. `pair_count_sum_union` and `extra_count_sum_union` are proved in
this file from `visitUnion_core` (`UnionAux.lean`: `long_deduction`, `transfer_g`, union bound and the
numerics `K e^{-p} ≲ N^{-D}`), applied to `log_correction_of_pieces` and `paths_of_section5` as the
hypotheses (Propositions 5, 6) of `long_deduction`, so they depend on the leaves of those; and
`collisionRate_le_flux` from `flux_free_lintegral_lt_top` (and the uniform bounds of
`vp_bounds_long`, `weight_bound`).

Main declarations: `pair_count_exponents`, `pair_count_concentration`, `pair_count_sum`,
`extra_count_concentration`, `extra_count_sum`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory

/-- The identities `√(p/H)/(N ε) = d_*` and `p²/(H N² ε²) = p d_*²` (rev3 L2124-2126, R3.6.5; B.6.5),
from `d_*³ = p η/(N² ε³)` and `H = d_* ε/η`, for `N ≥ 1` (all scales are positive powers of `N`). -/
theorem pair_count_exponents (β κ : ℝ) {N : ℕ} (hN : 1 ≤ N) :
    Real.sqrt (pLong β κ N / visitStep β κ N) / (N * cutoffScale β N) = dStar β κ N ∧
    pLong β κ N ^ 2 / (visitStep β κ N * (N : ℝ) ^ 2 * cutoffScale β N ^ 2) =
      pLong β κ N * dStar β κ N ^ 2 := by
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  have hε : 0 < cutoffScale β N := Real.rpow_pos_of_pos hn _
  have hη : 0 < etaScale β N := Real.rpow_pos_of_pos (mul_pos hn hε) _
  have hp : 0 < pLong β κ N := Real.rpow_pos_of_pos (Real.rpow_pos_of_pos hn _) _
  have hx : 0 < pLong β κ N * etaScale β N / ((N : ℝ) ^ 2 * cutoffScale β N ^ 3) := by positivity
  have hd : 0 < dStar β κ N := Real.rpow_pos_of_pos hx _
  have hd3 : dStar β κ N ^ 3 = pLong β κ N * etaScale β N / ((N : ℝ) ^ 2 * cutoffScale β N ^ 3) := by
    unfold dStar
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le]; norm_num
  have hpe : pLong β κ N * etaScale β N = dStar β κ N ^ 3 * ((N : ℝ) ^ 2 * cutoffScale β N ^ 3) := by
    rw [hd3]; field_simp
  have hH : visitStep β κ N = dStar β κ N * cutoffScale β N / etaScale β N := rfl
  constructor
  · have : pLong β κ N / visitStep β κ N = (dStar β κ N * N * cutoffScale β N) ^ 2 := by
      rw [hH]; field_simp; nlinarith [hpe]
    rw [this, Real.sqrt_sq (by positivity)]
    field_simp
  · rw [hH]; field_simp; nlinarith [hpe]

/-- The cylinder test is symmetric under `z ↔ z'` (auxiliary; B.6.5). -/
theorem cylinderTest_symm (σ C₁ C₂ H η ε l : ℝ) (z z' : Phase) :
    cylinderTest σ C₁ C₂ H η ε l z z' ↔ cylinderTest σ C₁ C₂ H η ε l z' z := by
  have h1 : ‖z'.2 - z.2‖ = ‖z.2 - z'.2‖ := norm_sub_rev _ _
  have hs : cylS z' z = cylS z z' := by
    unfold cylS
    rw [h1, ← neg_sub z.1 z'.1, ← neg_sub z.2 z'.2, inner_neg_neg]
  have hb : cylB C₂ H η ε (z'.2 - z.2) = cylB C₂ H η ε (z.2 - z'.2) := by
    unfold cylB; rw [h1]
  have hn : ‖(z'.1 - z.1) + cylS z' z • (z'.2 - z.2)‖ = ‖(z.1 - z'.1) + cylS z z' • (z.2 - z'.2)‖ := by
    rw [hs, ← neg_sub z.1 z'.1, ← neg_sub z.2 z'.2, smul_neg, ← neg_add, norm_neg]
  unfold cylinderTest
  rw [h1, hn, hs, hb]

/-- Measurability of the cylinder test (auxiliary; B.6.5). -/
theorem cylinderTest_measurableSet (σ C₁ C₂ H η ε l : ℝ) :
    MeasurableSet {p : Phase × Phase | cylinderTest σ C₁ C₂ H η ε l p.1 p.2} := by
  unfold cylinderTest cylS cylB
  have hu : Measurable (fun p : Phase × Phase => ‖p.1.2 - p.2.2‖) := by fun_prop
  have hs : Measurable (fun p : Phase × Phase =>
      -inner ℝ (p.1.1 - p.2.1) (p.1.2 - p.2.2) / ‖p.1.2 - p.2.2‖ ^ 2) := by fun_prop
  have hb : Measurable (fun p : Phase × Phase =>
      C₂ * (H * η + ε * η / ‖p.1.2 - p.2.2‖) / ‖p.1.2 - p.2.2‖) := by fun_prop
  have hA : MeasurableSet {p : Phase × Phase | C₁ * η ≤ ‖p.1.2 - p.2.2‖} :=
    measurableSet_le measurable_const hu
  have hB : MeasurableSet {p : Phase × Phase | ‖p.1.1 - p.2.1 + (-inner ℝ (p.1.1 - p.2.1)
      (p.1.2 - p.2.2) / ‖p.1.2 - p.2.2‖ ^ 2) • (p.1.2 - p.2.2)‖ ≤ ε + σ * (C₂ * H * η)} :=
    measurableSet_le (by fun_prop) measurable_const
  have hC : MeasurableSet {p : Phase × Phase | -(σ * (C₂ * (H * η + ε * η / ‖p.1.2 - p.2.2‖) /
      ‖p.1.2 - p.2.2‖)) ≤ -inner ℝ (p.1.1 - p.2.1) (p.1.2 - p.2.2) / ‖p.1.2 - p.2.2‖ ^ 2} :=
    measurableSet_le (hb.const_mul σ).neg hs
  have hD : MeasurableSet {p : Phase × Phase | -inner ℝ (p.1.1 - p.2.1) (p.1.2 - p.2.2) /
      ‖p.1.2 - p.2.2‖ ^ 2 ≤ l + σ * (C₂ * (H * η + ε * η / ‖p.1.2 - p.2.2‖) /
      ‖p.1.2 - p.2.2‖)} :=
    measurableSet_le hs (measurable_const.add (hb.const_mul σ))
  exact hA.inter (hB.inter (hC.inter hD))
/-- The endpoint test is symmetric (auxiliary; B.6.5). -/
theorem endpointTest_symm (ε : ℝ) (z z' : Phase) :
    endpointTest ε z z' ↔ endpointTest ε z' z := by
  unfold endpointTest; rw [norm_sub_rev]

/-- The slow test is symmetric (auxiliary; B.6.5). -/
theorem slowTest_symm (C₁ C₃ η ε : ℝ) (z z' : Phase) :
    slowTest C₁ C₃ η ε z z' ↔ slowTest C₁ C₃ η ε z' z := by
  unfold slowTest; rw [norm_sub_rev z.1, norm_sub_rev z.2]

/-- **U-statistic concentration of a pair count** (rev3 L2113-2121, R3.6.5; B.6.5; leaf of
`pair_count_concentration` and `extra_count_concentration`): for a symmetric measurable two-point
test `P` with row probabilities `sup_z μ{z' : P z z'} ≤ ρ`, `N ρ ≤ R`, `1 ≤ p ≤ N`, `m = (μ⊗μ)(P)`,
outside a `μ^{⊗N}`-outer-measure `≤ e^{-A p}`,
`|#{i < j : P(Z_i, Z_j)} - binom(N,2) m| ≤ C_{A,R} (N √(p m) + p²)`.

Informal proof (the paper's): write `1_P = m + (h(z) + h(z')) + H(z, z')` with `h = ∫ 1_P(z, ·) dμ - m`
and `H` the doubly centred kernel. The linear part `N ∑_i h(Z_i)` is a sum of independent centred
variables with `|h| ≤ ρ`, variance `≤ ρ m` (`∫ (∫ 1_P(z,z')dμ(z'))² dμ ≤ ρ m`): Bernstein
(`bernstein_signed`) with `N ρ ≤ R` gives `≤ C_A (N √(p m) + p ρ N)`, and `p ρ N ≤ R p ≤ R p²`.
The degenerate part is handled by undecoupling (`Undecouple`) and the decoupled GLZ moment bound
`glz_decoupled_moment` with `q = p`: the four norms are `‖H‖_{L²} ≲ √m`, row norm `≲ √ρ`,
operator norm `≲ ρ` (Schur's test, `eLpNorm_integral_operator_le_of_schur`) and sup norm `≲ 1`,
giving `N (√(p m) + p ρ + p^{3/2} √(ρ/N) + p²/N) ≲ N √(p m) + R p + p^{3/2} √R + p²`; Markov at
`q = A p` and `e^{-Ap}` calibration. All terms are `≤ C (N √(p m) + p²)` since `p ≥ 1`.
Proof: `ustat_concentration` (`UstatAux.lean`; Markov at `q = (A + 2) p`). -/
theorem pair_ustat_concentration (A R : ℝ) (hA : 1 ≤ A) (hR : 0 ≤ R) : ∃ C : ℝ,
    ∀ (μ : Measure Phase) [IsProbabilityMeasure μ] (P : Phase → Phase → Prop),
    MeasurableSet {p : Phase × Phase | P p.1 p.2} → (∀ z z', P z z' ↔ P z' z) →
    ∀ ρ : ℝ, 0 ≤ ρ → (∀ z, μ {z' | P z z'} ≤ ENNReal.ofReal ρ) →
    ∀ N : ℕ, 2 ≤ N → ∀ p : ℝ, 1 ≤ p → p ≤ N → (N : ℝ) * ρ ≤ R →
      Measure.pi (fun _ : Fin N => μ)
          {Z | C * (N * Real.sqrt (p * pairProb μ P) + p ^ 2) <
            |(pairTestCount P Z : ℝ) - (N : ℝ) * (N - 1) / 2 * pairProb μ P|} ≤
        ENNReal.ofReal (Real.exp (-(A * p))) :=
  ustat_concentration A R hA hR

/-- **Row bound for the cylinder tests** (rev3 L2113-2114, R3.6.5; B.6.5): "the row probabilities
are `O(ε²)` by the same line integral bound, integrating along the entire cylinder":
`sup_z μ_t{z' : cylinderTest σ C₁ C₂ H η ε l z z'} ≤ C ε²` for `t ∈ [0, T]`, `l ∈ [0, H]`.

Informal proof: for fixed `z = (x, v)` and `v'` with `|u| ≥ C₁ η` the admissible `x'` lie in a solid
cylinder of radius `ε + σ C₂ H η ≤ (1 + C₂) ε` (as `H η = d_* ε ≤ ε`) around a line; since
`g_t(·, v') ≤ C W_t(·, v')` and, by `|∇W| ≤ C W` (Harnack on unit balls), the integral of `W_t(·, v')`
over a cylinder of radius `r ≤ 1` is `≤ C r² ∫ W_t(x, v') dx` (average over parallel translates, as in
`eq:flux`) independently of its length; integrate in `v'`: `∫ ∫ W_t dx dv' = 1`. Uses
`weight_bound`, `visitRef_bounds` and `visit_parameters` (`d_* ≤ 1`). Proof: `cylinder_row_core`
(`CylinderRowAux.lean`). -/
theorem cylinder_row_le :
    ∀ ω T β c κ : ℝ, ∀ W : Phase → ℝ, ∀ n : ℝ, ∀ fin : Phase → ℝ, ∀ ϕ : Phase → ℝ, ∀ Cg : ℝ,
    LongData ω T β c κ W n fin ϕ Cg → ∀ C₁ C₂ : ℝ, 0 < C₁ → 0 < C₂ → ∃ C : ℝ, 0 ≤ C ∧
    ∀ f : ℝ → Phase → ℝ, ∀ φ : ℝ → ℝ → Phase → Phase, LongSolution ω T β c fin f φ →
    ∀ N : ℕ, 2 ≤ N → ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ l ∈ Set.Icc (0 : ℝ) (visitStep β κ N),
    ∀ σ ∈ ({1, -1} : Set ℝ), ∀ z : Phase,
      vlasovMeasure (referenceDensity ϕ Cg W fin φ N) t
          {z' | cylinderTest σ C₁ C₂ (visitStep β κ N) (etaScale β N) (cutoffScale β N) l z z'} ≤
        ENNReal.ofReal (C * cutoffScale β N ^ 2) :=
  cylinder_row_core

/-- **Concentration of one test** (rev3 L2113-2121, R3.6.5; B.6.5): for a cylinder test at a
deterministic time `t ∈ [0, T]` (length `l ∈ [0, H]`) and `A ≥ 1`, outside a set of `μ_t^{⊗N}`-outer
measure `≤ e^{-A p}`, the pair count differs from `binom(N,2) m` by at most
`C_A (N √(p m) + p²)`, `m = pairProb μ_t test`. -/
theorem pair_count_concentration :
    ∀ ω T β c κ : ℝ, ∀ W : Phase → ℝ, ∀ n : ℝ, ∀ fin : Phase → ℝ, ∀ ϕ : Phase → ℝ, ∀ Cg : ℝ,
    LongData ω T β c κ W n fin ϕ Cg → ∀ C₁ C₂ : ℝ, 0 < C₁ → 0 < C₂ → ∀ A : ℝ, 1 ≤ A → ∃ C : ℝ,
    ∀ f : ℝ → Phase → ℝ, ∀ φ : ℝ → ℝ → Phase → Phase, LongSolution ω T β c fin f φ →
    ∀ N : ℕ, 2 ≤ N → ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ l ∈ Set.Icc (0 : ℝ) (visitStep β κ N),
    ∀ σ ∈ ({1, -1} : Set ℝ),
      Measure.pi (fun _ : Fin N => vlasovMeasure (referenceDensity ϕ Cg W fin φ N) t)
          {Z | C * (N * Real.sqrt (pLong β κ N *
                pairProb (vlasovMeasure (referenceDensity ϕ Cg W fin φ N) t)
                  (cylinderTest σ C₁ C₂ (visitStep β κ N) (etaScale β N) (cutoffScale β N) l)) +
              pLong β κ N ^ 2) <
            |(pairTestCount (cylinderTest σ C₁ C₂ (visitStep β κ N) (etaScale β N)
                (cutoffScale β N) l) Z : ℝ) -
              (N : ℝ) * (N - 1) / 2 *
                pairProb (vlasovMeasure (referenceDensity ϕ Cg W fin φ N) t)
                  (cylinderTest σ C₁ C₂ (visitStep β κ N) (etaScale β N) (cutoffScale β N) l)|} ≤
        ENNReal.ofReal (Real.exp (-(A * pLong β κ N))) := by
  intro ω T β c κ W n fin ϕ Cg hD C₁ C₂ hC₁ hC₂ A hA
  obtain ⟨Crow, hCrow, hrow⟩ := cylinder_row_le ω T β c κ W n fin ϕ Cg hD C₁ C₂ hC₁ hC₂
  obtain ⟨K, hK, hb⟩ := visitRef_bounds ω T β c κ W n fin ϕ Cg hD
  obtain ⟨C, hC⟩ := pair_ustat_concentration A Crow hA hCrow
  refine ⟨C, fun f φ hsol N hN t ht l hl σ hσ => ?_⟩
  haveI := (hb f φ hsol N hN t ht).1
  have hN1 : 1 ≤ N := by omega
  have hpb := visitPar_p_bounds hD.beta_mem hD.kappa_mem hN1
  have hNε := visitPar_N_eps_sq_le hD.beta_mem.1 hN1
  refine hC _ _ (cylinderTest_measurableSet _ _ _ _ _ _ _) (fun z z' => cylinderTest_symm _ _ _ _ _ _ _ z z')
    (Crow * cutoffScale β N ^ 2) (by positivity) (fun z => hrow f φ hsol N hN t ht l hl σ hσ z) N hN _
    hpb.1 hpb.2 ?_
  calc (N : ℝ) * (Crow * cutoffScale β N ^ 2) = Crow * ((N : ℝ) * cutoffScale β N ^ 2) := by ring
    _ ≤ Crow * 1 := by gcongr
    _ = Crow := mul_one _

/-- Cauchy-Schwarz for `∑ √m_k` (auxiliary; B.6.5). -/
theorem visitSum_cauchy (m : ℕ → ℝ) (K : ℕ) (hm : ∀ k, 0 ≤ m k) :
    ∑ k ∈ Finset.range K, Real.sqrt (m k) ≤ Real.sqrt (K * ∑ k ∈ Finset.range K, m k) := by
  apply Real.le_sqrt_of_sq_le
  have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range K) (fun _ => (1 : ℝ)) (fun k => Real.sqrt (m k))
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at h
  refine h.trans (le_of_eq ?_)
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  exact Real.sq_sqrt (hm k)

/-- The arithmetic of rev3 L2124-2126 (B.6.5): from `|x_k| ≤ C_b (N √(p m_k) + p²)`, `∑ m_k ≤ M ε²`,
`K ≤ L_c/H`, the identities `√(p/H)/(Nε) = d_*`, `p²/(H N² ε²) = p d_*²` and `p d_* ≤ 1`:
`|∑ x_k| ≤ C_b (√(L_c M) + L_c) N² ε² d_*`. -/
theorem visitSum_arith_core {p H Nr e d Cb M Lc : ℝ} (hp : 0 < p) (hH : 0 < H) (hN : 0 < Nr)
    (he : 0 < e) (hd : 0 < d) (h1 : Real.sqrt (p / H) / (Nr * e) = d)
    (h2 : p ^ 2 / (H * Nr ^ 2 * e ^ 2) = p * d ^ 2) (hpd : p * d ≤ 1) (hCb : 0 ≤ Cb)
    (hM : 0 ≤ M) (hLc : 0 ≤ Lc) (x m : ℕ → ℝ) (K : ℕ) (hm : ∀ k, 0 ≤ m k)
    (hx : ∀ k < K, |x k| ≤ Cb * (Nr * Real.sqrt (p * m k) + p ^ 2))
    (hsum : ∑ k ∈ Finset.range K, m k ≤ M * e ^ 2) (hK : (K : ℝ) ≤ Lc / H) :
    |∑ k ∈ Finset.range K, x k| ≤ Cb * (Real.sqrt (Lc * M) + Lc) * (Nr ^ 2 * e ^ 2 * d) := by
  have hK0 : (0 : ℝ) ≤ K := by positivity
  have e1 : Real.sqrt (p / H) = d * (Nr * e) := by
    rw [← h1]; field_simp
  have e2 : p ^ 2 / H = p * d ^ 2 * (Nr ^ 2 * e ^ 2) := by
    rw [← h2]; field_simp
  -- step 1
  have s1 : |∑ k ∈ Finset.range K, x k| ≤
      Cb * (Nr * Real.sqrt p * ∑ k ∈ Finset.range K, Real.sqrt (m k) + K * p ^ 2) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ k ∈ Finset.range K, |x k|
        ≤ ∑ k ∈ Finset.range K, Cb * (Nr * Real.sqrt p * Real.sqrt (m k) + p ^ 2) := by
          refine Finset.sum_le_sum fun k hk => ?_
          have := hx k (Finset.mem_range.mp hk)
          rw [Real.sqrt_mul hp.le] at this
          calc |x k| ≤ _ := this
            _ = _ := by ring
      _ = _ := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
          simp [Finset.sum_const]
  have s2 : ∑ k ∈ Finset.range K, Real.sqrt (m k) ≤ Real.sqrt (Lc / H * (M * e ^ 2)) := by
    refine (visitSum_cauchy m K hm).trans (Real.sqrt_le_sqrt ?_)
    exact mul_le_mul hK hsum (Finset.sum_nonneg fun k _ => hm k) (by positivity)
  have s3 : Real.sqrt (Lc / H * (M * e ^ 2)) = Real.sqrt (Lc * M) * e * Real.sqrt (1 / H) := by
    have : Lc / H * (M * e ^ 2) = (Lc * M) * e ^ 2 * (1 / H) := by ring
    rw [this, Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
      Real.sqrt_sq he.le]
  have s4 : Real.sqrt p * Real.sqrt (1 / H) = d * (Nr * e) := by
    rw [← Real.sqrt_mul hp.le, ← e1]; congr 1; ring
  have t1 : Nr * Real.sqrt p * ∑ k ∈ Finset.range K, Real.sqrt (m k) ≤
      Real.sqrt (Lc * M) * (Nr ^ 2 * e ^ 2 * d) := by
    calc _ ≤ Nr * Real.sqrt p * Real.sqrt (Lc / H * (M * e ^ 2)) := by gcongr
      _ = Real.sqrt (Lc * M) * Nr * e * (Real.sqrt p * Real.sqrt (1 / H)) := by rw [s3]; ring
      _ = _ := by rw [s4]; ring
  have t2 : (K : ℝ) * p ^ 2 ≤ Lc * (Nr ^ 2 * e ^ 2 * d) := by
    calc (K : ℝ) * p ^ 2 ≤ Lc / H * p ^ 2 := by gcongr
      _ = Lc * (p ^ 2 / H) := by ring
      _ = Lc * (p * d * d * (Nr ^ 2 * e ^ 2)) := by rw [e2]; ring
      _ ≤ Lc * (1 * d * (Nr ^ 2 * e ^ 2)) := by gcongr
      _ = _ := by ring
  calc _ ≤ _ := s1
    _ ≤ Cb * (Real.sqrt (Lc * M) * (Nr ^ 2 * e ^ 2 * d) + Lc * (Nr ^ 2 * e ^ 2 * d)) := by
        gcongr
    _ = _ := by ring
/-- The arithmetic for the endpoint tests (rev3 L2124-2126, B.6.5): `|x| ≤ C_b (N √(p m) + p²)`,
`0 ≤ m ≤ C_e ε³`, `H ≤ 1`, `ε ≤ 1` give `|x| ≤ C_b (√C_e + 1) N² ε² d_*`. -/
theorem visitSum_end_arith {p H Nr e d Cb Ce m x : ℝ} (hp : 0 < p) (hH : 0 < H) (hH1 : H ≤ 1)
    (hN : 0 < Nr) (he : 0 < e) (he1 : e ≤ 1) (hd : 0 < d)
    (h1 : Real.sqrt (p / H) / (Nr * e) = d) (h2 : p ^ 2 / (H * Nr ^ 2 * e ^ 2) = p * d ^ 2)
    (hpd : p * d ≤ 1) (hCb : 0 ≤ Cb) (hCe : 0 ≤ Ce) (hm0 : 0 ≤ m) (hm : m ≤ Ce * e ^ 3)
    (hx : |x| ≤ Cb * (Nr * Real.sqrt (p * m) + p ^ 2)) :
    |x| ≤ Cb * (Real.sqrt Ce + 1) * (Nr ^ 2 * e ^ 2 * d) := by
  have e1 : Real.sqrt (p / H) = d * (Nr * e) := by rw [← h1]; field_simp
  have e2 : p ^ 2 = p * d ^ 2 * (H * Nr ^ 2 * e ^ 2) := by
    rw [← h2]; field_simp
  have sp : Real.sqrt p ≤ d * (Nr * e) := by
    rw [← e1]
    apply Real.sqrt_le_sqrt
    rw [le_div_iff₀ hH]; nlinarith
  have se : Real.sqrt (e ^ 3) ≤ e := by
    rw [Real.sqrt_le_left he.le]; nlinarith [pow_pos he 2]
  have t1 : Real.sqrt (p * m) ≤ d * (Nr * e) * Real.sqrt Ce * e := by
    calc Real.sqrt (p * m) ≤ Real.sqrt (p * (Ce * e ^ 3)) := Real.sqrt_le_sqrt (by gcongr)
      _ = Real.sqrt p * Real.sqrt Ce * Real.sqrt (e ^ 3) := by
          rw [Real.sqrt_mul hp.le, Real.sqrt_mul hCe]; ring
      _ ≤ d * (Nr * e) * Real.sqrt Ce * e := by gcongr
  have t2 : p ^ 2 ≤ Nr ^ 2 * e ^ 2 * d := by
    rw [e2]
    calc p * d ^ 2 * (H * Nr ^ 2 * e ^ 2) = (p * d) * d * (H * (Nr ^ 2 * e ^ 2)) := by ring
      _ ≤ 1 * d * (1 * (Nr ^ 2 * e ^ 2)) := by gcongr
      _ = _ := by ring
  refine hx.trans ?_
  calc Cb * (Nr * Real.sqrt (p * m) + p ^ 2)
      ≤ Cb * (Nr * (d * (Nr * e) * Real.sqrt Ce * e) + Nr ^ 2 * e ^ 2 * d) := by gcongr
    _ = _ := by ring

/-- **Leaf 1 of `pair_count_sum`: union bound along the flow** (rev3 L2113-2126, R3.6.5; B.6.5):
there are `C_b` and `C_p` (depending on `D`, `C₁, C₂, h₀`, the data) such that, outside an
`initialLaw`-set of outer measure `≤ C_p N^{-D}`, for every subinterval `k` of the partition
`|#tests_k - binom(N,2) m_k| ≤ C_b (N √(p m_k) + p²)` (`m_k = pairProb μ_{t_k}`).

Informal proof: by `long_deduction` (Theorem 1 relative to `g`, from Propositions 5, 6) outside
probability `C N^{-D'}` one has `|logRatio| ≤ C_g p` on `[0, T]`. For each deterministic start
`t_k ∈ [0, T]`, `transfer_g` (`eq:transfer`) with `B = C_g` bounds the `initialLaw`-measure of
`{Φ_{t_k} Z₀ ∈ S_k, λ(t_k) ≤ C_g p}` by `e^{C_g p} μ_{t_k}^{⊗N}(S_k)`, where `S_k` is the exceptional
set of `pair_count_concentration` with `A = C_g + D'' + 1`, so `≤ e^{-(D''+1) p}`. A union over the
`K ≤ 2 h₀/H + 1 ≲ N` indices (`1/H ≤ N`) costs `N e^{-(D''+1) p} ≲ N^{-D}` since
`p = N^{a/42}` with `a > 0` (`e^{-p} ≲_D N^{-D-1}`, from `x^m/m! ≤ e^x`). Uses `visitPar_p_bounds`.
Risk: M (assembly of existing statements; the only analysis is `e^{-p} ≲ N^{-D}`). PROVED
(`visitUnion_core` with `log_correction_of_pieces`, `paths_of_section5`). -/
theorem pair_count_sum_union :
    ∀ ω T β c κ : ℝ, ∀ W : Phase → ℝ, ∀ n : ℝ, ∀ fin : Phase → ℝ, ∀ ϕ : Phase → ℝ, ∀ Cg : ℝ,
    LongData ω T β c κ W n fin ϕ Cg → ∀ C₀ C₁ C₂ h₀ D : ℝ, 0 < C₁ → 0 < C₂ → 0 < h₀ → 0 < D →
    ∃ Cb Cp : ℝ,
    ∀ f : ℝ → Phase → ℝ, ∀ φ : ℝ → ℝ → Phase → Phase, LongSolution ω T β c fin f φ →
    ∀ N : ℕ, 2 ≤ N → ∀ Kε : Pos → Pos, IsCutoffKernel ω (cutoffScale β N) C₀ Kε →
    ∀ Φ : ℝ → Config N → Config N, IsParticleFlow Kε Φ →
    ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ T → b - a ≤ 2 * h₀ → ∀ σ ∈ ({1, -1} : Set ℝ),
      initialLaw fin N {Z₀ | ∃ k < ⌈(b - a) / visitStep β κ N⌉₊,
        Cb * (N * Real.sqrt (pLong β κ N *
              pairProb (vlasovMeasure (referenceDensity ϕ Cg W fin φ N)
                  (partitionStart a (visitStep β κ N) k))
                (cylinderTest σ C₁ C₂ (visitStep β κ N) (etaScale β N) (cutoffScale β N)
                  (partitionLen a b (visitStep β κ N) k))) + pLong β κ N ^ 2) <
          |(pairTestCount (cylinderTest σ C₁ C₂ (visitStep β κ N) (etaScale β N)
                (cutoffScale β N) (partitionLen a b (visitStep β κ N) k))
                (Φ (partitionStart a (visitStep β κ N) k) Z₀) : ℝ) -
            (N : ℝ) * (N - 1) / 2 *
              pairProb (vlasovMeasure (referenceDensity ϕ Cg W fin φ N)
                  (partitionStart a (visitStep β κ N) k))
                (cylinderTest σ C₁ C₂ (visitStep β κ N) (etaScale β N) (cutoffScale β N)
                  (partitionLen a b (visitStep β κ N) k))|} ≤
        ENNReal.ofReal (Cp * (N : ℝ) ^ (-D)) := by
  intro ω T β c κ W n fin ϕ Cg hD C₀ C₁ C₂ h₀ D hC₁ hC₂ hh₀ hD0
  obtain ⟨B, hB0, Cp, hU⟩ := visitUnion_core log_correction_of_pieces paths_of_section5 ω T β c κ W n
    fin ϕ Cg hD C₀ D (2 * h₀ + 1) hD0 (by positivity)
  obtain ⟨Cc, hCc⟩ := pair_count_concentration ω T β c κ W n fin ϕ Cg hD C₁ C₂ hC₁ hC₂ (B + 1) (by linarith)
  refine ⟨Cc, Cp, fun f φ hsol N hN Kε hK Φ hΦ a b ha hab hb hlen σ hσ => ?_⟩
  have hN1 : 1 ≤ N := by omega
  have hH0 := visitUnion_step_pos (β := β) (κ := κ) hN1
  have hH1 := visitUnion_step_le_one hD.beta_mem hD.kappa_mem hN1
  have hidx : ∀ k < ⌈(b - a) / visitStep β κ N⌉₊,
      partitionStart a (visitStep β κ N) k ∈ Set.Icc (0 : ℝ) T ∧
      partitionLen a b (visitStep β κ N) k ∈ Set.Icc (0 : ℝ) (visitStep β κ N) := by
    intro k hk
    obtain ⟨h1, h2, h3⟩ := visitUnion_index hH0 hk
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    refine ⟨⟨?_, ?_⟩, h2, h3⟩
    · unfold partitionStart; nlinarith
    · unfold partitionStart; linarith
  refine le_trans (measure_mono ?_) (hU f φ hsol N hN Kε hK Φ hΦ _
    (visitUnion_ceil_le hH0 hH1 hab hlen) (fun k => partitionStart a (visitStep β κ N) k)
    (fun k hk => (hidx k hk).1)
    (fun k => {Z | Cc * (N * Real.sqrt (pLong β κ N *
                pairProb (vlasovMeasure (referenceDensity ϕ Cg W fin φ N)
                  (partitionStart a (visitStep β κ N) k))
                  (cylinderTest σ C₁ C₂ (visitStep β κ N) (etaScale β N) (cutoffScale β N)
                    (partitionLen a b (visitStep β κ N) k))) + pLong β κ N ^ 2) <
            |(pairTestCount (cylinderTest σ C₁ C₂ (visitStep β κ N) (etaScale β N)
                (cutoffScale β N) (partitionLen a b (visitStep β κ N) k)) Z : ℝ) -
              (N : ℝ) * (N - 1) / 2 *
                pairProb (vlasovMeasure (referenceDensity ϕ Cg W fin φ N)
                  (partitionStart a (visitStep β κ N) k))
                  (cylinderTest σ C₁ C₂ (visitStep β κ N) (etaScale β N) (cutoffScale β N)
                    (partitionLen a b (visitStep β κ N) k))|})
    (fun k hk => hCc f φ hsol N hN _ (hidx k hk).1 _ (hidx k hk).2 σ hσ))
  intro Z₀ ⟨k, hk, hZ⟩
  exact ⟨k, hk, hZ⟩

/-- A nonnegative Bochner integral is at most the real part of the lower integral (auxiliary;
B.6.1): equality if `h` is a.e. strongly measurable, and `0 ≤` anything otherwise. -/
theorem integral_le_toReal_lintegral {α : Type*} [MeasurableSpace α] {μ : Measure α} {h : α → ℝ}
    (h0 : ∀ x, 0 ≤ h x) : ∫ x, h x ∂μ ≤ (∫⁻ x, ENNReal.ofReal (h x) ∂μ).toReal := by
  by_cases hm : AEStronglyMeasurable h μ
  · rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ h0) hm]
  · rw [integral_non_aestronglyMeasurable hm]; exact ENNReal.toReal_nonneg

/-- **Leaf 2 of `pair_count_sum`: `𝒜` is bounded uniformly** (rev3 L2030-2038, R3.6.1; B.6.1):
`𝒜(I) ≤ A` for `I ⊆ [0, T]`, with `A` depending on the datum, `T` only (not on `f`).

Informal proof: `f_t ≤ C W_t ≤ C' W(x - tv, v)` (`vp_bounds_long`, `weight_bound`), so
`𝒜(I) ≤ (π/2) C'² ∫_0^T ∫ |u| W(x - tv, v) W(x - tv', v')`, which is finite by
`flux_free_lintegral_lt_top` and independent of `f` (convert the `ℝ≥0∞` bound to a real constant).
Risk: M (Bochner/lintegral bookkeeping, as in `collisionIntegrand_integrable`). -/
theorem collisionRate_le_flux :
    ∀ ω T : ℝ, ∀ W : Phase → ℝ, ∀ n : ℝ, ∀ fin : Phase → ℝ, ω ∈ ({1, -1} : Set ℝ) → 0 < T →
      IsLongDatum W n fin → ∃ A : ℝ, ∀ f : ℝ → Phase → ℝ, IsClassicalVPSolution ω f → f 0 = fin →
      ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ T → collisionRate f (Set.Icc a b) ≤ A := by
  intro ω T W n fin hω hT hD
  obtain ⟨C, α, hV⟩ := vp_bounds_long ω hω T hT W n fin hD
  obtain ⟨C', hC', hW⟩ := weight_bound ω hω T hT W n fin hD
  have hfree := flux_free_lintegral_lt_top hD hT
  set M : ENNReal := ∫⁻ t in Set.Icc (0 : ℝ) T, ∫⁻ q : Pos × Pos × Pos,
      ENNReal.ofReal (‖q.2.1 - q.2.2‖ * W (q.1 - t • q.2.1, q.2.1) *
        W (q.1 - t • q.2.2, q.2.2)) with hM
  have hω' : ω = 1 ∨ ω = -1 := by simpa using hω
  refine ⟨Real.pi / 2 * (ENNReal.ofReal ((C * C') * (C * C')) * M).toReal, ?_⟩
  intro f hf hf0 a b ha hab hb
  obtain ⟨φ, hφ⟩ := exists_vlasovCharacteristic hω' hf
  have hVB := hV f hf hf0 φ hφ
  unfold collisionRate
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hC : 0 ≤ C := by
    have h1 := hVB.f_le 0 ⟨by norm_num, by linarith⟩ (0 : Phase)
    have := hf.nonneg 0 (0 : Phase)
    have := hD.W_pos (φ 0 0 (0 : Phase))
    nlinarith
  set g : ℝ → Pos × Pos × Pos → ℝ := fun t q =>
    ‖q.2.1 - q.2.2‖ * f t (q.1, q.2.1) * f t (q.1, q.2.2) with hg
  have hg0 : ∀ t q, 0 ≤ g t q := fun t q =>
    mul_nonneg (mul_nonneg (norm_nonneg _) (hf.nonneg t _)) (hf.nonneg t _)
  have hpt : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ q : Pos × Pos × Pos, ENNReal.ofReal (g t q) ≤
      ENNReal.ofReal ((C * C') * (C * C')) * ENNReal.ofReal (‖q.2.1 - q.2.2‖ *
        W (q.1 - t • q.2.1, q.2.1) * W (q.1 - t • q.2.2, q.2.2)) := by
    intro t ht q
    have ht' : t ∈ Set.Icc (-1 : ℝ) (T + 1) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have h1 := hVB.f_le t ht' (q.1, q.2.1)
    have h2 := hVB.f_le t ht' (q.1, q.2.2)
    obtain ⟨-, w1, -⟩ := hW f hf hf0 φ hφ t ht' q.1 q.2.1
    obtain ⟨-, w2, -⟩ := hW f hf hf0 φ hφ t ht' q.1 q.2.2
    have f1 := hf.nonneg t (q.1, q.2.1)
    have f2 := hf.nonneg t (q.1, q.2.2)
    have hn := norm_nonneg (q.2.1 - q.2.2)
    have hq1 := hD.W_pos (q.1 - t • q.2.1, q.2.1)
    have hq2 := hD.W_pos (q.1 - t • q.2.2, q.2.2)
    have e1 : f t (q.1, q.2.1) ≤ (C * C') * W (q.1 - t • q.2.1, q.2.1) := by
      calc _ ≤ C * W (φ 0 t (q.1, q.2.1)) := h1
        _ ≤ C * (C' * W (q.1 - t • q.2.1, q.2.1)) := by gcongr
        _ = _ := by ring
    have e2 : f t (q.1, q.2.2) ≤ (C * C') * W (q.1 - t • q.2.2, q.2.2) := by
      calc _ ≤ C * W (φ 0 t (q.1, q.2.2)) := h2
        _ ≤ C * (C' * W (q.1 - t • q.2.2, q.2.2)) := by gcongr
        _ = _ := by ring
    rw [← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have hm := mul_le_mul e1 e2 f2 (by positivity)
    calc g t q = ‖q.2.1 - q.2.2‖ * (f t (q.1, q.2.1) * f t (q.1, q.2.2)) := by simp only [hg]; ring
      _ ≤ ‖q.2.1 - q.2.2‖ * (((C * C') * W (q.1 - t • q.2.1, q.2.1)) *
          ((C * C') * W (q.1 - t • q.2.2, q.2.2))) := mul_le_mul_of_nonneg_left hm hn
      _ = _ := by ring
  have hinner : ∀ t, ENNReal.ofReal (∫ q, g t q) ≤ ∫⁻ q, ENNReal.ofReal (g t q) := fun t =>
    (ENNReal.ofReal_le_ofReal (integral_le_toReal_lintegral (hg0 t))).trans
      ENNReal.ofReal_toReal_le
  have hfin : ENNReal.ofReal ((C * C') * (C * C')) * M ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfree.ne
  have hI : Set.Icc a b ⊆ Set.Icc (0 : ℝ) T := Set.Icc_subset_Icc ha hb
  refine (integral_le_toReal_lintegral (fun t => integral_nonneg (hg0 t))).trans ?_
  refine ENNReal.toReal_mono hfin ?_
  calc ∫⁻ t in Set.Icc a b, ENNReal.ofReal (∫ q, g t q)
      ≤ ∫⁻ t in Set.Icc a b, ∫⁻ q, ENNReal.ofReal (g t q) := lintegral_mono hinner
    _ ≤ ∫⁻ t in Set.Icc a b, ENNReal.ofReal ((C * C') * (C * C')) * ∫⁻ q : Pos × Pos × Pos,
          ENNReal.ofReal (‖q.2.1 - q.2.2‖ * W (q.1 - t • q.2.1, q.2.1) *
            W (q.1 - t • q.2.2, q.2.2)) := by
        refine setLIntegral_mono' measurableSet_Icc fun t ht => ?_
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        exact lintegral_mono fun q => hpt t (hI ht) q
    _ = ENNReal.ofReal ((C * C') * (C * C')) * ∫⁻ t in Set.Icc a b, ∫⁻ q : Pos × Pos × Pos,
          ENNReal.ofReal (‖q.2.1 - q.2.2‖ * W (q.1 - t • q.2.1, q.2.1) *
            W (q.1 - t • q.2.2, q.2.2)) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ ≤ ENNReal.ofReal ((C * C') * (C * C')) * M := by
        gcongr
        exact lintegral_mono_set hI

/-- **Summed concentration along the flow** (rev3 L2113-2126, R3.6.5; B.6.5): after `eq:transfer`
and summation over the subintervals of `I = [a, b]` (`|I| ≤ 2 h₀`), with probability `≥ 1 - C N^{-D}`,
`|∑_k (#tests_k - binom(N,2) m_k)| ≤ C N² ε² d_*`. -/
theorem pair_count_sum :
    ∀ ω T β c κ : ℝ, ∀ W : Phase → ℝ, ∀ n : ℝ, ∀ fin : Phase → ℝ, ∀ ϕ : Phase → ℝ, ∀ Cg : ℝ,
    LongData ω T β c κ W n fin ϕ Cg → ∀ C₀ C₁ C₂ h₀ D : ℝ, 0 < C₁ → 0 < C₂ → 0 < h₀ → 0 < D →
    ∃ C : ℝ,
    ∀ f : ℝ → Phase → ℝ, ∀ φ : ℝ → ℝ → Phase → Phase, LongSolution ω T β c fin f φ →
    ∀ N : ℕ, 2 ≤ N → ∀ Kε : Pos → Pos, IsCutoffKernel ω (cutoffScale β N) C₀ Kε →
    ∀ Φ : ℝ → Config N → Config N, IsParticleFlow Kε Φ →
    ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ T → b - a ≤ 2 * h₀ → ∀ σ ∈ ({1, -1} : Set ℝ),
      initialLaw fin N {Z₀ |
        C * (N : ℝ) ^ 2 * cutoffScale β N ^ 2 * dStar β κ N <
          |∑ k ∈ Finset.range ⌈(b - a) / visitStep β κ N⌉₊,
            ((pairTestCount (cylinderTest σ C₁ C₂ (visitStep β κ N) (etaScale β N)
                (cutoffScale β N) (partitionLen a b (visitStep β κ N) k))
                (Φ (partitionStart a (visitStep β κ N) k) Z₀) : ℝ) -
              (N : ℝ) * (N - 1) / 2 *
                pairProb (vlasovMeasure (referenceDensity ϕ Cg W fin φ N)
                    (partitionStart a (visitStep β κ N) k))
                  (cylinderTest σ C₁ C₂ (visitStep β κ N) (etaScale β N) (cutoffScale β N)
                    (partitionLen a b (visitStep β κ N) k)))|} ≤
        ENNReal.ofReal (C * (N : ℝ) ^ (-D)) := by
  intro ω T β c κ W n fin ϕ Cg hD C₀ C₁ C₂ h₀ D hC₁ hC₂ hh₀ hD0
  obtain ⟨Cb, Cp, hU⟩ := pair_count_sum_union ω T β c κ W n fin ϕ Cg hD C₀ C₁ C₂ h₀ D hC₁ hC₂ hh₀ hD0
  obtain ⟨A, hA⟩ := collisionRate_le_flux ω T W n fin hD.sign hD.time_pos hD.datum
  obtain ⟨Csum, hCsum⟩ := sum_cylinder_prob ω T β c κ W n fin ϕ Cg hD C₁ C₂ h₀ hC₁ hC₂ hh₀
  obtain ⟨cp, hcp, hpar⟩ := visit_parameters hD.beta_mem hD.kappa_mem
  set M : ℝ := 2 * max A 0 + |Csum| with hM
  set Lc : ℝ := 2 * h₀ + 1 with hLc
  have hM0 : 0 ≤ M := by positivity
  have hLc0 : 0 ≤ Lc := by positivity
  set Carith : ℝ := |Cb| * (Real.sqrt (Lc * M) + Lc) with hCar
  refine ⟨max Carith Cp, fun f φ hsol N hN Kε hK Φ hΦ a b ha hab hb hlen σ hσ => ?_⟩
  have hN1 : 1 ≤ N := by omega
  have hn : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hε : 0 < cutoffScale β N := Real.rpow_pos_of_pos hn _
  have hη : 0 < etaScale β N := Real.rpow_pos_of_pos (mul_pos hn hε) _
  have hpb := visitPar_p_bounds hD.beta_mem hD.kappa_mem hN1
  have hp0 : 0 < pLong β κ N := lt_of_lt_of_le one_pos hpb.1
  have hp := hpar N hN1
  obtain ⟨-, hd1, hpd, hHη⟩ := hp
  have hL1 : (1 : ℝ) ≤ lScale N := by
    unfold lScale; exact Real.one_le_rpow (by exact_mod_cast hN1) (by norm_num)
  have hLc1 : lScale N ^ (-cp) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hL1 (by linarith)
  have hdx : 0 < dStar β κ N := by
    unfold dStar
    exact Real.rpow_pos_of_pos (by
      have : 0 < pLong β κ N := hp0
      positivity) _
  have hH0 : 0 < visitStep β κ N := by unfold visitStep; positivity
  have hη1 := visitPar_eta_le_one (by linarith [hD.beta_mem.2] : β ≤ 1) hN1
  have hH1 : visitStep β κ N ≤ 1 := hHη.trans hη1
  obtain ⟨hex1, hex2⟩ := pair_count_exponents β κ hN1
  have hpd1 : pLong β κ N * dStar β κ N ≤ 1 := hpd.trans hLc1
  have hd1' : dStar β κ N ≤ 1 := hd1.trans hLc1
  -- the measure bound
  have hRHS : ENNReal.ofReal (Cp * (N : ℝ) ^ (-D)) ≤
      ENNReal.ofReal (max Carith Cp * (N : ℝ) ^ (-D)) :=
    ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_right _ _)
      (Real.rpow_nonneg hn.le _))
  refine le_trans (measure_mono ?_) (le_trans (hU f φ hsol N hN Kε hK Φ hΦ a b ha hab hb hlen σ hσ) hRHS)
  intro Z₀ hZ
  by_contra hnot
  simp only [Set.mem_ofPred_eq, not_exists, not_and, not_lt] at hnot
  set K := ⌈(b - a) / visitStep β κ N⌉₊ with hKdef
  set m : ℕ → ℝ := fun k => pairProb (vlasovMeasure (referenceDensity ϕ Cg W fin φ N)
      (partitionStart a (visitStep β κ N) k))
    (cylinderTest σ C₁ C₂ (visitStep β κ N) (etaScale β N) (cutoffScale β N)
      (partitionLen a b (visitStep β κ N) k)) with hm
  set x : ℕ → ℝ := fun k => (pairTestCount (cylinderTest σ C₁ C₂ (visitStep β κ N) (etaScale β N)
      (cutoffScale β N) (partitionLen a b (visitStep β κ N) k))
      (Φ (partitionStart a (visitStep β κ N) k) Z₀) : ℝ) -
    (N : ℝ) * (N - 1) / 2 * m k with hx
  have hm0 : ∀ k, 0 ≤ m k := fun k => measureReal_nonneg
  have hsumm : ∑ k ∈ Finset.range K, m k ≤ M * cutoffScale β N ^ 2 := by
    have h1 := hCsum f φ hsol N hN a b ha hab hb hlen σ hσ
    have h2 := hA f hsol.solution hsol.initial a b ha hab hb
    have h3 := (abs_le.mp h1).2
    have hA0 : A ≤ max A 0 := le_max_left _ _
    have hc : cutoffScale β N ^ 2 * (max A 0 - A) ≥ 0 := by
      apply mul_nonneg (by positivity); linarith
    have hCs : Csum * cutoffScale β N ^ 2 * dStar β κ N ≤ |Csum| * cutoffScale β N ^ 2 := by
      calc Csum * cutoffScale β N ^ 2 * dStar β κ N ≤ |Csum| * cutoffScale β N ^ 2 * dStar β κ N := by
            gcongr; exact le_abs_self _
        _ ≤ |Csum| * cutoffScale β N ^ 2 * 1 := by gcongr
        _ = _ := mul_one _
    have : 2 * cutoffScale β N ^ 2 * collisionRate f (Set.Icc a b) ≤
        2 * cutoffScale β N ^ 2 * max A 0 := by
      have := mul_le_mul_of_nonneg_left (h2.trans hA0) (by positivity : 0 ≤ 2 * cutoffScale β N ^ 2)
      linarith
    show ∑ k ∈ Finset.range K, m k ≤ _
    rw [hM]
    nlinarith
  have hKle : (K : ℝ) ≤ Lc / visitStep β κ N := by
    have h1 : (K : ℝ) < (b - a) / visitStep β κ N + 1 :=
      Nat.ceil_lt_add_one (div_nonneg (by linarith) hH0.le)
    have h2 : (b - a) / visitStep β κ N ≤ 2 * h₀ / visitStep β κ N :=
      div_le_div_of_nonneg_right hlen hH0.le
    have h3 : (1 : ℝ) ≤ 1 / visitStep β κ N := by rw [le_div_iff₀ hH0]; linarith
    have : Lc / visitStep β κ N = 2 * h₀ / visitStep β κ N + 1 / visitStep β κ N := by
      rw [hLc]; ring
    linarith
  have hxk : ∀ k < K, |x k| ≤ |Cb| * (N * Real.sqrt (pLong β κ N * m k) + pLong β κ N ^ 2) := by
    intro k hk
    have := hnot k hk
    refine this.trans ?_
    gcongr
    · exact le_abs_self _
  have hari := visitSum_arith_core (p := pLong β κ N) (H := visitStep β κ N) (Nr := (N : ℝ))
    (e := cutoffScale β N) (d := dStar β κ N) (Cb := |Cb|) (M := M) (Lc := Lc) hp0 hH0 hn hε hdx
    (by simpa using hex1) (by simpa using hex2) hpd1 (abs_nonneg _) hM0 hLc0 x m K hm0 hxk
    hsumm hKle
  have hsumx : ∑ k ∈ Finset.range K, x k = ∑ k ∈ Finset.range K,
      ((pairTestCount (cylinderTest σ C₁ C₂ (visitStep β κ N) (etaScale β N) (cutoffScale β N)
          (partitionLen a b (visitStep β κ N) k))
          (Φ (partitionStart a (visitStep β κ N) k) Z₀) : ℝ) -
        (N : ℝ) * (N - 1) / 2 * m k) := rfl
  have hfin : |∑ k ∈ Finset.range K, x k| ≤ max Carith Cp * (N : ℝ) ^ 2 * cutoffScale β N ^ 2 *
      dStar β κ N := by
    refine hari.trans ?_
    have : Carith * ((N : ℝ) ^ 2 * cutoffScale β N ^ 2 * dStar β κ N) ≤
        max Carith Cp * ((N : ℝ) ^ 2 * cutoffScale β N ^ 2 * dStar β κ N) :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    calc _ = Carith * ((N : ℝ) ^ 2 * cutoffScale β N ^ 2 * dStar β κ N) := by rw [hCar]
      _ ≤ _ := this
      _ = _ := by ring
  exact absurd hZ (not_lt.mpr hfin)

/-- **Concentration of the endpoint and slow tests** (rev3 L2113-2121, "for each indicator";
R3.6.5; B.6.5, G40): at a deterministic time `s ∈ [0, T]` and for `A ≥ 1`, for `P` the endpoint test
`|y| ≤ ε` or the slow test `|y| ≤ C₃ ε`, `|u| < C₁ η`, outside a set of `μ_s^{⊗N}`-outer measure
`≤ e^{-A p}` the pair count differs from `binom(N,2) m` by at most `C_A (N √(p m) + p²)`,
`m = pairProb μ_s P`. -/
theorem extra_count_concentration :
    ∀ ω T β c κ : ℝ, ∀ W : Phase → ℝ, ∀ n : ℝ, ∀ fin : Phase → ℝ, ∀ ϕ : Phase → ℝ, ∀ Cg : ℝ,
    LongData ω T β c κ W n fin ϕ Cg → ∀ C₁ C₃ : ℝ, 0 < C₁ → 0 < C₃ → ∀ A : ℝ, 1 ≤ A → ∃ C : ℝ,
    ∀ f : ℝ → Phase → ℝ, ∀ φ : ℝ → ℝ → Phase → Phase, LongSolution ω T β c fin f φ →
    ∀ N : ℕ, 2 ≤ N → ∀ s ∈ Set.Icc (0 : ℝ) T,
    ∀ P ∈ ({endpointTest (cutoffScale β N),
        slowTest C₁ C₃ (etaScale β N) (cutoffScale β N)} : Set (Phase → Phase → Prop)),
      Measure.pi (fun _ : Fin N => vlasovMeasure (referenceDensity ϕ Cg W fin φ N) s)
          {Z | C * (N * Real.sqrt (pLong β κ N *
                pairProb (vlasovMeasure (referenceDensity ϕ Cg W fin φ N) s) P) +
              pLong β κ N ^ 2) <
            |(pairTestCount P Z : ℝ) -
              (N : ℝ) * (N - 1) / 2 *
                pairProb (vlasovMeasure (referenceDensity ϕ Cg W fin φ N) s) P|} ≤
        ENNReal.ofReal (Real.exp (-(A * pLong β κ N))) := by
  intro ω T β c κ W n fin ϕ Cg hD C₁ C₃ hC₁ hC₃ A hA
  obtain ⟨Ce, hCe, hrowe⟩ := endpoint_row_le ω T β c κ W n fin ϕ Cg hD
  obtain ⟨Cs, hCs, hrows⟩ := slow_row_le ω T β c κ W n fin ϕ Cg hD C₁ C₃ hC₁ hC₃
  obtain ⟨K, hK, hb⟩ := visitRef_bounds ω T β c κ W n fin ϕ Cg hD
  obtain ⟨C, hC⟩ := pair_ustat_concentration A (max Ce Cs) hA (le_max_of_le_left hCe)
  refine ⟨C, fun f φ hsol N hN s hs P hP => ?_⟩
  haveI := (hb f φ hsol N hN s hs).1
  have hN1 : 1 ≤ N := by omega
  have hpb := visitPar_p_bounds hD.beta_mem hD.kappa_mem hN1
  have hNε := visitPar_N_eps_sq_le hD.beta_mem.1 hN1
  have hε1 := visitPar_eps_le_one (by linarith [hD.beta_mem.1] : (0 : ℝ) ≤ β) hN1
  have hη1 := visitPar_eta_le_one (by linarith [hD.beta_mem.2] : β ≤ 1) hN1
  have hε0 : 0 ≤ cutoffScale β N := by unfold cutoffScale; positivity
  have hη0 : 0 ≤ etaScale β N := by unfold etaScale; positivity
  have hN0 : (0 : ℝ) ≤ N := by positivity
  have hNε3 : (N : ℝ) * cutoffScale β N ^ 3 ≤ 1 := by
    calc (N : ℝ) * cutoffScale β N ^ 3 = ((N : ℝ) * cutoffScale β N ^ 2) * cutoffScale β N := by ring
      _ ≤ 1 * 1 := by gcongr
      _ = 1 := one_mul _
  rcases hP with rfl | rfl
  · refine hC _ _ (endpointTest_measurableSet _) (fun z z' => endpointTest_symm _ z z')
      (Ce * cutoffScale β N ^ 3) (by positivity) (fun z => hrowe f φ hsol N hN s hs z) N hN _
      hpb.1 hpb.2 ?_
    calc (N : ℝ) * (Ce * cutoffScale β N ^ 3) = Ce * ((N : ℝ) * cutoffScale β N ^ 3) := by ring
      _ ≤ max Ce Cs * 1 := by
          calc _ ≤ Ce * 1 := by gcongr
            _ ≤ _ := by rw [mul_one, mul_one]; exact le_max_left _ _
      _ = _ := mul_one _
  · refine hC _ _ (slowTest_measurableSet _ _ _ _) (fun z z' => slowTest_symm _ _ _ _ z z')
      (Cs * cutoffScale β N ^ 3 * etaScale β N ^ 3) (by positivity)
      (fun z => hrows f φ hsol N hN s hs z) N hN _ hpb.1 hpb.2 ?_
    have h3 : etaScale β N ^ 3 ≤ 1 := pow_le_one₀ hη0 hη1
    calc (N : ℝ) * (Cs * cutoffScale β N ^ 3 * etaScale β N ^ 3)
        = Cs * (((N : ℝ) * cutoffScale β N ^ 3) * etaScale β N ^ 3) := by ring
      _ ≤ Cs * (1 * 1) := by gcongr
      _ ≤ max Ce Cs * 1 := by have := le_max_right Ce Cs; linarith
      _ = _ := mul_one _

/-- **Leaf of `extra_count_sum`: union bound along the flow** (rev3 L2105-2126, R3.6.4-R3.6.5;
B.6.5, G40): as `pair_count_sum_union` for the endpoint tests at `a` and `b` and the slow tests at the
starts of the partition. Informal proof: identical (`long_deduction`, `transfer_g`,
`extra_count_concentration`, union over `K ≲ N` starts and the two endpoints). Risk: M. -/
theorem extra_count_sum_union :
    ∀ ω T β c κ : ℝ, ∀ W : Phase → ℝ, ∀ n : ℝ, ∀ fin : Phase → ℝ, ∀ ϕ : Phase → ℝ, ∀ Cg : ℝ,
    LongData ω T β c κ W n fin ϕ Cg → ∀ C₀ C₁ C₃ h₀ D : ℝ, 0 < C₁ → 0 < C₃ → 0 < h₀ → 0 < D →
    ∃ Cb Cp : ℝ,
    ∀ f : ℝ → Phase → ℝ, ∀ φ : ℝ → ℝ → Phase → Phase, LongSolution ω T β c fin f φ →
    ∀ N : ℕ, 2 ≤ N → ∀ Kε : Pos → Pos, IsCutoffKernel ω (cutoffScale β N) C₀ Kε →
    ∀ Φ : ℝ → Config N → Config N, IsParticleFlow Kε Φ →
    ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ T → b - a ≤ 2 * h₀ →
      initialLaw fin N {Z₀ |
        Cb * (N * Real.sqrt (pLong β κ N *
              pairProb (vlasovMeasure (referenceDensity ϕ Cg W fin φ N) a)
                (endpointTest (cutoffScale β N))) + pLong β κ N ^ 2) <
            |(pairTestCount (endpointTest (cutoffScale β N)) (Φ a Z₀) : ℝ) -
              (N : ℝ) * (N - 1) / 2 *
                pairProb (vlasovMeasure (referenceDensity ϕ Cg W fin φ N) a)
                  (endpointTest (cutoffScale β N))| ∨
        Cb * (N * Real.sqrt (pLong β κ N *
              pairProb (vlasovMeasure (referenceDensity ϕ Cg W fin φ N) b)
                (endpointTest (cutoffScale β N))) + pLong β κ N ^ 2) <
            |(pairTestCount (endpointTest (cutoffScale β N)) (Φ b Z₀) : ℝ) -
              (N : ℝ) * (N - 1) / 2 *
                pairProb (vlasovMeasure (referenceDensity ϕ Cg W fin φ N) b)
                  (endpointTest (cutoffScale β N))| ∨
        ∃ k < ⌈(b - a) / visitStep β κ N⌉₊,
          Cb * (N * Real.sqrt (pLong β κ N *
              pairProb (vlasovMeasure (referenceDensity ϕ Cg W fin φ N)
                  (partitionStart a (visitStep β κ N) k))
                (slowTest C₁ C₃ (etaScale β N) (cutoffScale β N))) + pLong β κ N ^ 2) <
            |(pairTestCount (slowTest C₁ C₃ (etaScale β N) (cutoffScale β N))
                (Φ (partitionStart a (visitStep β κ N) k) Z₀) : ℝ) -
              (N : ℝ) * (N - 1) / 2 *
                pairProb (vlasovMeasure (referenceDensity ϕ Cg W fin φ N)
                    (partitionStart a (visitStep β κ N) k))
                  (slowTest C₁ C₃ (etaScale β N) (cutoffScale β N))|} ≤
        ENNReal.ofReal (Cp * (N : ℝ) ^ (-D)) := by
  intro ω T β c κ W n fin ϕ Cg hD C₀ C₁ C₃ h₀ D hC₁ hC₃ hh₀ hD0
  obtain ⟨B, hB0, Cp, hU⟩ := visitUnion_core log_correction_of_pieces paths_of_section5 ω T β c κ W n
    fin ϕ Cg hD C₀ D (2 * h₀ + 3) hD0 (by positivity)
  obtain ⟨Cc, hCc⟩ := extra_count_concentration ω T β c κ W n fin ϕ Cg hD C₁ C₃ hC₁ hC₃ (B + 1)
    (by linarith)
  refine ⟨Cc, Cp, fun f φ hsol N hN Kε hK Φ hΦ a b ha hab hb hlen => ?_⟩
  have hN1 : 1 ≤ N := by omega
  have hH0 := visitUnion_step_pos (β := β) (κ := κ) hN1
  have hH1 := visitUnion_step_le_one hD.beta_mem hD.kappa_mem hN1
  have hidx : ∀ k < ⌈(b - a) / visitStep β κ N⌉₊,
      partitionStart a (visitStep β κ N) k ∈ Set.Icc (0 : ℝ) T := by
    intro k hk
    obtain ⟨h1, -, -⟩ := visitUnion_index hH0 hk
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    refine ⟨?_, ?_⟩
    · unfold partitionStart; nlinarith
    · unfold partitionStart; linarith
  have hKle : (((⌈(b - a) / visitStep β κ N⌉₊ + 2 : ℕ)) : ℝ) ≤ (2 * h₀ + 3) / visitStep β κ N := by
    have h1 := visitUnion_ceil_le hH0 hH1 hab hlen
    have h3 : (1 : ℝ) ≤ 1 / visitStep β κ N := by rw [le_div_iff₀ hH0]; linarith
    have : (2 * h₀ + 3) / visitStep β κ N =
        (2 * h₀ + 1) / visitStep β κ N + 2 * (1 / visitStep β κ N) := by ring
    push_cast
    linarith
  set Pe := endpointTest (cutoffScale β N) with hPe
  set Ps := slowTest C₁ C₃ (etaScale β N) (cutoffScale β N) with hPs
  set SX : (Phase → Phase → Prop) → ℝ → Set (Config N) := fun P s =>
    {Z | Cc * (N * Real.sqrt (pLong β κ N *
                pairProb (vlasovMeasure (referenceDensity ϕ Cg W fin φ N) s) P) +
              pLong β κ N ^ 2) <
            |(pairTestCount P Z : ℝ) -
              (N : ℝ) * (N - 1) / 2 *
                pairProb (vlasovMeasure (referenceDensity ϕ Cg W fin φ N) s) P|} with hSX
  set t : ℕ → ℝ := fun k => if k = 0 then a else if k = 1 then b else
    partitionStart a (visitStep β κ N) (k - 2) with ht
  set Q : ℕ → (Phase → Phase → Prop) := fun k => if k = 0 then Pe else if k = 1 then Pe else Ps
    with hQ
  have htk : ∀ k < ⌈(b - a) / visitStep β κ N⌉₊ + 2, t k ∈ Set.Icc (0 : ℝ) T := by
    intro k hk
    simp only [ht]
    split_ifs with h0 h1
    · exact ⟨ha, hab.trans hb⟩
    · exact ⟨ha.trans hab, hb⟩
    · exact hidx (k - 2) (by omega)
  refine le_trans (measure_mono ?_) (hU f φ hsol N hN Kε hK Φ hΦ _ hKle t htk
    (fun k => SX (Q k) (t k)) (fun k hk => ?_))
  · intro Z₀ hZ
    rcases hZ with h | h | ⟨k, hk, h⟩
    · exact ⟨0, by omega, by simpa [hSX, ht, hQ] using h⟩
    · exact ⟨1, by omega, by simpa [hSX, ht, hQ] using h⟩
    · refine ⟨k + 2, by omega, ?_⟩
      simpa [hSX, ht, hQ] using h
  · have hm : Q k ∈ ({Pe, Ps} : Set (Phase → Phase → Prop)) := by
      simp only [hQ]; split_ifs <;> simp
    exact hCc f φ hsol N hN (t k) (htk k hk) (Q k) hm

/-- **Summed concentration of the endpoint and slow tests along the flow** (rev3 L2105-2126,
R3.6.4-R3.6.5; B.6.5, G40): for `I = [a, b]`, `|I| ≤ 2 h₀`, with probability `≥ 1 - C N^{-D}` the
endpoint counts at `a` and at `b` and the sum over the `H`-partition of the slow counts are within
`C N² ε² d_*` of `binom(N,2) m` (after `eq:transfer`, as in `pair_count_sum`). -/
theorem extra_count_sum :
    ∀ ω T β c κ : ℝ, ∀ W : Phase → ℝ, ∀ n : ℝ, ∀ fin : Phase → ℝ, ∀ ϕ : Phase → ℝ, ∀ Cg : ℝ,
    LongData ω T β c κ W n fin ϕ Cg → ∀ C₀ C₁ C₃ h₀ D : ℝ, 0 < C₁ → 0 < C₃ → 0 < h₀ → 0 < D →
    ∃ C : ℝ,
    ∀ f : ℝ → Phase → ℝ, ∀ φ : ℝ → ℝ → Phase → Phase, LongSolution ω T β c fin f φ →
    ∀ N : ℕ, 2 ≤ N → ∀ Kε : Pos → Pos, IsCutoffKernel ω (cutoffScale β N) C₀ Kε →
    ∀ Φ : ℝ → Config N → Config N, IsParticleFlow Kε Φ →
    ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ T → b - a ≤ 2 * h₀ →
      initialLaw fin N {Z₀ |
        C * (N : ℝ) ^ 2 * cutoffScale β N ^ 2 * dStar β κ N <
            |(pairTestCount (endpointTest (cutoffScale β N)) (Φ a Z₀) : ℝ) -
              (N : ℝ) * (N - 1) / 2 *
                pairProb (vlasovMeasure (referenceDensity ϕ Cg W fin φ N) a)
                  (endpointTest (cutoffScale β N))| ∨
        C * (N : ℝ) ^ 2 * cutoffScale β N ^ 2 * dStar β κ N <
            |(pairTestCount (endpointTest (cutoffScale β N)) (Φ b Z₀) : ℝ) -
              (N : ℝ) * (N - 1) / 2 *
                pairProb (vlasovMeasure (referenceDensity ϕ Cg W fin φ N) b)
                  (endpointTest (cutoffScale β N))| ∨
        C * (N : ℝ) ^ 2 * cutoffScale β N ^ 2 * dStar β κ N <
          |∑ k ∈ Finset.range ⌈(b - a) / visitStep β κ N⌉₊,
            ((pairTestCount (slowTest C₁ C₃ (etaScale β N) (cutoffScale β N))
                (Φ (partitionStart a (visitStep β κ N) k) Z₀) : ℝ) -
              (N : ℝ) * (N - 1) / 2 *
                pairProb (vlasovMeasure (referenceDensity ϕ Cg W fin φ N)
                    (partitionStart a (visitStep β κ N) k))
                  (slowTest C₁ C₃ (etaScale β N) (cutoffScale β N)))|} ≤
        ENNReal.ofReal (C * (N : ℝ) ^ (-D)) := by
  intro ω T β c κ W n fin ϕ Cg hD C₀ C₁ C₃ h₀ D hC₁ hC₃ hh₀ hD0
  obtain ⟨Cb, Cp, hU⟩ := extra_count_sum_union ω T β c κ W n fin ϕ Cg hD C₀ C₁ C₃ h₀ D hC₁ hC₃ hh₀ hD0
  obtain ⟨Ce, hCe⟩ := endpoint_prob_le ω T β c κ W n fin ϕ Cg hD
  obtain ⟨Cs, hCs⟩ := slow_prob_le ω T β c κ W n fin ϕ Cg hD C₁ C₃ hC₁ hC₃
  obtain ⟨cp, hcp, hpar⟩ := visit_parameters hD.beta_mem hD.kappa_mem
  set Ce' : ℝ := max Ce 0 with hCe'
  set Cs' : ℝ := max Cs 0 with hCs'
  set Lc : ℝ := 2 * h₀ + 1 with hLc
  have hLc0 : 0 ≤ Lc := by positivity
  set M : ℝ := Lc * Cs' with hM
  have hM0 : 0 ≤ M := by positivity
  set Cslow : ℝ := |Cb| * (Real.sqrt (Lc * M) + Lc) with hCslow
  set Cend : ℝ := |Cb| * (Real.sqrt Ce' + 1) with hCend
  refine ⟨max (max Cslow Cend) Cp, fun f φ hsol N hN Kε hK Φ hΦ a b ha hab hb hlen => ?_⟩
  have hN1 : 1 ≤ N := by omega
  have hn : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hε : 0 < cutoffScale β N := Real.rpow_pos_of_pos hn _
  have hη : 0 < etaScale β N := Real.rpow_pos_of_pos (mul_pos hn hε) _
  have hpb := visitPar_p_bounds hD.beta_mem hD.kappa_mem hN1
  have hp0 : 0 < pLong β κ N := lt_of_lt_of_le one_pos hpb.1
  obtain ⟨hηd, hd1, hpd, hHη⟩ := hpar N hN1
  have hL1 : (1 : ℝ) ≤ lScale N := by
    unfold lScale; exact Real.one_le_rpow (by exact_mod_cast hN1) (by norm_num)
  have hLc1 : lScale N ^ (-cp) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hL1 (by linarith)
  have hdx : 0 < dStar β κ N := by
    unfold dStar
    exact Real.rpow_pos_of_pos (by positivity) _
  have hH0 : 0 < visitStep β κ N := by unfold visitStep; positivity
  have hη1 := visitPar_eta_le_one (by linarith [hD.beta_mem.2] : β ≤ 1) hN1
  have hε1 := visitPar_eps_le_one (by linarith [hD.beta_mem.1] : (0 : ℝ) ≤ β) hN1
  have hH1 : visitStep β κ N ≤ 1 := hHη.trans hη1
  obtain ⟨hex1, hex2⟩ := pair_count_exponents β κ hN1
  have hpd1 : pLong β κ N * dStar β κ N ≤ 1 := hpd.trans hLc1
  have hηd' : etaScale β N ≤ dStar β κ N := by
    have := mul_le_mul_of_nonneg_right hLc1 hdx.le
    nlinarith [hηd]
  have hRHS : ENNReal.ofReal (Cp * (N : ℝ) ^ (-D)) ≤
      ENNReal.ofReal (max (max Cslow Cend) Cp * (N : ℝ) ^ (-D)) :=
    ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_right _ _)
      (Real.rpow_nonneg hn.le _))
  refine le_trans (measure_mono ?_) (le_trans (hU f φ hsol N hN Kε hK Φ hΦ a b ha hab hb hlen) hRHS)
  intro Z₀ hZ
  by_contra hnot
  simp only [Set.mem_ofPred_eq, not_or, not_exists, not_and, not_lt] at hnot
  obtain ⟨hna, hnb, hnk⟩ := hnot
  set Cm : ℝ := max (max Cslow Cend) Cp with hCm
  have hpos : 0 ≤ (N : ℝ) ^ 2 * cutoffScale β N ^ 2 * dStar β κ N := by positivity
  have hmp : ∀ s ∈ Set.Icc (0 : ℝ) T, 0 ≤ pairProb (vlasovMeasure (referenceDensity ϕ Cg W fin φ N) s)
      (endpointTest (cutoffScale β N)) := fun s _ => measureReal_nonneg
  have hendc : ∀ s ∈ Set.Icc (0 : ℝ) T,
      |(pairTestCount (endpointTest (cutoffScale β N)) (Φ s Z₀) : ℝ) -
        (N : ℝ) * (N - 1) / 2 *
          pairProb (vlasovMeasure (referenceDensity ϕ Cg W fin φ N) s)
            (endpointTest (cutoffScale β N))| ≤
        Cb * (N * Real.sqrt (pLong β κ N *
              pairProb (vlasovMeasure (referenceDensity ϕ Cg W fin φ N) s)
                (endpointTest (cutoffScale β N))) + pLong β κ N ^ 2) →
      |(pairTestCount (endpointTest (cutoffScale β N)) (Φ s Z₀) : ℝ) -
        (N : ℝ) * (N - 1) / 2 *
          pairProb (vlasovMeasure (referenceDensity ϕ Cg W fin φ N) s)
            (endpointTest (cutoffScale β N))| ≤ Cend * ((N : ℝ) ^ 2 * cutoffScale β N ^ 2 * dStar β κ N) := by
    intro s hs hx
    have hx' : |(pairTestCount (endpointTest (cutoffScale β N)) (Φ s Z₀) : ℝ) -
        (N : ℝ) * (N - 1) / 2 *
          pairProb (vlasovMeasure (referenceDensity ϕ Cg W fin φ N) s)
            (endpointTest (cutoffScale β N))| ≤
        |Cb| * (N * Real.sqrt (pLong β κ N *
              pairProb (vlasovMeasure (referenceDensity ϕ Cg W fin φ N) s)
                (endpointTest (cutoffScale β N))) + pLong β κ N ^ 2) :=
      hx.trans (by gcongr; exact le_abs_self _)
    have hm := hCe f φ hsol N hN s hs
    exact visitSum_end_arith hp0 hH0 hH1 hn hε hε1 hdx (by simpa using hex1) (by simpa using hex2)
      hpd1 (abs_nonneg _) (le_max_right _ _) (hmp s hs)
      (hm.trans (by gcongr; exact le_max_left _ _)) hx'
  have hCendm : Cend ≤ Cm := (le_max_right _ _).trans (le_max_left _ _)
  have hCslowm : Cslow ≤ Cm := (le_max_left _ _).trans (le_max_left _ _)
  have haT : a ∈ Set.Icc (0 : ℝ) T := ⟨ha, hab.trans hb⟩
  have hbT : b ∈ Set.Icc (0 : ℝ) T := ⟨ha.trans hab, hb⟩
  rcases hZ with hZ | hZ | hZ
  · have := hendc a haT hna
    nlinarith [mul_le_mul_of_nonneg_right hCendm hpos]
  · have := hendc b hbT hnb
    nlinarith [mul_le_mul_of_nonneg_right hCendm hpos]
  · -- slow sum
    set K := ⌈(b - a) / visitStep β κ N⌉₊ with hKdef
    set m : ℕ → ℝ := fun k => pairProb (vlasovMeasure (referenceDensity ϕ Cg W fin φ N)
        (partitionStart a (visitStep β κ N) k)) (slowTest C₁ C₃ (etaScale β N) (cutoffScale β N))
      with hm
    set x : ℕ → ℝ := fun k => (pairTestCount (slowTest C₁ C₃ (etaScale β N) (cutoffScale β N))
        (Φ (partitionStart a (visitStep β κ N) k) Z₀) : ℝ) - (N : ℝ) * (N - 1) / 2 * m k with hx
    have hm0 : ∀ k, 0 ≤ m k := fun k => measureReal_nonneg
    have hKle : (K : ℝ) ≤ Lc / visitStep β κ N := by
      have h1 : (K : ℝ) < (b - a) / visitStep β κ N + 1 :=
        Nat.ceil_lt_add_one (div_nonneg (by linarith) hH0.le)
      have h2 : (b - a) / visitStep β κ N ≤ 2 * h₀ / visitStep β κ N :=
        div_le_div_of_nonneg_right hlen hH0.le
      have h3 : (1 : ℝ) ≤ 1 / visitStep β κ N := by rw [le_div_iff₀ hH0]; linarith
      have : Lc / visitStep β κ N = 2 * h₀ / visitStep β κ N + 1 / visitStep β κ N := by
        rw [hLc]; ring
      linarith
    have hmk : ∀ k < K, m k ≤ Cs' * cutoffScale β N ^ 3 * etaScale β N ^ 3 := by
      intro k hk
      have hk' : (k : ℝ) < (b - a) / visitStep β κ N := Nat.lt_ceil.mp hk
      have hkH : (k : ℝ) * visitStep β κ N < b - a := by
        rwa [lt_div_iff₀ hH0] at hk'
      have hs : partitionStart a (visitStep β κ N) k ∈ Set.Icc (0 : ℝ) T := by
        unfold partitionStart
        constructor
        · have : 0 ≤ (k : ℝ) * visitStep β κ N := by positivity
          linarith
        · linarith
      exact (hCs f φ hsol N hN _ hs).trans (by gcongr; exact le_max_left _ _)
    have hsumm : ∑ k ∈ Finset.range K, m k ≤ M * cutoffScale β N ^ 2 := by
      calc ∑ k ∈ Finset.range K, m k ≤ ∑ _k ∈ Finset.range K,
            Cs' * cutoffScale β N ^ 3 * etaScale β N ^ 3 :=
            Finset.sum_le_sum fun k hk => hmk k (Finset.mem_range.mp hk)
        _ = K * (Cs' * cutoffScale β N ^ 3 * etaScale β N ^ 3) := by simp
        _ ≤ (Lc / visitStep β κ N) * (Cs' * cutoffScale β N ^ 3 * etaScale β N ^ 3) := by
            gcongr
        _ = Lc * Cs' * cutoffScale β N ^ 2 * (etaScale β N ^ 4 / dStar β κ N) := by
            unfold visitStep; field_simp
        _ ≤ Lc * Cs' * cutoffScale β N ^ 2 * 1 := by
            gcongr
            rw [div_le_one hdx]
            have h4 : etaScale β N ^ 4 ≤ etaScale β N := by
              calc etaScale β N ^ 4 ≤ etaScale β N ^ 1 :=
                    pow_le_pow_of_le_one hη.le hη1 (by norm_num)
                _ = _ := pow_one _
            linarith
        _ = _ := by rw [hM]; ring
    have hxk : ∀ k < K, |x k| ≤ |Cb| * (N * Real.sqrt (pLong β κ N * m k) + pLong β κ N ^ 2) := by
      intro k hk
      refine (hnk k hk).trans ?_
      gcongr
      exact le_abs_self _
    have hari := visitSum_arith_core (p := pLong β κ N) (H := visitStep β κ N) (Nr := (N : ℝ))
      (e := cutoffScale β N) (d := dStar β κ N) (Cb := |Cb|) (M := M) (Lc := Lc) hp0 hH0 hn hε
      hdx (by simpa using hex1) (by simpa using hex2) hpd1 (abs_nonneg _) hM0 hLc0 x m K hm0 hxk
      hsumm hKle
    have hfin : |∑ k ∈ Finset.range K, x k| ≤ Cm * ((N : ℝ) ^ 2 * cutoffScale β N ^ 2 * dStar β κ N) :=
      hari.trans (mul_le_mul_of_nonneg_right hCslowm hpos)
    have hsame : (∑ k ∈ Finset.range K, x k) = ∑ k ∈ Finset.range K,
        ((pairTestCount (slowTest C₁ C₃ (etaScale β N) (cutoffScale β N))
            (Φ (partitionStart a (visitStep β κ N) k) Z₀) : ℝ) -
          (N : ℝ) * (N - 1) / 2 * m k) := rfl
    rw [← hsame] at hZ
    have e : Cm * (N : ℝ) ^ 2 * cutoffScale β N ^ 2 * dStar β κ N =
        Cm * ((N : ℝ) ^ 2 * cutoffScale β N ^ 2 * dStar β κ N) := by ring
    rw [e] at hZ
    exact absurd hZ (not_lt.mpr hfin)


end CoulombCutoff
