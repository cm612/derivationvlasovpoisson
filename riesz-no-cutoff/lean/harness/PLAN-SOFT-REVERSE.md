# PLAN-SOFT-REVERSE — total-variation half of `theorem_soft` (TeX 3192–3225, 3262–3352), job T6

Main team. Prefix `rvs_`, namespace `RieszChaos.ProofsB`. Everything in G1–G6 is abstract: no profile, no flow, no
horizon. The operator inputs (kernel of (I+D)⁻¹−I, rows, HS norms, `eq:softreverse`) come later from T1b/T2/T3 (Team B).

Notation. m : ℕ, V := EuclideanSpace ℝ (Fin m); h : V →L[ℝ] V symmetric (`IsSelfAdjoint` or `h.IsSymmetric`), or a symmetric matrix;
γ := standard Gaussian on V (`ProbabilityTheory.stdGaussian V` if it exists in Mathlib, otherwise the push-forward of
`Measure.pi (fun _ => gaussianReal 0 1)`). For N, S ⊆ Fin N nonempty, x : Fin N → V:
  rvsForm h S x := (1/2) * (#S)⁻¹ * Σ_{i∈S} Σ_{j∈S, j≠i} ⟪x i, h (x j)⟫.
  rvsQuad h y := (1/2) * (⟪y, h y⟫ − tr h).      (value of ½ I₂(H) at the field y)
  rvsM h := (1/2) * (tr h − log det (1+h)).        (so that ∫ exp(−rvsM h − rvsQuad h y) dγ(y) = 1)

## G1 Lindeberg replacement (RvsLind*)
P probability measure on V, ∫ x = 0, ∫ ⟪x,a⟫⟪x,b⟫ dP = ⟪a,b⟫, P-a.s. ‖x‖ ≤ K. Forms r ∈ Fin s with S r ⊆ Fin N, h r symmetric,
n ≤ #(S r), and numbers R, L ≥ 0: ∀ᵐ x ∂P, ‖h r x‖ ≤ R; ∀ᵐ (x,y) ∂P⊗P, |⟪x, h r y⟫| ≤ L; ‖h r‖_HS ≤ R (Σ_a ‖h r e_a‖² ≤ R²).
φ : (Fin s → ℝ) → ℝ, C³, ‖iteratedFDeriv ℝ 3 φ‖ ≤ M (and φ bounded, or polynomial growth as needed).
 rvs_lindeberg : |∫ φ(fun r => rvsForm (h r) (S r) x) dP^N − ∫ φ(fun r => rvsForm (h r) (S r) x) dγ^N|
    ≤ C s * M * N * (n⁻² * R^4 + n⁻³ * R^2 * L^2)^(3/4),   C s depends on s only.
 Steps: (a) hybrid laws μ_k (first k coordinates Gaussian); telescoping sum over k. (b) for fixed other coordinates each form is
 affine in x_k: form = a_r + ⟪x_k, b_r⟫, b_r = (#S r)⁻¹ Σ_{j∈S r, j≠k} h r x_j (0 if k ∉ S r). (c) Taylor to order 2: the terms of order
 0, 1, 2 have equal expectations under P and γ (mean 0, covariance 1). (d) remainder ≤ (M/6)(∫‖(⟪x_k,b_r⟫)_r‖³ under P and γ).
 (e) fourth moment: E⟪x_k,b_r⟫⁴ ≤ C(n⁻²R⁴ + n⁻³R²L²): conditionally on x_k the summands ⟪h x_k, x_j⟫ are independent and centred, so
 E(Σ)⁴ ≤ 3(Σ var)² + Σ E(·)⁴; var ≤ ‖h x_k‖² (≤ R² under P, second moment ≤ 3R⁴ under γ); one-term fourth moment ≤ R²L² for two marks
 P, ≤ 9R⁴ (C R⁴) if one or both are Gaussian. (f) Hölder 3/4.
 rvs_diag : ∫ (rvsForm h univ x − rvsQuad h (N^{-1/2} Σ x_i))² dγ^N ≤ ‖h‖_HS² / N; the law of N^{-1/2} Σ_{i∈S} x_i/… is Gaussian.

## G2 finite-rank approximation (RvsFin*)
(Ω, μ) probability space on a countably generated (standard Borel) space, H : Ω → Ω → ℝ measurable, symmetric, bounded by L,
∫ H(z,w) dμ(w) = 0 for all z, ∫ H(z,w)² dμ(w) ≤ R² for all z.
 rvs_finite_rank : ∀ ε > 0, ∃ m, ∃ e : Ω → V (measurable, bounded), ∃ h symmetric, with ∫ e = 0, ∫ ⟪e,a⟫⟪e,b⟫ dμ = ⟪a,b⟫,
   ∫∫ (H(z,w) − ⟪e z, h (e w)⟫)² ≤ ε², ∀ᵐ z, ‖h (e z)‖ ≤ R, ∀ᵐ z, ∀ᵐ w, |⟪e z, h (e w)⟫| ≤ L. For finitely many kernels H_r the same m, e.
 Steps: averages over the cells of `countablePartition`-type finite partitions (conditional expectation in both variables), Jensen,
 L² martingale convergence; then an orthonormal basis of the centred simple functions of the partition.
 rvs_pair_l2 : for pairs, ∫ (½ n⁻¹ Σ_{i≠j∈S} K(Z_i,Z_j))² dμ^N ≤ ½ ∫∫K² (K symmetric centred).

## G3 Gaussian algebra (RvsGau*)
h symmetric on V, ‖h‖ ≤ 1/8; p ∈ [0,1]; hp := p h (1 + (1−p) h)⁻¹; W, W₁ independent with law γ, U := √p W + √(1−p) W₁.
 rvs_gauss_one : ∫ exp(−rvsM h − rvsQuad h y) dγ = 1.
 rvs_gauss_cond : ∀ w, ∫ exp(−rvsM h − rvsQuad h (√p w + √(1−p) y)) dγ(y) = exp(−rvsM hp − rvsQuad hp w).
 rvs_gauss_four : ∫ exp(−rvsM h − rvsQuad h y)^4 dγ ≤ exp(C ‖h‖_HS²), C absolute; the same for hp.
 rvs_gauss_law : charFun of rvsQuad h under γ = ∏ over eigenvalues; if ‖h_N‖ → 0, ‖h_N‖_HS² → v then rvsQuad h_N → N(0, v/2) in law,
   rvsM h_N → v/4; if ‖h_N‖_HS → ∞ (and ‖h_N‖ ≤ 1/8) then exp(−rvsM h_N − rvsQuad h_N) → 0 in probability.
 Steps: diagonalisation (`IsSymmetric.eigenvectorBasis`), invariance of γ, product of one-dimensional integrals
 ∫ exp(−(λ/2) x² + b x) dN(0,1) = (1+λ)^(-1/2) exp(b²/(2(1+λ))).

## G4 truncation functions (RvsTrunc)
 rvs_trunc : ∃ C, ∀ A ≥ 1, ∃ g : ℝ → ℝ, C^∞, monotone, 0 ≤ g x ≤ exp x, g x = exp x if exp x ≤ A, g constant for exp x ≥ 2A (g ≤ 2A),
   |g^(k)| ≤ C A for k ≤ 3.
 Products of two such functions as test functions on ℝ² or ℝ³, third derivative ≤ C A².

## G5 change of density (RvsDens)
 Probability spaces (Ω_N, G_N), R_N ≥ 0 with ∫ R_N dG_N = 1, F_N = R_N G_N; 𝓕_N ⊆ sub-σ-algebra.
 rvs_l1 : V_N ≥ 0 measurable, ∫ V_N dG_N → 1, and ∀ ε > 0, F_N{|V_N − R_N| > ε R_N} → 0. Then ∫ |V_N − R_N| dG_N → 0.
 rvs_tv : marginal of F_N and G_N under the projection to the first k marks: tvDistPaper = ∫ (1 − E[R_N | 𝓕_N])₊ dG_N.
 rvs_tv_limit : if ∫ |V_N − R_N| → 0 and ∫ |E[V_N|𝓕_N] − Y_N| → 0 then |tv − ∫ (1 − Y_N)₊ dG_N| → 0.

## G6 value of the limit (RvsNormal)
 rvs_normal_value : ∫ (1 − exp(−a² − √2 a x))₊ dN(0,1)(x) = 2Φ(a/√2) − 1 for a ≥ 0.
 rvs_normal_limit : Y_N ≥ 0, Y_N → exp(−a² − ξ), ξ ~ N(0,2a²), in law ⇒ ∫ (1−Y_N)₊ → 2Φ(a/√2) − 1; if Y_N → 0 in probability the limit is 1.
 rvs_subseq : a real sequence indexed by (N, t, k) tends uniformly to 0 if along every choice of sequences some subsequence tends to 0.

## G7 assembly (RvsMain), after G1–G6
 For kernels H = 𝒞_N on (Phase, μ_N) with ‖h‖_op ≤ 1/8, R² ≤ C(1+log N)^C, L ≤ N^{1/2}(1+log N)^C, k ≥ N/log N:
 E V₁ → 1 and E|E(V₁|𝓕_k) − V|² → 0 (two copies with common first k marks: N+(N−k) marks, three forms), then G5, G6.
