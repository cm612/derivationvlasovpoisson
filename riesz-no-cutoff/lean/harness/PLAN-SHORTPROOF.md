# eq:independent and the short proof: exact plan (TeX 882-943)
Setting: 1<α, 0<d≤2-α, d<1/2, d ≤ 3/20 in the application; μ = vlasovMeasure f s, a probability measure (msh_mass), s ∈ [0,T]; 0<r≤h≤h₀≤1, 0<b≤1.
β = shellSymmetrisedKernel α χ r f, p = micTriKernel T h β Φ s, b̄ = h⁻¹∫_0^h b(u)du, P = mshPClamp T h β Φ.
g(z,z') = ∇_v p(·,z') at z (gradient in the velocity of the first variable, a vector of Pos). K = rieszKernel α, E = rieszField α f s (E = ∫K(x-x')ρ), A_i = N⁻¹Σ_{k≠i}K(x_i-x_k), Δ_i = A_i - E(x_i).

TARGET ind_independent: ∃ h₀>0, C≥0, ∀ N≥2, S (IsRieszParticleFlow α S), r,h,b,s as above:
 configL1Norm f s (Z ↦ particleTransportDerivative T S P s Z + pairKernelAverage (β s) Z)
  ≤ C·( h^(-1/2) r^d + N h² r^d b^(1+d) + N^(-1/2) h^(3/2) r^(-1+d) b^(-1/2+d) ).

Proof. By eq:lag (msh_shell_lag, a.e. Z) and symmetry of p the left side is B_N(b̄) + F, F = N⁻¹ Σ_{i≠j} g_ij·Δ_i  (micTriDrift = -β + b̄; ind_micForcePair_eq).
(0) ‖B_N(b̄)‖_1 ≤ ‖B_N(b̄)‖_2 ≤ ‖b̄‖_(2) ≤ C h^(-1/2) r^d (centred, orthogonality of pairs, M1).
Write Δ_i = N⁻¹Σ_{k≠i} κ(x_i,x_k) - N⁻¹E(x_i), κ(x,x') = K(x-x') - E(x). So F = T0 + T1 + T2:
(1) T0 = -N⁻² Σ_{i≠j} g_ij·E(x_i): ‖T0‖_1 ≤ C‖g‖_(1) ≤ C h² r^d.
(2) T1 = N⁻² Σ_{i≠j} g_ij·κ(x_i,x_j) (k=j): ‖T1‖_1 ≤ sup_i E_j|g_ij|(|K(x_i-x_j)|+C) ≤ C r^d (M3 weighted with ζ = x_i).
(3) T2 = N⁻² Σ_{i,j,k distinct} g_ij·κ(x_i,x_k). Split K = K^in + K^out: K^in = K·1{|x|≤b}, K^out = K·1{|x|>b} (sharp cut is enough); κ^in = K^in - ∫K^in ρ, κ^out likewise: both centred in k.
 (3a) ‖T2^in‖_1 ≤ N ‖g‖_(1) sup_x ∫|κ^in(x,·)|ρ ≤ C N h² r^d b^(3-α) ≤ C N h² r^d b^(1+d).
 (3b) projection q(z_j,z_k) = E_i[g_ij·κ^out(x_i,x_k)]. Integration by parts in v_i (κ^out does not depend on v_i): q = -E_i[p_ij κ^out(x_i,x_k)·ψ_s(z_i)], ψ = ∇_v log f bounded (velocityScore).
   Schur: for fixed j, ‖q(z_j,·)‖_{L²(μ)} ≤ C ‖p(·,z_j)‖_{L²(μ)}·sup∫|κ^out| ≤ C √h r^d. q is centred in j and in k. The sum N⁻²(N-2)Σ_{j≠k} q(z_j,z_k) has L² norm ≤ C‖q‖_{L²(μ²)} ≤ C √h r^d ≤ C h^(-1/2) r^d.
 (3c) remainder m(z_i,z_j,z_k) = g_ij·κ^out(x_i,x_k) - q(z_j,z_k): centred in each variable (in j since E_j g_ij = ∇_v E_j p_ij = 0). Orthogonality of distinct triples: ‖N⁻²Σ_{distinct} m‖_2² ≤ 6 N⁻⁴ N³ ‖m‖_2², so ≤ C N^(-1/2)‖g‖_(2) sup_x(∫|κ^out(x,·)|²)^(1/2), and ∫|K^out|²ρ ≤ C(1+b^(3-2α)) ≤ C b^(-1+2d).

Abstract lemmas (any probability space (X,μ), Measure.pi over Fin N):
 IND-A2: q ∈ L²(μ²), centred in both variables, not symmetric: ‖N⁻¹ Σ_{j≠k} q(z_j,z_k)‖_2² ≤ 2‖q‖_2².
 IND-A3: m ∈ L²(μ³), centred in each variable: ‖N⁻² Σ_{i,j,k distinct} m‖_2² ≤ 6 N⁻¹ ‖m‖_2².
 IND-S: Schur's test for a non-negative kernel with row and column integrals ≤ A.

One shell (IndShell): e = the target; ‖B_N(β_s)‖_2 ≤ ‖β_s‖_(2) ≤ C r^(-1/2+d) (|β| ≤ C r^(-α) on a set of measure C r³); ‖P‖_{2l} ≤ C_l(√h r^d + N⁻¹ r^(-1+d)) (mic_graph_moment_pairKernel, M1); λ = r^(η/2). mic_trunc_observable gives |P̃| ≤ 2 r^(η/2), residual ≤ e + C r^(-1/2+d)·(C_l r^η/r^(η/2))^l ≤ e + C r for l large.
 η: with r ≥ N^(-γ), 1/γ > 1-d, h = r^ξ: N⁻¹ r^(-1+d) ≤ r^(1/γ-1+d), so η = min(ξ/2+d, 1/γ-1+d) > 0.
Sum (IndSum): α < 9-√51 iff 2-α > √51-7. Take √51-7 < d ≤ min(2-α, 3/20), ξ < 2d, γ > 1/(1+d), y as in TeX (eq:affine) with b = N^(-y); shells r = R 2^(-k) down to about N^(-γ). Omitted part: ‖B_N(b_s - b_s^{r_min})‖_1 ≤ C N r_min^(1+d) ≤ C N^(1-(1+d)γ). Σ_k r^η' ≤ C R^η' and O(log N) terms of size N^(-c). The correction of the frozen statement is the finite sum of the P̃. Order of limits: first limsup in N, then R ↓ 0.
