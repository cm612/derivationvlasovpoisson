# eq:independent: division between two writers (proof: harness/PLAN-SHORTPROOF.md)
Corrections of the target in ProofsB/IndADefs.lean (contains sorry: do not import; copy): hypothesis 0 < d (at d = 0 the weighted gradient bound has a logarithm), and s ∈ Set.Icc 0 T (M1-M3 are stated there). Everything else as in that file.
Finished: inda_A0, inda_A2, inda_A3, inda_schur, inda_pi_integral_zero, inda_productLaw_eq (IndA0, IndA2, IndA3, IndS, IndAPi); indb_* (IndBInputs, IndBPair: pair marginal, bounded spatial density, integrability of |x|^(-α)); ind_* (IndInt, IndIntDeriv).

Common definitions (file IndDDefs.lean, written by writer D1 at once, no sorry; D2 imports it):
 ind_g  : for p = micTriKernel T h β Φ s, z z' : the continuous linear functional  w ↦ fderiv ℝ (fun y : Phase => p y z') z (0, w)  on Pos (norm = shlGrad)
 ind_Kin b x = if ‖x‖ ≤ b then rieszKernel α x else 0 ;  ind_Kout b x = rieszKernel α x - ind_Kin b x
 ind_kin b s z z''  = ind_Kin b (position z - position z'') - ∫ w, ind_Kin b (position z - position w) ∂μ ; ind_kout likewise ; μ = vlasovMeasure f s
 IndM1, IndM2, IndM3 (copied from IndADefs), the corrected target as a Prop IndTarget.

D1 (files IndD*.lean, prefix indd_): IndDDefs; the algebra; (0), (1), (2), (3a); final assembly ind_independent_thm, taking D2's result as explicit hypothesis IndOuter:
IndOuter: ∃ h₀>0, C≥0, ∀ N≥2, r h b s (0<r≤h≤h₀, 0<b≤1, s∈[0,T]):
  ∫ Z, |((N:ℝ)⁻¹)^2 * ∑ i, ∑ j, ∑ k, if i≠j ∧ j≠k ∧ i≠k then ind_g (Z i) (Z j) (ind_kout b s (Z i) (Z k)) else 0| ∂productLaw f s N
   ≤ C·( h^(-1/2) r^d + N^(-1/2) h^(3/2) r^(-1+d) b^(-1/2+d) )     (with integrability of the integrand).
D2 (files IndE*.lean, prefix inde_): IndOuter, from IndM1 (L² bound) and IndM3 (L² bound of the gradient): steps (3b), (3c).

Facts which were reported as missing but exist:
 - centring of the time averages: mic_tri_centre_first (MicShellP.lean) proves it for micTriKernel through Φ_{s+u,s} = Φ_{s+u,0}∘Φ_{0,s} and pushes_measure; the same proof with weight 1 gives it for shlHint and micTriDrift. The shell kernel is separately centred: msh_shell_separatelyCentred.
 - centring of ind_g in z': differentiate ∫ p(z,z') dμ(z') = 0 in the velocity of z (hasFDerivAt_integral_of_dominated_of_fderiv_le; the derivative of p is bounded for fixed r, h: ind_micTri_fderiv_le).
 - integration by parts in the velocity: Proofs/BeApplyIBP.lean:58 and ProofsB/Centering.lean:66 use integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable; velocityScore f s z · f s z = ∇_v f s z.
 - ind_kout is centred in z'' by definition and bounded by 2 b^(-α).
