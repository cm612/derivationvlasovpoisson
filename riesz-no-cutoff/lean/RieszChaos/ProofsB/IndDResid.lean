module

public import RieszChaos.ProofsB.IndDAlg
public import RieszChaos.ProofsB.IndInt
public import RieszChaos.ProofsB.MshLag

@[expose] public section

/-!
# The residual of `eq:independent` as a sum of `g_ij · Δ_i` (`IndDResid`)

On collision-free configurations (and hence `G_s`-a.e., `ind_int_mshPClamp`):
`D_N P_r + B_N(β_s) = B_N(b̄) + N⁻¹ Σ_{i≠j} g_ij(Δ_i)`, where `b̄ = h⁻¹ shlHint`,
`g_ij = ind_g (z_i) (z_j)` and `Δ_i = 𝔞_i - E_s(x_i)`.
-/

open MeasureTheory Set Filter Topology
open scoped InnerProduct InnerProductSpace

namespace RieszChaos.ProofsB

open RieszChaos RieszChaos.Proofs

/-- The pair average is linear in the kernel. -/
lemma indd_pairAvg_sub {N : ℕ} (P Q : Phase → Phase → ℝ) (Z : Config N) :
    pairKernelAverage (fun z z' => P z z' - Q z z') Z =
      pairKernelAverage P Z - pairKernelAverage Q Z := by
  unfold pairKernelAverage
  rw [← mul_sub, ← Finset.sum_sub_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  split_ifs <;> simp

/-- The velocity-gradient functional of the shell kernel, as a partial derivative of
`shlP` in the first variable (definitional unfolding of `ind_g`). -/
lemma indd_ind_g_apply (T h α : ℝ) (χ : ℝ → ℝ) (r : ℝ) (f : ℝ → Phase → ℝ)
    (Φ : ℝ → ℝ → Phase → Phase) (s : ℝ) (z z' : Phase) (v : Pos) :
    ind_g T h α χ r f Φ s z z' v =
      fderiv ℝ (fun y : Phase => shlP T h α χ r f Φ s y z') z (0, v) := rfl

/-- Symmetry of the force pair term: for `i < j`, `micForcePair = g_ij Δ_i + g_ji Δ_j`. -/
lemma indd_micForcePair_eq_ind_g {N : ℕ} (α : ℝ) (f : ℝ → Phase → ℝ) (T h : ℝ)
    (χ : ℝ → ℝ) (r : ℝ) (Φ : ℝ → ℝ → Phase → Phase) (s : ℝ) (Z : Config N) (i j : Fin N)
    (hsym : ∀ (t : ℝ) (z z' : Phase), shellSymmetrisedKernel α χ r f t z z' =
      shellSymmetrisedKernel α χ r f t z' z) :
    micForcePair α f (micTriKernel T h (shellSymmetrisedKernel α χ r f) Φ) s Z i j =
      ind_g T h α χ r f Φ s (Z i) (Z j) (rieszAcceleration α Z i - rieszField α f s (position (Z i))) +
        ind_g T h α χ r f Φ s (Z j) (Z i)
          (rieszAcceleration α Z j - rieszField α f s (position (Z j))) := by
  unfold micForcePair
  have hfun : (fun y : Phase => micTriKernel T h (shellSymmetrisedKernel α χ r f) Φ s (Z i) y) =
      (fun y : Phase => micTriKernel T h (shellSymmetrisedKernel α χ r f) Φ s y (Z i)) := by
    funext y
    exact mic_tri_symmetric hsym s (Z i) y
  rw [hfun]
  rfl

/-- **Residual identity (collision-free configurations).** The transport derivative of the
clamped shell average plus the pair average of `β_s` equals `B_N(b̄) + N⁻¹ Σ_{i≠j} g_ij(Δ_i)`. -/
theorem indd_residual_cf {α T h r : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    {N : ℕ} {S : ℝ → Config N → Config N} {χ : ℝ → ℝ} {s : ℝ}
    (hα : IsRieszExponent α) (hbase : BaseProfile α T f) (hframe : IsVlasovFrame α T f Φ)
    (hS : IsRieszParticleFlow α S) (hχ : SmoothCutoff χ) (hr : 0 < r) (hh : 0 < h)
    (hs : s ∈ Set.Icc (0 : ℝ) T) {Z : Config N} (hZ : IsCollisionFree Z) :
    particleTransportDerivative T S (mshPClamp T h (shellSymmetrisedKernel α χ r f) Φ) s Z +
        pairKernelAverage (shellSymmetrisedKernel α χ r f s) Z =
      pairKernelAverage (fun z z' => h⁻¹ * shlHint T h α χ r f Φ s z z') Z +
        (N : ℝ)⁻¹ * ∑ i : Fin N, ∑ j : Fin N,
          (if i ≠ j then ind_g T h α χ r f Φ s (Z i) (Z j)
            (rieszAcceleration α Z i - rieszField α f s (position (Z i))) else 0) := by
  have hs' : s ∈ profileTimeInterval T := ⟨hs.1, by linarith [hs.2]⟩
  rw [ind_transport_clamp_eq hs' Z, (msh_shell_lag hα hbase hframe hh χ hχ r hr hS).2 hs' hZ]
  have hdrift : micTriDrift T h (shellSymmetrisedKernel α χ r f) Φ s =
      fun z z' => h⁻¹ * shlHint T h α χ r f Φ s z z' - shellSymmetrisedKernel α χ r f s z z' :=
    rfl
  rw [hdrift, indd_pairAvg_sub]
  have hpair := indd_pair_swap (fun i j => ind_g T h α χ r f Φ s (Z i) (Z j))
    (fun i => rieszAcceleration α Z i - rieszField α f s (position (Z i)))
  have hforce : (N : ℝ)⁻¹ * ∑ i : Fin N, ∑ j : Fin N,
      (if i < j then micForcePair α f (micTriKernel T h (shellSymmetrisedKernel α χ r f) Φ) s Z i j
        else 0) =
      (N : ℝ)⁻¹ * ∑ i : Fin N, ∑ j : Fin N,
        (if i ≠ j then ind_g T h α χ r f Φ s (Z i) (Z j)
          (rieszAcceleration α Z i - rieszField α f s (position (Z i))) else 0) := by
    rw [← hpair]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    split_ifs with hij
    · exact indd_micForcePair_eq_ind_g α f T h χ r Φ s Z i j
        (fun t z z' => mic_shell_symmetric α χ r f t z z')
    · rfl
  rw [hforce]
  ring

end RieszChaos.ProofsB
