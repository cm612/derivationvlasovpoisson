module

public import RieszChaos.ProofsB.Cut.OuterAnnulusMean
public import RieszChaos.ProofsB.Cut.OuterAnnulusAction
public import RieszChaos.ProofsB.Cut.OuterAnnulusLag
public import RieszChaos.ProofsB.IndDResid

@[expose] public section
namespace RieszChaos.ProofsB
open Set MeasureTheory

lemma cut_outer_annulus_force_eq {N : ℕ} (α : ℝ) (f : ℝ → Phase → ℝ) (T h : ℝ)
    (χ : ℝ → ℝ) (a r : ℝ) (Φ : ℝ → ℝ → Phase → Phase) (s : ℝ) (Z : Config N) (i j : Fin N)
    (hsym : ∀ (t : ℝ) (z z' : Phase), bKernel (cut_annulus_pair α χ a r f) t z z' =
      bKernel (cut_annulus_pair α χ a r f) t z' z) :
    micForcePair α f (micTriKernel T h (bKernel (cut_annulus_pair α χ a r f)) Φ) s Z i j =
      cut_outer_annulus_g T h α χ a r f Φ s (Z i) (Z j) (rieszAcceleration α Z i - rieszField α f s (position (Z i))) +
        cut_outer_annulus_g T h α χ a r f Φ s (Z j) (Z i)
          (rieszAcceleration α Z j - rieszField α f s (position (Z j))) := by
  unfold micForcePair
  have hfun : (fun y : Phase => micTriKernel T h (bKernel (cut_annulus_pair α χ a r f)) Φ s (Z i) y) =
      (fun y : Phase => micTriKernel T h (bKernel (cut_annulus_pair α χ a r f)) Φ s y (Z i)) := by
    funext y
    exact mic_tri_symmetric hsym s (Z i) y
  rw [hfun]
  rfl

/-- **Residual identity (collision-free configurations).** The transport derivative of the
clamped shell average plus the pair average of `β_s` equals `B_N(b̄) + N⁻¹ Σ_{i≠j} g_ij(Δ_i)`. -/
theorem cut_outer_annulus_residual {α T h a r : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    {N : ℕ} {S : ℝ → Config N → Config N} {χ : ℝ → ℝ} {s : ℝ}
    (hα : IsRieszExponent α) (hbase : BaseProfile α T f) (hframe : IsVlasovFrame α T f Φ)
    (hS : IsRieszParticleFlow α S) (hχ : SmoothCutoff χ) (ha : 0 < a) (har : a ≤ r) (hh : 0 < h)
    (hs : s ∈ Set.Icc (0 : ℝ) T) {Z : Config N} (hZ : IsCollisionFree Z) :
    particleTransportDerivative T S (mshPClamp T h (bKernel (cut_annulus_pair α χ a r f)) Φ) s Z +
        pairKernelAverage (bKernel (cut_annulus_pair α χ a r f) s) Z =
      pairKernelAverage (fun z z' => h⁻¹ * cut_outer_annulus_unweighted T h α χ a r f Φ s z z') Z +
        (N : ℝ)⁻¹ * ∑ i : Fin N, ∑ j : Fin N,
          (if i ≠ j then cut_outer_annulus_g T h α χ a r f Φ s (Z i) (Z j)
            (rieszAcceleration α Z i - rieszField α f s (position (Z i))) else 0) := by
  have hs' : s ∈ profileTimeInterval T := ⟨hs.1, by linarith [hs.2]⟩
  rw [ind_transport_clamp_eq hs' Z, (cut_outer_annulus_lag hα hbase hframe hh χ hχ a r ha har hS).2 hs' hZ]
  have hdrift : micTriDrift T h (bKernel (cut_annulus_pair α χ a r f)) Φ s =
      fun z z' => h⁻¹ * cut_outer_annulus_unweighted T h α χ a r f Φ s z z' - bKernel (cut_annulus_pair α χ a r f) s z z' :=
    rfl
  rw [hdrift, indd_pairAvg_sub]
  have hpair := indd_pair_swap (fun i j => cut_outer_annulus_g T h α χ a r f Φ s (Z i) (Z j))
    (fun i => rieszAcceleration α Z i - rieszField α f s (position (Z i)))
  have hforce : (N : ℝ)⁻¹ * ∑ i : Fin N, ∑ j : Fin N,
      (if i < j then micForcePair α f (micTriKernel T h (bKernel (cut_annulus_pair α χ a r f)) Φ) s Z i j
        else 0) =
      (N : ℝ)⁻¹ * ∑ i : Fin N, ∑ j : Fin N,
        (if i ≠ j then cut_outer_annulus_g T h α χ a r f Φ s (Z i) (Z j)
          (rieszAcceleration α Z i - rieszField α f s (position (Z i))) else 0) := by
    rw [← hpair]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    split_ifs with hij
    · exact cut_outer_annulus_force_eq α f T h χ a r Φ s Z i j
        (fun t z z' => add_comm (cut_annulus_pair α χ a r f t z z') (cut_annulus_pair α χ a r f t z' z))
    · rfl
  rw [hforce]
  ring

end RieszChaos.ProofsB
