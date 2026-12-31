module

public import RieszChaos.Proofs.RegKernelVelocity
public import RieszChaos.ProofsB.Cut.MixJetGrowth

@[expose] public section
namespace RieszChaos.ProofsB

open RieszChaos.Proofs Set
open scoped ContDiff

/-- Velocity score derivatives consume one more derivative of the phase
logarithm and preserve its arbitrarily small power growth. -/
theorem cut_mix_score_jet_from_log (D : CutTrial) (m : ℕ)
    (ha : ∀ N, D.a N = velocityScore (D.F N))
    (hJ : ∀ ε > (0:ℝ), ∃ C : ℝ, 0 ≤ C ∧ ∀ N ≥ 2, ∀ t ∈ profileTimeInterval D.T,
      ContDiff ℝ ((m+1:ℕ) : ℕ∞ω) (Real.log ∘ D.F N t) ∧
      (∀ z, 0 < D.F N t z) ∧
      ∀ i, 1 ≤ i → i ≤ m+1 → ∀ z,
        ‖iteratedFDeriv ℝ i (Real.log ∘ D.F N t) z‖ ≤ C*(N:ℝ)^ε)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N ≥ 2, ∀ t ∈ profileTimeInterval D.T,
      ContDiff ℝ (m : ℕ∞ω) (D.a N t) ∧
      ∀ i, i ≤ m → ∀ z, ‖iteratedFDeriv ℝ i (D.a N t) z‖ ≤ C*(N:ℝ)^ε := by
  let L := rkTheta.comp rkVelRestr
  obtain ⟨C,hC,H⟩ := hJ ε hε
  refine ⟨‖L‖*C,mul_nonneg (norm_nonneg L) hC,?_⟩
  intro N hN t ht
  obtain ⟨hG,hpos,hder⟩ := H N hN t ht
  let G := Real.log ∘ D.F N t
  have hD : ContDiff ℝ (m : ℕ∞ω) (fderiv ℝ G) := hG.fderiv_right (by simp)
  have heq : D.a N t = L ∘ fderiv ℝ G := by
    rw [ha N]
    funext z
    rw [velocityScore_of_pos (D.F N) t z (hpos z), gradient]
    have hline : HasFDerivAt (fun v : Pos => ((z.1,v) : Phase)) rkVel z.2 :=
      hasFDerivAt_prodMk_right z.1 z.2
    have hfd : fderiv ℝ (fun v : Pos => Real.log (D.F N t (z.1,v))) z.2 =
        (fderiv ℝ G z).comp rkVel := by
      change fderiv ℝ (G ∘ (fun v : Pos => ((z.1,v) : Phase))) z.2 = _
      have hd : Differentiable ℝ G := hG.differentiable (by simp)
      exact ((hd z).hasFDerivAt.comp z.2 hline).fderiv
    rw [hfd]
    simp [L,rkTheta_apply,rkVelRestr_apply]
  rw [heq]
  refine ⟨L.contDiff.comp hD,?_⟩
  intro i hi z
  refine (L.norm_iteratedFDeriv_comp_left hD.contDiffAt (by exact_mod_cast hi)).trans ?_
  rw [norm_iteratedFDeriv_fderiv,mul_assoc]
  exact mul_le_mul_of_nonneg_left (hder (i+1) (by omega) (by omega) z) (norm_nonneg L)

end RieszChaos.ProofsB
