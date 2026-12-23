module

public import VPFPChaos.Limit.DualDuhamel

/-! # Time continuity of `∇_v P_τ G` up to `τ = 0` for a test function `G`

From the commutation formula `ζ·∇_v P_τ G = τ P_τ(D_x G ζ) + P_τ(D_v G ζ)`. -/

@[expose] public section

namespace VPFPChaos
open CoulombCutoff MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

/-- Time continuity, up to `τ = 0`, of a component of `∇_v P_τ G` for a test function `G`. -/
theorem dd_inner_e_continuousOn (I : Interaction) {G : Phase → ℝ} (hG : IsPhaseTest I.geom G) (z : Phase) (ζ : Pos) :
    ContinuousOn (fun τ => inner ℝ ζ (gradient (fun v => Pfree I.σ τ G (z.1, v)) z.2)) (Ici 0) := by
  have hGc : ContDiff ℝ (⊤ : ℕ∞) G := hG.1
  have hGS : PhaseSmooth G := phaseSmooth_of_test hG
  have hPc : ∀ g : Phase → ℝ, Continuous g → (∃ C : ℝ, ∀ w, |g w| ≤ C) →
      ContinuousOn (fun τ => Pfree I.σ τ g z) (Ici 0) := fun g hg hC' => by
    obtain ⟨C, hC⟩ := hC'
    exact (Pfree_time_continuous I.σ_pos hg hC z).1
  have hbd : ∀ s : Phase, ∃ C : ℝ, ∀ w, |fderiv ℝ G w s| ≤ C := fun s => by
    obtain ⟨C, hC⟩ := phaseSmooth_fderiv_bound hGS
    refine ⟨C * ‖s‖, fun w => ?_⟩
    rw [← Real.norm_eq_abs]
    refine ((fderiv ℝ G w).le_opNorm s).trans (mul_le_mul_of_nonneg_right (hC w) (norm_nonneg _))
  have hct : ∀ s : Phase, Continuous fun w => fderiv ℝ G w s := fun s =>
    (hGc.continuous_fderiv (by simp)).clm_apply continuous_const
  have hE : ContinuousOn (fun τ => τ * Pfree I.σ τ (fun w => fderiv ℝ G w (ContinuousLinearMap.inl ℝ Pos Pos ζ)) z
      + Pfree I.σ τ (fun w => fderiv ℝ G w (ContinuousLinearMap.inr ℝ Pos Pos ζ)) z) (Ici 0) :=
    (continuousOn_id.mul (hPc _ (hct _) (hbd _))).add (hPc _ (hct _) (hbd _))
  refine hE.congr fun τ hτ => ?_
  rcases (Set.mem_Ici.1 hτ).eq_or_lt with h0 | hpos
  · subst h0
    simp only [Pfree_zero, zero_mul, zero_add]
    rw [dd_inner_grad, slice_fderiv _ (hGc.differentiable (by simp))]
  · have hk := gam_integrable_gen I.σ_pos hpos
    simp only [dd_inner_grad]
    rw [Pfree_fderiv_v I.σ_pos hpos hGS, Pfree_eq_phaseAvg I.σ_pos hpos, Pfree_eq_phaseAvg I.σ_pos hpos]
    obtain ⟨C1, hC1⟩ := hbd (ContinuousLinearMap.inl ℝ Pos Pos ζ)
    obtain ⟨C2, hC2⟩ := hbd (ContinuousLinearMap.inr ℝ Pos Pos ζ)
    have h1 := dd_integrable_phase hk (hct (ContinuousLinearMap.inl ℝ Pos Pos ζ)) hC1 (phaseShear τ) z
    have h2 := dd_integrable_phase hk (hct (ContinuousLinearMap.inr ℝ Pos Pos ζ)) hC2 (phaseShear τ) z
    simp only [dd_shear_inr, map_add, map_smul, phaseAvg, smul_eq_mul]
    rw [← integral_const_mul, ← integral_add (h1.const_mul τ) h2]
    refine integral_congr_ae (ae_of_all _ fun q => ?_)
    simp only
    ring

end VPFPChaos
