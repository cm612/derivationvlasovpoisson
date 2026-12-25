module

public import RieszChaos.Proofs.TbLink3

/-! # The exact (J_t) matrix in unnormalised parameter coordinates -/

@[expose] public section
namespace RieszChaos
open MeasureTheory Set
open scoped InnerProductSpace RealInnerProductSpace

noncomputable def infoGram_bumpLp (μ : Measure Phase) [IsFiniteMeasure μ] (m : ℕ) (a : Phase) :
    Lp ℝ 2 μ :=
  smoothBoundedLp μ (centredBump μ m a) (centredBump_isSmoothBounded m a)

theorem infoGram_bumpLp_rescale (μ : Measure Phase) [IsFiniteMeasure μ] (m : ℕ) (a : Phase)
    (h : 0 < tbDen μ m a) :
    infoGram_bumpLp μ m a = Real.sqrt (tbDen μ m a) • tbNormLp μ m a := by
  have hs := (Real.sqrt_pos.mpr h).ne'
  rw [tbNormLp,smul_smul,mul_inv_cancel₀ hs,one_smul]
  rfl

/-- Centring the two bumps leaves the kernel entry unchanged, since both
kernel marginals vanish. This uses the very same bumps as the parameter law. -/
theorem infoGram_centered_entry {T : ℝ} {f : ℝ → Phase → ℝ}
    [IsFiniteMeasure (vlasovMeasure f 0)]
    (h : PathLossProfile T f) (D : LinearisedPropagatorData 2 T f)
    {t : ℝ} (ht : t ∈ profileTimeInterval T) (ht0 : 0 ≤ t)
    (m : ℕ) (a b : Phase)
    (ha : 0 < tbDen (vlasovMeasure f 0) m a) (hb : 0 < tbDen (vlasovMeasure f 0) m b) :
    ⟪infoGram_bumpLp (vlasovMeasure f 0) m a, J_t D.Tfam t
      (infoGram_bumpLp (vlasovMeasure f 0) m b)⟫_ℝ = tbEntry D m t a b := by
  rw [infoGram_bumpLp_rescale _ m a ha,infoGram_bumpLp_rescale _ m b hb,
    map_smul,real_inner_smul_left,real_inner_smul_right,tb_link h D ht ht0]
  field_simp [(Real.sqrt_pos.mpr ha).ne', (Real.sqrt_pos.mpr hb).ne']

end RieszChaos
