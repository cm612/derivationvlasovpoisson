module

public import RieszChaos.ProofsB.InfoGram.ShortOperatorCutoff

/-! # The true uncut generator is norm continuous on the exact short interval -/

@[expose] public section
namespace RieszChaos.ProofsB
open Set MeasureTheory

/-- Approximate the singular generator uniformly by continuous
regularized operators, then remove the regularization by the exact
omitted-core Schur estimate. -/
theorem infoGram_short_operator_continuity {T : ℝ} {f : ℝ→Phase→ℝ}
    {Φ : ℝ→ℝ→Phase→Phase} (hf : SoftProfileCoulomb T f) (H : SoftVlasovFrameFields T f Φ)
    (hT : 0<T) {F B : ℝ} (hF : 0≤F) (hB : 0≤B)
    (hρ : ∀ s∈softTimeInterval T,∀ x,|spatialDensity f s x|≤F)
    (hψ : ∀ s∈softTimeInterval T,∀ p,‖velocityScore f s p‖≤B)
    {A : ℝ→(Lp ℝ 2 (vlasovMeasure f 0) →L[ℝ] Lp ℝ 2 (vlasovMeasure f 0))}
    (hA : ∀ t∈softTimeInterval T,RepresentsIntegralOperator (pulledBackKernel 2 f Φ t) (A t)) :
    ContinuousOn A (softTimeInterval T) := by
  obtain ⟨χ,hχ⟩ := exists_smoothCutoff
  let C := 2*B*F*(∫ z in Metric.ball (0:Pos) 2, ‖rieszKernel 2 z‖)
  have hC : 0≤C := by
    dsimp [C]
    exact mul_nonneg (by positivity) (integral_nonneg fun _=>norm_nonneg _)
  intro t ht
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  let d := ε/(4*(C+1))
  have hd : 0<d := by dsimp [d]; positivity
  have hsmall : C*d < ε/4 := by
    dsimp [d]
    rw [show C*(ε/(4*(C+1)))=(ε/4)*(C/(C+1)) by
      field_simp [show C+1≠0 by positivity] <;> ring]
    simpa only [mul_one] using mul_lt_mul_of_pos_left
      ((div_lt_one (by positivity : 0<C+1)).mpr (by linarith : C<C+1))
      (show 0<ε/4 by positivity)
  obtain ⟨S,hS⟩ := ecm1_regTR_exists hf H hT hχ hd
  have hcont := ecm1_regTR_continuousOn hf H hT hχ hd hS
  obtain ⟨δ,hδ,hSclose⟩ := Metric.continuousWithinAt_iff.mp (hcont t ht) (ε/2) (by positivity)
  refine ⟨δ,hδ,?_⟩
  have hnear (s : ℝ) (hs : s∈softTimeInterval T) : dist (A s) (S s) ≤ C*d := by
    rw [dist_eq_norm]
    have h := infoGram_short_operator_cutoff hf H hT hχ hd hF hB hs (hρ s hs) (hψ s hs)
      (hA s hs) (hS s hs)
    rw [tailBallR_eq d hd] at h
    exact h.trans_eq (by dsimp [C]; ring)
  intro s hs hst
  have h₁ := dist_triangle (A s) (S s) (A t)
  have h₂ := dist_triangle (S s) (S t) (A t)
  have h₃ := hnear s hs
  have h₄ := hnear t ht
  have h₅ := hSclose hs hst
  rw [dist_comm (A t) (S t)] at h₄
  linarith

end RieszChaos.ProofsB
