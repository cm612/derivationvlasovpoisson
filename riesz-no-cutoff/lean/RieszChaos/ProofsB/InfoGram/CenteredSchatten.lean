module

public import RieszChaos.Proofs.TbFamily
public import RieszChaos.ProofsB.InfoGram.CenteredEntry

/-! # Dimension-free compression of a Hilbert--Schmidt remainder -/

@[expose] public section
namespace RieszChaos
open MeasureTheory Set Metric
open scoped InnerProductSpace RealInnerProductSpace

/-- The exact centred bumps need not be orthonormal. Their compressed
Hilbert--Schmidt error nevertheless has a bound independent of the grid
dimension, by the normalized family comparison in the tube proof. -/
theorem infoGram_centered_schatten {T : ℝ} {f : ℝ → Phase → ℝ}
    [IsFiniteMeasure (vlasovMeasure f 0)]
    (h : PathLossProfile T f) (R : ℝ) (hR : 0 ≤ R) (F f₀ : ℝ) (hF : 0 < F) (hf₀ : 0 < f₀)
    (hupper : ∀ q ∈ closedBall (0:Phase) (2*R+5), f 0 q ≤ F)
    (hlow : ∀ q ∈ closedBall (0:Phase) (2*R+5), f₀ ≤ f 0 q) :
    ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ (X : Lp ℝ 2 (vlasovMeasure f 0) →L[ℝ] Lp ℝ 2 (vlasovMeasure f 0))
      (hX : IsHilbertSchmidt X),
      ∑ a ∈ tbCentres R m, ∑ b ∈ tbCentres R m,
        (⟪infoGram_bumpLp (vlasovMeasure f 0) m a, X (infoGram_bumpLp (vlasovMeasure f 0) m b)⟫_ℝ)^2 ≤
      (F*tbW^2/64)^2 * hsNormSq X hX := by
  obtain ⟨m₀,_,_,hm₀,_,_,H⟩ := tb_family h R hR
  refine ⟨m₀,?_⟩
  intro m hm X hX
  obtain ⟨l,φ,hφ,_,hon,_,hcomp⟩ := H m hm
  let μ := vlasovMeasure f 0
  let dp := F*tbW^2/64
  have hD (a : Phase) (ha : a ∈ tbCentres R m) : 0 < tbDen μ m a ∧ tbDen μ m a ≤ dp := by
    have hc := tb_centres_mem_ball hR (hm₀.trans hm) ha
    have hlo := tb_bumpSq_lower h hR hf₀ hlow (hm₀.trans hm) hc
    have hhi := tb_bumpSq_upper h hR hF.le hupper (hm₀.trans hm) hc
    have hp : 0 < f₀*tbW^2/4096 := by have := tbW_pos; positivity
    exact ⟨hp.trans_le hlo,hhi⟩
  have hhs : tubeMatrixSqSum X (centredTestFamily μ φ hφ) ≤ hsNormSq X hX := by
    have hh := orthonormal_coe_centredL2 hon
    simpa [tubeMatrixSqSum,matrixSqSum,sq_abs] using hsMatrixSqSum_le_hsNormSq X hX
      (fun i => (centredTestFamily μ φ hφ i : Lp ℝ 2 μ)) hh
  calc
    _ ≤ dp^2 * (∑ a ∈ tbCentres R m, ∑ b ∈ tbCentres R m,
        (⟪tbNormLp μ m a,X (tbNormLp μ m b)⟫_ℝ)^2) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun a ha => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun b hb => ?_
      obtain ⟨ha₀,hda⟩ := hD a ha
      obtain ⟨hb₀,hdb⟩ := hD b hb
      rw [infoGram_bumpLp_rescale _ m a ha₀, infoGram_bumpLp_rescale _ m b hb₀,
        map_smul, real_inner_smul_left, real_inner_smul_right]
      rw [mul_pow,mul_pow,Real.sq_sqrt ha₀.le,Real.sq_sqrt hb₀.le,← mul_assoc]
      exact mul_le_mul_of_nonneg_right
        (by rw [sq]; exact mul_le_mul hda hdb hb₀.le (ha₀.le.trans hda)) (sq_nonneg _)
    _ ≤ dp^2 * hsNormSq X hX := mul_le_mul_of_nonneg_left ((hcomp X).trans hhs) (sq_nonneg _)

end RieszChaos
