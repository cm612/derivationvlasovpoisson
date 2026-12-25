module

public import RieszChaos.ProofsB.InfoGram.CenteredFrame
public import RieszChaos.ProofsB.InfoGram.CommonFrame
public import RieszChaos.ProofsB.InfoGram.CenteredSchatten

/-! # Uniform spectral bounds for the actual grid of centred bumps -/

@[expose] public section
namespace RieszChaos
open MeasureTheory Set Metric
open scoped InnerProductSpace RealInnerProductSpace

/-- A uniform lower density on an outer reserve and two-sided density on
the bump box bound both the initial and transported score Gram matrices. -/
theorem infoGram_grid_spectral {T : ℝ} {f : ℝ → Phase → ℝ}
    (h : PathLossProfile T f) (R : ℝ) (hR : 0 ≤ R) {m : ℕ} (hm : 1 ≤ m)
    (F f₀ : ℝ) (hF : 0 < F) (hf₀ : 0 < f₀)
    (hupper : ∀ q ∈ closedBall (0:Phase) (2*R+5), f 0 q ≤ F)
    (hlow : ∀ q ∈ closedBall (0:Phase) (2*R+7), f₀ ≤ f 0 q) :
    letI : IsProbabilityMeasure (vlasovMeasure f 0) := h.isProbabilityMeasure_vlasovMeasure_zero
    ∀ (U : Lp ℝ 2 (vlasovMeasure f 0) →L[ℝ] Lp ℝ 2 (vlasovMeasure f 0)), ‖U-1‖ ≤ 1/2 →
      let b := fun i => infoGram_bumpLp (vlasovMeasure f 0) m (tbCen R m i)
      let c := f₀*((1/2:ℝ)^3*tbW)^2*(f₀*tbW^2/4096)/4
      let C := 9*(F*tbW^2/64)/4
      matrixSpectralBounds c C (fun i j => ⟪b i,b j⟫_ℝ) ∧
      matrixSpectralBounds c C (fun i j => ⟪U (b i),U (b j)⟫_ℝ) := by
  letI : IsProbabilityMeasure (vlasovMeasure f 0) := h.isProbabilityMeasure_vlasovMeasure_zero
  intro U hU
  dsimp only
  let μ := vlasovMeasure f 0
  let d := f₀*tbW^2/4096
  let D := F*tbW^2/64
  let k := f₀*((1/2:ℝ)^3*tbW)^2
  have hk : 0 < k := by dsimp [k]; have := tbW_pos; positivity
  have hd : 0 < d := by dsimp [d]; have := tbW_pos; positivity
  have hD : 0 < D := by dsimp [D]; have := tbW_pos; positivity
  have hlow' : ∀ q ∈ closedBall (0:Phase) (2*R+5), f₀ ≤ f 0 q :=
    fun q hq => hlow q (closedBall_subset_closedBall (by linarith) hq)
  have hbound (i : Fin (Fintype.card {x // x ∈ tbCentres R m})) :
      d ≤ tbDen μ m (tbCen R m i) ∧ tbDen μ m (tbCen R m i) ≤ D := by
    have hC := tb_centres_mem_ball hR hm (tbCen_mem R m i)
    exact ⟨tb_bumpSq_lower h hR hf₀ hlow' hm hC,tb_bumpSq_upper h hR hF.le hupper hm hC⟩
  have hpos (i : Fin (Fintype.card {x // x ∈ tbCentres R m})) :
      0 < tbDen μ m (tbCen R m i) := hd.trans_le (hbound i).1
  have hmass := tb_sum_w_le hR hm hf₀ hlow hpos
  have hmass' : ∑ i, (bumpMass μ m (tbCen R m i))^2 /
      (∫ z, (bumpAt m (tbCen R m i) z)^2 ∂μ) ≤ 1-k := by
    have he (i : Fin (Fintype.card {x // x ∈ tbCentres R m})) :
        (tbW' μ m (tbCen R m i))^2 = (bumpMass μ m (tbCen R m i))^2 /
          (∫ z, (bumpAt m (tbCen R m i) z)^2 ∂μ) := by
      rw [tbW',div_pow,Real.sq_sqrt (hpos i).le]
      rfl
    change ∑ i, (tbW' μ m (tbCen R m i))^2 ≤ 1-k at hmass
    simpa only [he] using hmass
  have hinit := infoGram_centered_frame (μ := μ) m (tbCen R m) d D (1-k) hd (by linarith)
    (fun i j hij => tb_bump_support_disjoint (by omega)
      (tb_centres_sep (by omega) (tbCen_mem R m i) (tbCen_mem R m j)
        (fun he => hij (tbCen_injective R m he))))
    (fun i => (hbound i).1) (fun i => (hbound i).2) hmass'
  let b := fun i => infoGram_bumpLp μ m (tbCen R m i)
  have hGram : matrixSpectralBounds (k*d) D (fun i j => ⟪b i,b j⟫_ℝ) := by
    rw [show 1-(1-k) = k by ring] at hinit
    simpa only [b,infoGram_bumpLp,smoothBoundedLp_inner] using hinit
  change matrixSpectralBounds (k*d/4) (9*D/4) (fun i j => ⟪b i,b j⟫_ℝ) ∧ _
  refine ⟨?_,infoGram_common_frame b U hU hGram⟩
  constructor
  · intro v
    simpa only [matrixQuad_smul_one] using
      (mul_le_mul_of_nonneg_right (show k*d/4 ≤ k*d by linarith [mul_nonneg hk.le hd.le])
        (Finset.sum_nonneg fun i _ => sq_nonneg (v i))).trans (by
          simpa only [matrixQuad_smul_one] using hGram.1 v)
  · intro v
    simpa only [matrixQuad_smul_one] using
      (show matrixQuad (fun i j => ⟪b i,b j⟫_ℝ) v ≤ D*∑ i, (v i)^2 by
        simpa only [matrixQuad_smul_one] using hGram.2 v).trans
        (mul_le_mul_of_nonneg_right (show D ≤ 9*D/4 by linarith)
          (Finset.sum_nonneg fun i _ => sq_nonneg (v i)))

end RieszChaos
