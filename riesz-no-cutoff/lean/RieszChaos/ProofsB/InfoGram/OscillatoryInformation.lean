module

public import RieszChaos.ProofsB.InfoGram.OscillatoryFrobenius
public import RieszChaos.ProofsB.InfoGram.CenteredGap

/-! # The information lower bound in the exact transported-score frame -/

@[expose] public section
namespace RieszChaos
open MeasureTheory Set Metric

/-- The exact unmixed information-gap lower bound under common density,
field and oscillatory score estimates. Its coefficient is independent
of frequency; the threshold of the grid may depend on the profile. -/
theorem infoGram_oscillatory_information :
    ∃ θ : ℝ, 0 < θ ∧ θ < 1/100 ∧
    ∀ {T : ℝ} {f : ℝ → Phase → ℝ} (D : LinearisedPropagatorData 2 T f) (hf : PathLossProfile T f)
      (L CE E δ ε F f₀ : ℝ) (hL : 0 < L) (hCE₀ : 0 ≤ CE) (hE : 0 ≤ E)
      (hδ : 0 < δ) (hε : 0 < ε) (hε' : ε ≤ 1/32) (hδθ : δ ≤ θ)
      (hF : 0 < F) (hf₀ : 0 < f₀) (hlen : 8*Real.pi ≤ L*(2*ε))
      (hCE : ∀ s ∈ profileTimeInterval T, ∀ x : Pos, ‖rieszField 2 f s x‖ ≤ CE)
      (hscore : ∀ s ∈ profileTimeInterval T, ∀ q : Phase,
        ‖L⁻¹ • velocityScore f s q-Real.cos (L*q.2 0) • infoGram_axis‖ ≤ E)
      (hupper : ∀ q ∈ closedBall (0 : Phase) (2*(5+CE)+5), f 0 q ≤ F)
      (hlow : ∀ s ∈ profileTimeInterval T, ∀ q ∈ closedBall (0 : Phase) (2*(5+CE)+5), f₀ ≤ f s q),
    letI : IsFiniteMeasure (vlasovMeasure f 0) := D.finiteMeasure
    ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ t : ℝ, ((Real.log m)^2)⁻¹ ≤ t → t ≤ T → t ≤ 1 →
      2*(δ+CE)*t ≤ θ → 2*E+2*L*(CE+δ)*t ≤ θ → 2*(1+E)*CE*t^2 ≤ 1/64 →
      (AEStronglyMeasurable (fun p : Phase × Phase =>
        J_kernel (pulledBackKernel 2 f D.Φ) t p.1 p.2)
        ((vlasovMeasure f 0).prod (vlasovMeasure f 0))) →
      let v := f₀^2 * (tbW^2*((2*ε)^3/48)^2*(δ/2)^3) / 32
      let c := v*(f₀*tbW^2/4^6)^4/(64^2*(F^2*tbW^4))/(4*Real.log 16)
      (c/4)*L^2*t*Real.log m ≤ matrixHSSq
        (infoGram_bumpMatrix (vlasovMeasure f 0) (5+CE) m
          (tubeOperator D.Tfam D.Ufam TubeOperatorChoice.adjoint t)) := by
  obtain ⟨θ,hθ,hθ',H⟩ := infoGram_oscillatory_frobenius
  refine ⟨θ,hθ,hθ',?_⟩
  intro T f D hf L CE E δ ε F f₀ hL hCE₀ hE hδ hε hε' hδθ hF hf₀ hlen hCE hscore hupper hlow
  letI : IsFiniteMeasure (vlasovMeasure f 0) := D.finiteMeasure
  obtain ⟨m₁,hFrob⟩ := H D hf L CE E δ ε F f₀ hL hCE₀ hE hδ hε hε' hδθ
    hF hf₀ hlen hCE hscore hupper hlow
  let v := f₀^2 * (tbW^2*((2*ε)^3/48)^2*(δ/2)^3)/32
  let c := v*(f₀*tbW^2/4^6)^4/(64^2*(F^2*tbW^4))/(4*Real.log 16)
  have hc : 0 < c := by
    have hw := tbW_pos
    have h16 := Real.log_pos (show (1:ℝ) < 16 by norm_num)
    dsimp [c,v]
    positivity
  obtain ⟨m₂,hGap⟩ := infoGram_centered_gap D hf (5+CE) F f₀ c L (by linarith)
    hF hf₀ hc hL hupper (hlow 0 (tb_zero_mem hf.hT))
  refine ⟨m₁+m₂+2,?_⟩
  intro m hm t ht htT ht₁ hGeom hSmall hErr hJm
  have hmR : 1 < (m:ℝ) := by exact_mod_cast (show 1 < m by omega)
  have ht₀ : 0 < t := (inv_pos.mpr (sq_pos_of_pos (Real.log_pos hmR))).trans_le ht
  exact hGap m (by omega) t ⟨ht₀,htT⟩ ht₁
    (hFrob m (by omega) t ht htT ht₁ hGeom hSmall hErr hJm)

end RieszChaos
