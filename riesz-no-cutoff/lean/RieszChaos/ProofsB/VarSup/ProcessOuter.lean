module

public import RieszChaos.ProofsB.VarSup.ProcessOuterAbs
public import RieszChaos.ProofsB.VarSup.ProcessOuterProjection
public import RieszChaos.ProofsB.VarSup.ProcessOuterRad
public import RieszChaos.ProofsB.VarSup.ProcessOuterSchur
public import RieszChaos.ProofsB.VarSup.ProcessOuterTriple
public import RieszChaos.ProofsB.VarSup.ProcessOuterData
public import RieszChaos.ProofsB.IndDbFinal
public import RieszChaos.ProofsB.VarSup.ProcessOuterScaling

/-! # The sharp outer-force estimate for the short proof (TeX 900–912) -/

@[expose] public section
namespace RieszChaos.ProofsB
open MeasureTheory Set
open scoped ENNReal

variable {α T d : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ}
  {Φ : ℝ → ℝ → Phase → Phase}

theorem varSup_outer (hf : BaseProfile α T f) (hα : IsRieszExponent α)
    (hχ : SmoothCutoff χ) (hΦ : IsVlasovFrame α T f Φ)
    (hd : 0 < d) (hd2 : d < 1/2) (had : α ≤ 2-d)
    (h1 : IndM1 α T d χ f Φ) (h3 : IndM3 α T d χ f Φ) : IndOuter α T d χ f Φ := by
  obtain ⟨h₀,hh₀,C₀,_,hc₀⟩ := h1.1
  obtain ⟨h₁,hh₁,C₁,hC₁,hc₁⟩ := h1.2
  obtain ⟨h₂,hh₂,C₂,hC₂,hc₂⟩ := h3.1
  obtain ⟨B,hB,hb⟩ := varSup_outer_rad hf hα hd hd2 had hΦ
  obtain ⟨M,hM,hm⟩ := varSup_outer_schur hf hα hΦ
  let C := 2 * M * C₁ + 3 * C₂ * B
  have hC : 0 ≤ C := by unfold C; positivity
  refine ⟨min (min h₀ h₁) (min h₂ 1),by positivity,C,hC,?_⟩
  intro N hN r h b s hr hrh hh' hb' hb1 hs
  have hh := hr.trans_le hrh
  simp only [le_min_iff] at hh'
  obtain ⟨⟨hu,hv⟩,hw,hz⟩ := hh'
  have hs' : s ∈ profileTimeInterval T := ⟨hs.1,by linarith [hs.2]⟩
  let _ := hf.isProbabilityMeasure_vlasovMeasure hΦ hs'
  obtain ⟨hi,hmeas,⟨D,hD⟩,hj,hk⟩ := varSup_outer_data hf hα hχ hΦ hr hh hs hb'
  let A := C₁ * Real.sqrt h * r ^ d
  let G := C₂ * h ^ (3/2:ℝ) * r ^ (-1 + d)
  have hA : 0 ≤ A := by unfold A; positivity
  have hG : 0 ≤ G := by unfold G; positivity
  obtain ⟨ea,eg,ek⟩ := varSup_outer_scaling (d := d) N hC₁ hC₂ hM hB hr hh hz hb'
  have hq := varSup_outer_projection hf hα hχ hΦ hr hh hs hM (hm s hs' b hb') hi
    (hc₀ r h s hr hrh hu hs) (A := A)
    (by rw [ea]; exact (hc₁ r h s hr hrh hv hs).2.1)
  have ht := varSup_outer_triple hf hα hχ hΦ hr hh hs (A := G)
    (by rw [eg]; exact (hc₂ r h s hr hrh hw hs).2.2) (hb s hs' b hb' hb1)
  obtain ⟨hint,hbd⟩ := varSup_outer_abs hN (vlasovMeasure f s) _ D hmeas hD hj hk
    (mul_nonneg hM hA) (mul_nonneg hG (by positivity)) hq ht
  exact ⟨hint,hbd.trans ek⟩

end RieszChaos.ProofsB
