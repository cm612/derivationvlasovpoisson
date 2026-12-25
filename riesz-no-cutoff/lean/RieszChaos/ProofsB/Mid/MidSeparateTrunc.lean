module

public import RieszChaos.ProofsB.Mid.MidTailCS

@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos MeasureTheory Set
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

/-- N9 separate truncation: the shell source B only sees the
exceptional set of P; the exceptional set of Z multiplies solely T.
The residuals before truncation are E₁=DP+B+T and E₂=DZ−T. -/
theorem mid_separate_trunc {X : Type} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    (E₁ E₂ B T cP cZ : X→ℝ) (EP EZ : Set X)
    (hP : MeasurableSet EP) (hZ : MeasurableSet EZ)
    (hcP : Measurable cP) (hcZ : Measurable cZ)
    (hcP01 : ∀ x,0≤cP x ∧ cP x≤1) (hcZ01 : ∀ x,0≤cZ x ∧ cZ x≤1)
    (hcP1 : ∀ x∉EP,cP x=1) (hcZ1 : ∀ x∉EZ,cZ x=1)
    (hE₁ : Integrable E₁ μ) (hE₂ : Integrable E₂ μ)
    (hBm : AEStronglyMeasurable B μ) (hTm : AEStronglyMeasurable T μ)
    (hB : Integrable (fun x=>B x^2) μ) (hT : Integrable (fun x=>T x^2) μ)
    {b t δP δZ : ℝ} (hb : 0≤b) (ht : 0≤t)
    (hB2 : ∫ x,B x^2 ∂μ≤b^2) (hT2 : ∫ x,T x^2 ∂μ≤t^2)
    (hδP : μ.real EP≤δP) (hδZ : μ.real EZ≤δZ) :
    let R (x : X) := cP x*E₁ x+cZ x*E₂ x+(1-cP x)*B x+(cZ x-cP x)*T x
    Integrable R μ ∧ ∫ x,|R x| ∂μ≤
      (∫ x,|E₁ x| ∂μ)+(∫ x,|E₂ x| ∂μ)+b*Real.sqrt δP+t*Real.sqrt δP+t*Real.sqrt δZ := by
  intro R
  let IP := EP.indicator (fun _ : X=>(1:ℝ))
  let IZ := EZ.indicator (fun _ : X=>(1:ℝ))
  obtain ⟨hBP,bBP⟩ := mid_tail_cs B hB EP hP hb hB2 hδP
  obtain ⟨hTP,bTP⟩ := mid_tail_cs T hT EP hP ht hT2 hδP
  obtain ⟨hTZ,bTZ⟩ := mid_tail_cs T hT EZ hZ ht hT2 hδZ
  have hp0 (x : X) : 0≤IP x := indicator_nonneg (fun _ _=>zero_le_one) _
  have hz0 (x : X) : 0≤IZ x := indicator_nonneg (fun _ _=>zero_le_one) _
  have hp (x : X) : |1-cP x|≤IP x := by
    by_cases hx:x∈EP
    · rw [show IP x=1 by simp [IP,hx],abs_of_nonneg (by linarith [(hcP01 x).2])]
      linarith [(hcP01 x).1]
    · simp [IP,hx,hcP1 x hx]
  have ht' (x : X) : |cZ x-cP x|≤IP x+IZ x := by
    have h1 : |cZ x-cP x|≤1 := abs_le.mpr ⟨by linarith [(hcZ01 x).1,(hcP01 x).2],by linarith [(hcZ01 x).2,(hcP01 x).1]⟩
    by_cases hx:x∈EP <;> by_cases hy:x∈EZ
    · simp [IP,IZ,hx,hy]; linarith
    · simpa [IP,IZ,hx,hy] using h1
    · simpa [IP,IZ,hx,hy] using h1
    · simp [IP,IZ,hx,hy,hcP1 x hx,hcZ1 x hy]
  have hpt (x : X) : |R x|≤|E₁ x|+|E₂ x|+IP x*|B x|+IP x*|T x|+IZ x*|T x| := by
    have H1 := abs_add_le (cP x*E₁ x+cZ x*E₂ x+(1-cP x)*B x) ((cZ x-cP x)*T x)
    have H2 := abs_add_le (cP x*E₁ x+cZ x*E₂ x) ((1-cP x)*B x)
    have H3 := abs_add_le (cP x*E₁ x) (cZ x*E₂ x)
    have H4 : |cP x*E₁ x|≤|E₁ x| := by
      rw [abs_mul,abs_of_nonneg (hcP01 x).1]
      exact (mul_le_mul_of_nonneg_right (hcP01 x).2 (abs_nonneg _)).trans_eq (one_mul _)
    have H5 : |cZ x*E₂ x|≤|E₂ x| := by
      rw [abs_mul,abs_of_nonneg (hcZ01 x).1]
      exact (mul_le_mul_of_nonneg_right (hcZ01 x).2 (abs_nonneg _)).trans_eq (one_mul _)
    have H6 := mul_le_mul_of_nonneg_right (hp x) (abs_nonneg (B x))
    have H7 := mul_le_mul_of_nonneg_right (ht' x) (abs_nonneg (T x))
    rw [←abs_mul] at H6 H7
    unfold R
    nlinarith only [H1,H2,H3,H4,H5,H6,H7]
  have hdom : Integrable (fun x=>|E₁ x|+|E₂ x|+IP x*|B x|+IP x*|T x|+IZ x*|T x|) μ :=
    (((hE₁.abs.add hE₂.abs).add hBP).add hTP).add hTZ
  have hRm : AEStronglyMeasurable R μ :=
    (((hcP.aestronglyMeasurable.mul hE₁.aestronglyMeasurable).add
      (hcZ.aestronglyMeasurable.mul hE₂.aestronglyMeasurable)).add
      ((measurable_const.sub hcP).aestronglyMeasurable.mul hBm)).add
      ((hcZ.sub hcP).aestronglyMeasurable.mul hTm)
  have hRI : Integrable R μ := hdom.mono' hRm (ae_of_all _ fun x=>by rw [Real.norm_eq_abs]; exact hpt x)
  refine ⟨hRI,?_⟩
  have H := integral_mono hRI.abs hdom hpt
  change (∫ x,|R x| ∂μ)≤∫ x,(((((fun y=>|E₁ y|)+(fun y=>|E₂ y|))+(fun y=>IP y*|B y|))+(fun y=>IP y*|T y|))+(fun y=>IZ y*|T y|)) x ∂μ at H
  rw [integral_add' (((hE₁.abs.add hE₂.abs).add hBP).add hTP) hTZ,
      integral_add' ((hE₁.abs.add hE₂.abs).add hBP) hTP,integral_add' (hE₁.abs.add hE₂.abs) hBP,
      integral_add' hE₁.abs hE₂.abs] at H
  linarith

end RieszChaos.ProofsB
