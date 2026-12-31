module

public import RieszChaos.ProofsB.Cut.OuterAnnulusTruncate

@[expose] public section
namespace RieszChaos.ProofsB

open Set MeasureTheory
open scoped ENNReal

set_option maxHeartbeats 675000 in
theorem cut_outer_clip {α T : ℝ} {f : ℝ → Phase → ℝ} {N : ℕ}
    {S : ℝ → Config N → Config N} (hT : 0 < T) (hS : IsRieszParticleFlow α S)
    {s : ℝ} (hs : s ∈ profileTimeInterval T) (hf : Measurable (f s))
    [IsProbabilityMeasure (productLaw f s N)]
    {P : ConfigObservable N} {Q : ℝ → Phase → Phase → ℝ}
    (hSSC : SmoothSymmetricCorrection T S P) (hI : MicroIntegrable T f S P Q s)
    {Λ : ℝ → ℝ} (hΛc : ContDiff ℝ 1 Λ) (hΛ1 : ∀ x : ℝ, |x| ≤ 1 → deriv Λ x = 1)
    (hΛb : ∀ x : ℝ, |Λ x| ≤ 2) (hΛd : ∀ x : ℝ, 0 ≤ deriv Λ x ∧ deriv Λ x ≤ 1)
    {e C B r η b : ℝ} {l : ℕ} (hl : 1 ≤ l) (hr : 0 < r) (hr₁ : r ≤ 1) (hη : 0 < η)
    (hexp : 1 ≤ b + η*(l:ℝ)/2) (hC : 0 ≤ C) (hB : 0 ≤ B)
    (hBmem : MemLp (pairKernelAverage (Q s)) 2 (productLaw f s N))
    (hBl2 : eLpNorm (pairKernelAverage (Q s)) 2 (productLaw f s N) ≤ ENNReal.ofReal (B*r^b))
    (hM : eLpNorm (P s) (ENNReal.ofReal (2*(l:ℝ))) (productLaw f s N) ≤ ENNReal.ofReal (C*r^η))
    (he : configL1Norm f s (fun X => particleTransportDerivative T S P s X + pairKernelAverage (Q s) X) ≤ e) :
    let P' := micTruncObs Λ (r^(η/2)) P
    (∀ X, |P' s X| ≤ 2*r^(η/2)) ∧
    SmoothSymmetricCorrection T S P' ∧ MicroIntegrable T f S P' Q s ∧
    configL1Norm f s (fun X => particleTransportDerivative T S P' s X + pairKernelAverage (Q s) X)
      ≤ e+B*C^l*r := by
  intro P'
  have hlam : 0 < r^(η/2) := Real.rpow_pos_of_pos hr _
  have hC' : 0 ≤ C*r^η := by positivity
  have hB' : 0 ≤ B*r^b := by positivity
  have hmark := indc_markov (productLaw f s N) (P s) hl hC' hlam hM
  have hpow : r^η = r^(η/2) * r^(η/2) := by
    rw [← Real.rpow_add hr]
    congr 1
    ring
  have hX : (C*r^η/r^(η/2))^(2*l) = ((C*r^(η/2))^l)^2 := by
    have he : C*r^η/r^(η/2) = C*r^(η/2) := by rw [hpow]; field_simp
    rw [he]
    ring
  have hδ : (productLaw f s N {X : Config N | r^(η/2) < |P s X|}).toReal ≤
      ((C*r^(η/2))^l)^2 := by rw [←hX]; exact hmark
  have hmt := mic_trunc_observable hS hT hΛc hΛ1 hΛb hΛd hlam P Q hs hf
    hSSC.toBoundedTransportCorrection.transport hSSC.toBoundedTransportCorrection.measurable hI
    e (B*r^b) (((C*r^(η/2))^l)^2) hB' hBmem hBl2 he hδ
  obtain ⟨_,_,hsup,hI',hres⟩ := hmt
  have hSSC' := msh_trunc_ssc hSSC hΛc hΛb hlam
  refine ⟨hsup,hSSC',hI',hres.trans ?_⟩
  rw [Real.sqrt_sq (pow_nonneg (by positivity : 0 ≤ C*r^(η/2)) _)]
  have hle : r^(b+η/2*(l:ℝ)) ≤ r := by
    have H := Real.rpow_le_rpow_of_exponent_ge hr hr₁
      (show (1:ℝ) ≤ b+η/2*(l:ℝ) by linarith only [hexp])
    simpa only [Real.rpow_one] using H
  refine add_le_add le_rfl ?_
  calc
    _ = B*C^l*r^(b+η/2*(l:ℝ)) := by
      rw [mul_pow,← Real.rpow_natCast (r^(η/2)) l,← Real.rpow_mul hr.le,Real.rpow_add hr]
      ring
    _ ≤ B*C^l*r := mul_le_mul_of_nonneg_left hle (by positivity)

end RieszChaos.ProofsB
