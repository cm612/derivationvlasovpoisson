module

public import RieszChaos.ProofsB.VarSup.ProcessCorrected
public import RieszChaos.ProofsB.ECOneParticle
public import RieszChaos.Proofs.Centring

@[expose] public section

namespace RieszChaos.ProofsB

open MeasureTheory Set Filter RieszChaos.Proofs
open scoped ENNReal InnerProductSpace

/-- The mean-zero score-field average tends to zero in (L^1), uniformly
over the observation times. -/
theorem varSup_process_self {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hα : IsRieszExponent α) (hf : BaseProfile α T f) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ s ∈ Icc (0 : ℝ) T,
      Measurable (varSupProcessSelf (n := n) α f s) ∧
      (∫⁻ z : Config n, ENNReal.ofReal |varSupProcessSelf α f s z| ∂productLaw f s n) ≤
        ENNReal.ofReal ε := by
  obtain ⟨Φ, hΦ⟩ := exists_vlasovFrame_proof hf.toC2 hα
  obtain ⟨Bψ, hBψ, hψ⟩ := hf.score_boundedLipschitz.bounded
  obtain ⟨BE, hBE, hE⟩ := hf.field_boundedLipschitz.bounded
  let B := Bψ * BE
  have hB : 0 ≤ B := mul_nonneg hBψ hBE
  obtain ⟨N, hN⟩ := exists_nat_ge (B ^ 2 / ε ^ 2)
  filter_upwards [eventually_ge_atTop (max N 1)] with n hn
  have hn₁ : 1 ≤ n := (le_max_right _ _).trans hn
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (Nat.succ_le_iff.mp hn₁)
  have hnB : B ^ 2 / ε ^ 2 ≤ (n : ℝ) :=
    hN.trans (Nat.cast_le.mpr ((le_max_left _ _).trans hn))
  intro s hs
  have hsP : s ∈ profileTimeInterval T := ⟨hs.1, by linarith [hs.2]⟩
  let μ := vlasovMeasure f s
  let ν := productLaw f s n
  let : IsProbabilityMeasure μ := hf.isProbabilityMeasure_vlasovMeasure hΦ hsP
  let : IsProbabilityMeasure ν := isProbabilityMeasure_productLaw
    (hf.isProbabilityMeasure_vlasovMeasure hΦ hsP)
  let a (x : Phase) := ⟪velocityScore f s x, rieszField α f s (position x)⟫_ℝ
  have hEm := pr_field_measurable hf.toC2 hsP
  have hEm' : Measurable (fun x : Phase => rieszField α f s (position x)) :=
    hEm.comp measurable_fst
  have ham : Measurable a := ((pr_score_continuous hf.toC2 hsP).measurable).inner hEm'
  have hab (x : Phase) : |a x| ≤ B :=
    (abs_real_inner_le_norm _ _).trans
      (mul_le_mul (hψ s hsP x) (hE s hsP x) (norm_nonneg _) hBψ)
  have hmean : (∫ x, a x ∂μ) = 0 :=
    pr_velocity_centring hf.toC2 hsP hEm
      (pr_bounded_weight_integrable hEm (fun x => hE s hsP (x,0)))
  have hmem : MemLp a 2 μ :=
    MemLp.of_bound ham.aestronglyMeasurable B
      (ae_of_all _ fun x => by simpa only [Real.norm_eq_abs] using hab x)
  let F := varSupProcessSelf (n := n) α f s
  have hFm : Measurable F :=
    measurable_const.mul (Finset.measurable_sum Finset.univ fun i _ => ham.comp (measurable_pi_apply i))
  have hFmem : MemLp F 2 ν := by
    change MemLp (fun z : Config n => (n : ℝ)⁻¹ * ∑ i, a (z i))
      2 (Measure.pi fun _ : Fin n => μ)
    exact (memLp_finsetSum Finset.univ fun i _ =>
      hmem.comp_measurePreserving (measurePreserving_eval (fun _ : Fin n => μ) i)).const_mul _
  have hsq : (∫ z, (F z)^2 ∂ν) = (n : ℝ)⁻¹ * ∫ x, (a x)^2 ∂μ :=
    integral_sq_sum_iid (μ := μ) hn₁ ham hB hab hmean
  have ha2 : (∫ x, (a x)^2 ∂μ) ≤ B ^ 2 := by
    have hb (x : Phase) : (a x)^2 ≤ B ^ 2 := by
      rw [← sq_abs (a x)]
      exact pow_le_pow_left₀ (abs_nonneg _) (hab x) _
    have hmono := integral_mono hmem.integrable_sq (integrable_const (B^2)) hb
    simpa only [integral_const, probReal_univ, one_smul] using hmono
  have hFsq : (∫ z, (F z)^2 ∂ν) ≤ ε ^ 2 := by
    rw [hsq]
    refine (mul_le_mul_of_nonneg_left ha2 (inv_nonneg.mpr hnpos.le)).trans ?_
    rw [inv_mul_eq_div]
    exact (div_le_iff₀ hnpos).mpr (by
      rw [mul_comm]
      exact (div_le_iff₀ (sq_pos_of_pos he)).mp hnB)
  refine ⟨hFm, ?_⟩
  have hnn : 0 ≤ ∫ z, (F z)^2 ∂ν := integral_nonneg fun _ => sq_nonneg _
  refine (lintegral_abs_le_sqrt_sq hFm.aemeasurable).trans ?_
  rw [smb_lintegral_ofReal_sq_eq_ofReal_integral_sq hFmem.integrable_sq,
    ENNReal.ofReal_rpow_of_nonneg hnn (by norm_num), ← Real.sqrt_eq_rpow]
  exact ENNReal.ofReal_le_ofReal ((Real.sqrt_le_sqrt hFsq).trans_eq (Real.sqrt_sq he.le))

end RieszChaos.ProofsB
