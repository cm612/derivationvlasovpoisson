module

public import RieszChaos.ProofsB.ZeroSub.ZscTraceExtend
public import RieszChaos.ProofsB.ZeroSub.ZscReferenceNorm

/-! # Trace-log perturbation controlled by the common lifted kernel distance -/

@[expose] public section

open MeasureTheory Filter
open scoped ENNReal Topology

namespace RieszChaos.ProofsB

private theorem zsc_trace_lift_measurable {u : Phase → ℝ} {K : Phase → Phase → ℝ}
    (hu : Measurable u) (hK : Measurable (Function.uncurry K)) :
    Measurable (Function.uncurry (fun x y => zsbLift u K (x,y))) :=
  (Real.continuous_sqrt.measurable.comp ((hu.comp measurable_fst).mul
    (hu.comp measurable_snd))).mul hK

/-- Representation on Lebesgue space identifies the kernel norm with the
operator Hilbert–Schmidt norm. -/
theorem zsc_trace_volume_norm {K : Phase → Phase → ℝ} (hKm : Measurable (Function.uncurry K))
    (hK : IsHilbertSchmidtKernel volume K)
    {A : Lp ℝ 2 (volume : Measure Phase) →L[ℝ] Lp ℝ 2 (volume : Measure Phase)}
    (hA : RepresentsIntegralOperator K A) (hh : IsHilbertSchmidt A) :
    eLpNorm (Function.uncurry K) 2 volume = ENNReal.ofReal (hsNorm A hh) := by
  rw [Measure.volume_eq_prod, eLpNorm_eq_eLpNorm' (by norm_num : (2 : ℝ≥0∞) ≠ 0)
    (by norm_num) hKm.aestronglyMeasurable, eLpNorm', ENNReal.toReal_ofNat]
  have he : (∫⁻ p, ‖Function.uncurry K p‖ₑ ^ (2 : ℝ) ∂(volume : Measure Phase).prod volume) =
      ENNReal.ofReal (∫ p, (K p.1 p.2)^2 ∂(volume : Measure Phase).prod volume) := by
    calc
      _ = ∫⁻ p : Phase × Phase, ENNReal.ofReal (Function.uncurry K p ^ 2)
          ∂(volume : Measure Phase).prod volume := by
        apply lintegral_congr
        intro p
        rw [ENNReal.rpow_ofNat, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
          Real.norm_eq_abs, sq_abs]
      _ = _ := (ofReal_integral_eq_lintegral_ofReal hK.integrable_sq
        (Eventually.of_forall fun p => sq_nonneg (K p.1 p.2))).symm
  rw [he, ← krn_hsNorm_sq_eq hK hA hh, ENNReal.ofReal_pow (hsNorm_nonneg _ _),
    ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num

private theorem zsc_trace_lift_mem {u : ℝ → Phase → ℝ} {t : ℝ}
    {K : Phase → Phase → ℝ} (hu : Measurable (u t)) (hu₀ : ∀ z, 0 ≤ u t z)
    (hKm : Measurable (Function.uncurry K)) (hK : IsHilbertSchmidtKernel (vlasovMeasure u t) K) :
    IsHilbertSchmidtKernel volume (fun x y => zsbLift (u t) K (x,y)) := by
  have hl := (zsk_hilbertSchmidtKernel_iff hu hu₀ hKm).mp hK
  have hm := zsc_trace_lift_measurable hu hKm
  rw [IsHilbertSchmidtKernel, memLp_iff_lintegral_rpow_eNorm_lt_top (by norm_num)
    (by norm_num) hm.aestronglyMeasurable, ← Measure.volume_eq_prod]
  simpa only [Function.uncurry, ENNReal.toReal_ofNat, ENNReal.rpow_ofNat] using hl

/-- The difference of trace-log scalars on two density spaces is bounded
by the common Lebesgue kernel distance and the two HS norms. -/
theorem zsc_trace_lift_compare {u v : ℝ → Phase → ℝ} {t s : ℝ}
    {K L : Phase → Phase → ℝ}
    (hu : Measurable (u t)) (hu₀ : ∀ z, 0 ≤ u t z) (hv : Measurable (v s))
    (hv₀ : ∀ z, 0 ≤ v s z)
    (hKm : Measurable (Function.uncurry K)) (hLm : Measurable (Function.uncurry L))
    (hK : IsHilbertSchmidtKernel (vlasovMeasure u t) K)
    (hL : IsHilbertSchmidtKernel (vlasovMeasure v s) L)
    {A : Lp ℝ 2 (vlasovMeasure u t) →L[ℝ] Lp ℝ 2 (vlasovMeasure u t)}
    {B : Lp ℝ 2 (vlasovMeasure v s) →L[ℝ] Lp ℝ 2 (vlasovMeasure v s)}
    (hA : RepresentsIntegralOperator K A) (hB : RepresentsIntegralOperator L B)
    (a : HasSpectralResolution A) (b : HasSpectralResolution B)
    {c r M : ℝ} (hc : 0 < c) (hc₁ : c ≤ 1) (hr : 0 ≤ r)
    (hgapA : ∀ i, c ≤ 1 + a.lam i) (hgapB : ∀ i, c ≤ 1 + b.lam i)
    (hM : hsNorm A (I1.isHilbertSchmidt_of_hasSpectralResolution a) +
      hsNorm B (I1.isHilbertSchmidt_of_hasSpectralResolution b) ≤ M)
    (hnear : eLpNorm (zsbLift (u t) K - zsbLift (v s) L) 2 volume ≤ ENNReal.ofReal r) :
    |m A - m B| ≤ (M / (2*c)) * r := by
  let KA (x y : Phase) := zsbLift (u t) K (x,y)
  let LB (x y : Phase) := zsbLift (v s) L (x,y)
  let A' := zskExtendOperator hu hu₀ A
  let B' := zskExtendOperator hv hv₀ B
  obtain ⟨a', ha, ha', haMass, haNorm, haGap⟩ :=
    zsc_extend_invariants (zskDensityEmbedding hu hu₀) a hc₁ hgapA
  obtain ⟨b', hb, hb', hbMass, hbNorm, hbGap⟩ :=
    zsc_extend_invariants (zskDensityEmbedding hv hv₀) b hc₁ hgapB
  have hKr : RepresentsIntegralOperator KA A' := zsk_extend_represents hu hu₀ hA
  have hLr : RepresentsIntegralOperator LB B' := zsk_extend_represents hv hv₀ hB
  have hKm' : Measurable (Function.uncurry KA) := zsc_trace_lift_measurable hu hKm
  have hLm' : Measurable (Function.uncurry LB) := zsc_trace_lift_measurable hv hLm
  have hKl : IsHilbertSchmidtKernel volume KA := zsc_trace_lift_mem hu hu₀ hKm hK
  have hLl : IsHilbertSchmidtKernel volume LB := zsc_trace_lift_mem hv hv₀ hLm hL
  have hdiff : RepresentsIntegralOperator (LB - KA) (B'-A') :=
    Proofs.pr_represent_sub hLr hKr (krn_section_integrable hLl) (krn_section_integrable hKl)
  have hHS : IsHilbertSchmidt (B'-A') := Proofs.hl_isHilbertSchmidt_sub hb' ha'
  have hDm : Measurable (Function.uncurry (LB - KA)) := hLm'.sub hKm'
  have he := zsc_trace_volume_norm hDm (hLl.sub hKl) hdiff hHS
  have hnorm : hsNorm (B'-A') hHS ≤ r := by
    have hh : eLpNorm (Function.uncurry (LB - KA)) 2 volume ≤ ENNReal.ofReal r := by
      change eLpNorm (zsbLift (v s) L - zsbLift (u t) K) 2 volume ≤ _
      rw [eLpNorm_sub_comm]
      exact hnear
    exact (ENNReal.ofReal_le_ofReal_iff hr).mp (he ▸ hh)
  have hpert := I1.abs_m_sub_le_hsNorm a' b' ha' hb' hHS hc haGap hbGap
  rw [haMass, hbMass, haNorm, hbNorm] at hpert
  refine hpert.trans ?_
  have h₁ := mul_le_mul_of_nonneg_left hM (show 0 ≤ 1 / (2*c) by positivity)
  have hM₀ : 0 ≤ M := (add_nonneg (hsNorm_nonneg _ _) (hsNorm_nonneg _ _)).trans hM
  calc
    _ ≤ (1 / (2*c) * M) * r :=
      mul_le_mul h₁ hnorm (hsNorm_nonneg _ _) (by positivity)
    _ = _ := by ring

#print axioms zsc_trace_lift_measurable
#print axioms zsc_trace_volume_norm
#print axioms zsc_trace_lift_mem
#print axioms zsc_trace_lift_compare

end RieszChaos.ProofsB
