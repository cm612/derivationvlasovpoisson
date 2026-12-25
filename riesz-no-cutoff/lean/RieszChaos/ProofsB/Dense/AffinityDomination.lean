module

public import RieszChaos.ProofsB.InfoGram.PosteriorFixed

/-! # Hellinger continuity from multiplicative comparisons of measures -/

@[expose] public section
namespace RieszChaos.ProofsB
open MeasureTheory Filter
open scoped ENNReal

private theorem dense_rnDeriv_le_of_domination {Ω : Type*} [MeasurableSpace Ω]
    (lam F G : Measure Ω) [SigmaFinite lam] [IsFiniteMeasure F] [IsFiniteMeasure G]
    {C : ℝ≥0∞} (hF : F ≪ lam) (hG : G ≪ lam) (h : F ≤ C • G) :
    ∀ᵐ z ∂lam, F.rnDeriv lam z ≤ C * G.rnDeriv lam z := by
  refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite (F.measurable_rnDeriv lam) fun s hs _=>?_
  have hf := Measure.withDensity_rnDeriv_eq F lam hF
  have hg := Measure.withDensity_rnDeriv_eq G lam hG
  rw [← withDensity_apply _ hs, hf]
  have H : lam.withDensity (fun z => C * G.rnDeriv lam z) = C • G := by
    calc
      _ = C • lam.withDensity (G.rnDeriv lam) := withDensity_smul C (G.measurable_rnDeriv lam)
      _ = _ := congrArg (fun M : Measure Ω => C • M) hg
  rw [← withDensity_apply _ hs,H]
  exact h s

/-- Under a common positive factor of domination, affinity is dominated
by the same factor, not its square. This works unchanged after mapping
the measures to their observed marginals. -/
theorem dense_affinity_le_of_domination {Ω : Type*} [MeasurableSpace Ω]
    (lam F G P Q : Measure Ω) [SigmaFinite lam] [IsProbabilityMeasure F]
    [IsProbabilityMeasure G] [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hF : F ≪ lam) (hG : G ≪ lam) (hP : P ≪ lam) (hQ : Q ≪ lam)
    (C : ℝ) (hC : 0 ≤ C)
    (hFG : F ≤ ENNReal.ofReal C • G) (hPQ : P ≤ ENNReal.ofReal C • Q) :
    rnAffinityReal lam F P ≤ C * rnAffinityReal lam G Q := by
  have hFin : rnAffinity lam G Q ≤ 1 := by
    have hg := Measure.withDensity_rnDeriv_eq G lam hG
    have hq := Measure.withDensity_rnDeriv_eq Q lam hQ
    have H := infoGram_affinity_withDensity lam (G.measurable_rnDeriv lam) (Q.measurable_rnDeriv lam)
      ((G.rnDeriv_lt_top lam).mono fun _ h=>h.ne) ((Q.rnDeriv_lt_top lam).mono fun _ h=>h.ne)
    rw [hg,hq] at H
    exact H ▸ measureAffinity_le_one
  have hpt : ∀ᵐ z ∂lam,
      ENNReal.ofReal (Real.sqrt ((F.rnDeriv lam z).toReal*(P.rnDeriv lam z).toReal)) ≤
        ENNReal.ofReal C * ENNReal.ofReal (Real.sqrt ((G.rnDeriv lam z).toReal*(Q.rnDeriv lam z).toReal)) := by
    filter_upwards [dense_rnDeriv_le_of_domination lam F G hF hG hFG,
      dense_rnDeriv_le_of_domination lam P Q hP hQ hPQ, G.rnDeriv_lt_top lam,Q.rnDeriv_lt_top lam]
      with z h1 h2 hg hq
    have h₁ := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hg.ne) h1
    have h₂ := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hq.ne) h2
    rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal hC] at h₁ h₂
    rw [← ENNReal.ofReal_mul hC]
    apply ENNReal.ofReal_le_ofReal
    calc
      _ ≤ Real.sqrt ((C*(G.rnDeriv lam z).toReal)*(C*(Q.rnDeriv lam z).toReal)) :=
        Real.sqrt_le_sqrt (mul_le_mul h₁ h₂ ENNReal.toReal_nonneg (by positivity))
      _ = _ := by
        rw [show (C*(G.rnDeriv lam z).toReal)*(C*(Q.rnDeriv lam z).toReal) =
          C^2*((G.rnDeriv lam z).toReal*(Q.rnDeriv lam z).toReal) by ring,
          Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hC]
  have hi : rnAffinity lam F P ≤ ENNReal.ofReal C * rnAffinity lam G Q := by
    unfold rnAffinity
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact lintegral_mono_ae hpt
  unfold rnAffinityReal
  have H := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ne_top_of_le_ne_top ENNReal.one_ne_top hFin)) hi
  rwa [ENNReal.toReal_mul,ENNReal.toReal_ofReal hC] at H

end RieszChaos.ProofsB
