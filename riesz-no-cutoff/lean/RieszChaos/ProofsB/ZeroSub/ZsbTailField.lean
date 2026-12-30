module

public import RieszChaos.ProofsB.ZeroSub.ZsbTailPhase

/-! # Removing the cutoff from the centring field -/
@[expose] public section

open MeasureTheory Filter Set RieszChaos.Proofs

namespace RieszChaos.ProofsB

variable {α T R t d : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
  {F : ℕ → ℝ → Phase → ℝ} {E : ℝ → Pos → Pos}

theorem zsb_diff_field (hα : IsRieszExponent α) (hχ : SmoothCutoff χ) (hR : 0 < R)
    (hf : ZerProbDens (f t)) (hm : Measurable (f t)) (x : Pos)
    (hi : Integrable (fun z : Phase => f t z * ‖zsbDiff α χ R (x-z.1)‖)) :
    ‖rieszField α f t x - regularisedRieszField α χ R f t x‖ ≤
      ∫ z : Phase, f t z * ‖zsbDiff α χ R (x-z.1)‖ := by
  have hg : Integrable (fun z : Phase => f t z • zsbDiff α χ R (x-z.1)) := by
    refine hi.mono' (hm.smul ((zsb_diff_meas α hχ hR).comp
      (measurable_const.sub measurable_fst))).aestronglyMeasurable
      (Eventually.of_forall fun z => ?_)
    rw [norm_smul, Real.norm_of_nonneg (hf.1 z)]
  have hu : Integrable (fun z : Phase => f t z • rieszKernel α (x-z.1)) := by
    simpa only [Pi.add_def, zsbDiff, smul_sub, sub_add_cancel] using
      hg.add (zsb_reg_integrable hα hχ hR hf hm x)
  have he : rieszField α f t x = ∫ z : Phase, f t z • rieszKernel α (x-z.1) := by
    rw [Measure.volume_eq_prod] at hu ⊢
    rw [integral_prod _ hu]
    unfold rieszField
    congr 1
    funext y
    exact (integral_smul_const _ _).symm
  rw [he, zsb_reg_integral hα hχ hR hf hm x, ← integral_sub hu
    (zsb_reg_integrable hα hχ hR hf hm x)]
  refine norm_integral_le_of_norm_le hi (Eventually.of_forall fun z => ?_)
  rw [← smul_sub, norm_smul, Real.norm_of_nonneg (hf.1 z), zsbDiff]

theorem zsb_weighted_mass (H : ZsbFamily α T f F E) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n, 1 ≤ n → ∀ t ∈ profileTimeInterval T,
      ∀ q : ℝ, 0 ≤ q → q ≤ 1/2 →
        Integrable (fun z => F n t z ^ (-q)) (vlasovMeasure (F n) t) ∧
        (∫ z, F n t z ^ (-q) ∂vlasovMeasure (F n) t) ≤ C := by
  obtain ⟨A,hA,ha⟩ := H.decay 28
  refine ⟨max A 1 * Zmo.zmoI14, mul_nonneg (hA.trans (le_max_left _ _))
    Zmo.zmoI14_nonneg, fun n hn t ht q hq hu => ?_⟩
  have hm := H.meas n t ht
  have hp := (H.trans n hn).positive t ht
  have h := Zmo.zmo_int hm hp hA (ha n hn t ht) hq hu
  have he : ∀ z, F n t z^(1-q) = F n t z * F n t z^(-q) := fun z => by
    rw [sub_eq_add_neg, Real.rpow_add (hp z), Real.rpow_one]
  simp only [he] at h
  have h0 := (H.prob n t ht).1
  refine ⟨zov_withDensity_integrable hm h0 h.1, ?_⟩
  change (∫ z, F n t z ^ (-q) ∂oneParticleMeasure (F n t)) ≤ _
  rw [zov_withDensity_integral hm h0]
  exact h.2

#print axioms zsb_diff_field
#print axioms zsb_weighted_mass

end RieszChaos.ProofsB
