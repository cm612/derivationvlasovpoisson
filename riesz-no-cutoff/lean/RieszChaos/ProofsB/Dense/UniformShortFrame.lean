module

public import RieszChaos.ProofsB.SoftVlasovFrameCore

/-! # The actual short frame has common Lipschitz and joint measurability -/

@[expose] public section
namespace RieszChaos.ProofsB
open Set MeasureTheory

/-- A common Lipschitz constant for the exact field gives a common
flow bound. Clamping is only used to construct a globally measurable
frame; every physical estimate refers to the original strip. -/
theorem dense_uniform_short_frame {T0 : ℝ} {f : ℝ → Phase → ℝ}
    (hf : SoftProfileCoulomb T0 f) (hT0 : 0 < T0) (L : NNReal)
    (hL' : ∀ t∈softTimeInterval T0,LipschitzWith L (rieszField 2 f t)) :
    ∃ Φ : ℝ → ℝ → Phase → Phase, SoftVlasovFrameFields T0 f Φ ∧
      Continuous (fun p : (ℝ×ℝ)×Phase=>Φ p.1.1 p.1.2 p.2) ∧
      (∀ t∈softTimeInterval T0,∀ s∈softTimeInterval T0,∀ x y : Phase,
        ‖Φ t s x-Φ t s y‖ ≤ Real.exp ((max (1:NNReal) L : ℝ)*T0)*‖x-y‖) ∧
      (∀ t∈softTimeInterval T0,∀ z,f t (Φ t 0 z)=f 0 z) ∧
      (∀ t s r z,Φ t s (Φ s r z)=Φ t r z) ∧
      CoulombCutoff.IsTimeDepFlow (softFrameVF T0 f) Φ := by
  obtain ⟨hFc, hFd, hDF, K, hKb⟩ := softFrameVF_facts hf hT0
  have hL (t : ℝ) : LipschitzWith L (softFrameField T0 f t) :=
    hL' (softTimeClamp T0 t) (softTimeClamp_mem hT0 t)
  have hLip : ∀ t, LipschitzWith (max 1 L) (softFrameVF T0 f t) := fun t =>
    CoulombCutoff.lipschitzWith_vlasovField hL t
  obtain ⟨φ, hφ⟩ := CoulombCutoff.exists_flow_of_lipschitz_timedep hFc hLip
  have hcomp : ∀ t ∈ softTimeInterval T0, ∀ s ∈ softTimeInterval T0,
      ∀ r ∈ softTimeInterval T0, ∀ z : Phase, φ t s (φ s r z) = φ t r z := by
    intro t ht s hs r hr z
    exact (CoulombCutoff.timedepFlow_comp hFc hLip hφ t s r z).symm
  have hcontF : ContDiffOn ℝ 1 (fun p : ℝ × Phase => φ p.1 0 p.2)
      (softTimeInterval T0 ×ˢ (Set.univ : Set Phase)) :=
    (contDiff_timedepFlow_final hFc hFd hDF hKb hφ 0).contDiffOn
  have hbackF : ContDiffOn ℝ 1 (fun p : ℝ × Phase => φ 0 p.1 p.2)
      (softTimeInterval T0 ×ˢ (Set.univ : Set Phase)) :=
    (CoulombCutoff.hasFDerivAt_timedepFlow_initial hFc hFd hDF hKb hφ 0).1.contDiffOn
  have hderiv : ∀ t ∈ softTimeInterval T0, ∀ s ∈ softTimeInterval T0, ∀ z : Phase,
      HasDerivWithinAt (fun r : ℝ => φ r s z)
        (vlasovField 2 f t (φ t s z)) (softTimeInterval T0) t := by
    intro t ht s hs z
    have hder := hφ.deriv s z t
    have hval : softFrameVF T0 f t (φ t s z) = vlasovField 2 f t (φ t s z) := by
      simp [softFrameVF, softFrameField, CoulombCutoff.vlasovField, vlasovField,
        softTimeClamp_eq_of_mem ht, velocity, position]
    rw [← hval]
    exact hder.hasDerivWithinAt
  have h0 : (0 : ℝ) ∈ softTimeInterval T0 := ⟨le_rfl, hT0.le⟩
  have hflowMP : ∀ t s : ℝ, MeasurePreserving (φ t s) (volume : Measure Phase) volume := by
    intro t s
    exact CoulombCutoff.vlasovFlow_measurePreserving (softFrameField_continuous hf hT0) hL hφ t s
  have hpush : ∀ t ∈ softTimeInterval T0,
      MeasurePreserving (φ t 0) (vlasovMeasure f 0) (vlasovMeasure f t) := by
    intro t ht
    refine soft_mp_withDensity (hflowMP t 0) (soft_density_measurable hf ht) ?_
    intro z
    exact softFrame_density_identity hf hT0 hφ ht z
  have hback : ∀ t ∈ softTimeInterval T0,
      MeasurePreserving (φ 0 t) (vlasovMeasure f t) (vlasovMeasure f 0) := by
    intro t ht
    refine soft_mp_withDensity (hflowMP 0 t) (soft_density_measurable hf h0) ?_
    intro w
    have h1 := softFrame_density_identity hf hT0 hφ ht (φ 0 t w)
    have h2 : φ t 0 (φ 0 t w) = w := by
      have hc := hcomp t ht 0 h0 t ht w
      rw [hφ.self t w] at hc
      exact hc
    rw [h2] at h1
    exact h1.symm
  refine ⟨φ,⟨fun s _ z=>hφ.self s z,hcomp,hcontF,hbackF,hderiv,hpush,hback⟩,?_,?_,?_,?_,hφ⟩
  · exact (CoulombCutoff.IsTimeDepFlow.continuous_joint hLip hφ).comp
      ((continuous_fst.comp continuous_fst).prodMk ((continuous_snd.comp continuous_fst).prodMk continuous_snd))
  · intro t ht s hs x y
    refine (CoulombCutoff.timedepFlow_lipschitz_in_initial hLip hφ t s x y).trans ?_
    have hd : |t-s| ≤ T0 := abs_le.mpr ⟨by linarith [ht.1,hs.2],by linarith [ht.2,hs.1]⟩
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hd (by positivity)))
      (norm_nonneg _)
  · exact fun t ht z=>(softFrame_density_identity hf hT0 hφ ht z).symm
  · exact fun t s r z=>(CoulombCutoff.timedepFlow_comp hFc hLip hφ t s r z).symm

end RieszChaos.ProofsB
