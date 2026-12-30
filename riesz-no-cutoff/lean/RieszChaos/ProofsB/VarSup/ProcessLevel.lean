module

public import RieszChaos.ProofsB.VarSup.ProjectionFlow

@[expose] public section

open MeasureTheory Filter
open scoped ENNReal

namespace RieszChaos.ProofsB

/-- A measurable observable bounded along the flow can be estimated under
the endpoint product law, even when its majorant is not measurable. -/
theorem varSup_process_level {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hf : BaseProfile α T f) {n : ℕ} {S : ℝ → Config n → Config n}
    (hS : IsRieszParticleFlow α S) {s : ℝ} (hs : s ∈ profileTimeInterval T)
    {g e : Config n → ℝ≥0∞} (hg : Measurable g)
    (h : ∀ z, IsCollisionFree z → g z ≤ e (S s z)) :
    (∫⁻ z, ENNReal.ofReal (Real.exp (-pathLogRatio S f (f 0) s z)) * g z
      ∂initialProductLaw (f 0) n) ≤ ∫⁻ y, e y ∂productLaw f s n := by
  let μ := initialProductLaw (f 0) n
  let w (z : Config n) := ENNReal.ofReal (Real.exp (-pathLogRatio S f (f 0) s z))
  let G := μ.withDensity w
  have hw : Measurable w := ENNReal.measurable_ofReal.comp
    (Real.measurable_exp.comp (varSup_projection_log hf hS hs).neg)
  have hfree (r : ℝ) (hr : r ∈ profileTimeInterval T) :
      ∀ᵐ z ∂initialProductLaw (f r) n, IsCollisionFree z := by
    rw [ae_iff]
    refine measure_mono_null ?_ (initialProductLaw_collisionSet_eq_zero
      (hf.schwartz.contDiff r hr).continuous.measurable)
    intro z hz
    by_contra hzc
    exact hz ((isCollisionFree_iff_not_mem_collisionSet z).mpr hzc)
  have h0 : (0 : ℝ) ∈ profileTimeInterval T := ⟨le_rfl, by linarith [hf.hT]⟩
  have hGfree : ∀ᵐ z ∂G, IsCollisionFree z :=
    (withDensity_absolutelyContinuous μ w).ae_le (hfree 0 h0)
  have hpush : G.map (S s) = productLaw f s n := varSup_likelihood_law hf hS hs
  calc
    _ = ∫⁻ z, g z ∂G := (lintegral_withDensity_eq_lintegral_mul μ hw hg).symm
    _ = ∫⁻ z, g (S (-s) (S s z)) ∂G := by
      apply lintegral_congr_ae
      filter_upwards [hGfree] with z hz
      rw [← hS.flow_add (-s) s z hz, neg_add_cancel, hS.zero]
    _ = ∫⁻ y, g (S (-s) y) ∂productLaw f s n := by
      rw [← hpush]
      exact (lintegral_map (f := fun y => g (S (-s) y))
        (hg.comp (hS.measurable (-s))) (hS.measurable s)).symm
    _ ≤ _ := by
      apply lintegral_mono_ae
      have hy : ∀ᵐ y ∂productLaw f s n, IsCollisionFree y := hfree s hs
      filter_upwards [hy] with y hy
      have hb := h (S (-s) y) (hS.preserves_collisionFree (-s) y hy)
      rwa [← hS.flow_add s (-s) y hy, add_neg_cancel, hS.zero] at hb

end RieszChaos.ProofsB
