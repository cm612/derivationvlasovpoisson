module

public import RieszChaos.ProofsB.Dense.DiagonalFrameIntegral
public import Mathlib.MeasureTheory.Group.Prod

/-! # Time ordering the square before using the kinetic convolution -/

@[expose] public section
namespace RieszChaos.ProofsB
open Set MeasureTheory
open scoped ENNReal

/-- For a nonnegative measurable time kernel, square its integral by
ordering the two observation times and extending the lag interval.
The diagonal in time has zero Lebesgue measure. -/
theorem dense_time_ordered_square {q : ℝ → ℝ≥0∞} (hq : Measurable q)
    {t : ℝ} (ht : 0≤t) :
    (∫⁻ s in Ioc (0:ℝ) t, q s)^2 ≤
      2 * ∫⁻ s in Ioc (0:ℝ) t, ∫⁻ h in Ioc (0:ℝ) t, q s * q (s+h) := by
  let μ : Measure ℝ := volume.restrict (Ioc (0:ℝ) t)
  let F (p : ℝ×ℝ) := q p.1*q p.2
  let A : Set (ℝ×ℝ) := {p|p.1<p.2}
  let B : Set (ℝ×ℝ) := {p|p.2<p.1}
  have hF : Measurable F := (hq.comp measurable_fst).mul (hq.comp measurable_snd)
  have hA : MeasurableSet A := measurableSet_lt measurable_fst measurable_snd
  have hB : MeasurableSet B := measurableSet_lt measurable_snd measurable_fst
  have hUnion : ∀ᵐ p ∂(μ.prod μ), p ∈ A ∪ B := by
    apply (Measure.ae_prod_mem_iff_ae_ae_mem (hA.union hB)).2
    exact Filter.Eventually.of_forall fun s => by
      have hns : ∀ᵐ r ∂μ, r ≠ s := by simp [ae_iff,measure_singleton]
      filter_upwards [hns] with r hr
      exact (lt_or_gt_of_ne hr.symm).imp id id
  have hb : (∫⁻ p in B, F p ∂(μ.prod μ)) = ∫⁻ p in A, F p ∂(μ.prod μ) := by
    have h := (Measure.measurePreserving_swap (μ := μ) (ν := μ)).setLIntegral_comp_preimage
      hA hF
    change (∫⁻ p in B, q p.2*q p.1 ∂(μ.prod μ)) = _ at h
    simpa only [mul_comm (q _) (q _)] using h
  have h1 : (∫⁻ p, F p ∂(μ.prod μ)) ≤ 2*(∫⁻ p in A, F p ∂(μ.prod μ)) := by
    calc
      _ = ∫⁻ p, (A∪B).indicator F p ∂(μ.prod μ) := (lintegral_congr_ae (by
        filter_upwards [hUnion] with p hp
        exact indicator_of_mem hp _)).symm
      _ ≤ _ := by
        rw [lintegral_indicator (hA.union hB), two_mul]
        calc
          _ ≤ (∫⁻ p in A, F p ∂(μ.prod μ)) + (∫⁻ p in B, F p ∂(μ.prod μ)) :=
            lintegral_union_le F A B
          _ = _ := by rw [hb]
  rw [pow_two, ← lintegral_prod_mul hq.aemeasurable hq.aemeasurable]
  apply h1.trans
  gcongr
  rw [← lintegral_indicator hA,lintegral_prod _ (hF.indicator hA).aemeasurable]
  apply setLIntegral_mono' measurableSet_Ioc
  intro s hs
  have hres : (fun r => A.indicator F (s,r)) = (Ioi s).indicator (fun r=>q s*q r) := by rfl
  rw [hres,lintegral_indicator measurableSet_Ioi,Measure.restrict_restrict measurableSet_Ioi]
  have hInt : Ioi s ∩ Ioc (0:ℝ) t = Ioc s t := by
    ext r
    exact ⟨fun h=>⟨h.1,h.2.2⟩,fun h=>⟨h.1,hs.1.trans h.1,h.2⟩⟩
  rw [hInt]
  let e : ℝ ≃ₜ ℝ := Homeomorph.addLeft s
  have he : MeasurePreserving e volume volume := measurePreserving_add_left volume s
  have heI : e ⁻¹' Ioc s t = Ioc 0 (t-s) := by
    ext h
    change (s<s+h ∧ s+h≤t) ↔ (0<h ∧ h≤t-s)
    constructor <;> rintro ⟨h1,h2⟩ <;> exact ⟨by linarith,by linarith⟩
  have heq := he.setLIntegral_comp_preimage_emb e.measurableEmbedding
    (fun r => q s * q r) (Ioc s t)
  rw [heI] at heq
  rw [← heq]
  exact lintegral_mono_set (Ioc_subset_Ioc_right (by linarith [hs.1]))

end RieszChaos.ProofsB
