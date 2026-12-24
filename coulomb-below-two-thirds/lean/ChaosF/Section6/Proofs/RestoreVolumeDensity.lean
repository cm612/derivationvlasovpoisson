module
public import ChaosF.Section6.Proofs.ProbeVolume
public import Mathlib.MeasureTheory.Integral.Lebesgue.Map

@[expose] public section
namespace ChaosF.S6

open Set MeasureTheory ChaosF.Proofs
open scoped ENNReal NNReal

/-- Upgrade the anti-Lipschitz bound to domination on every
nonnegative test, not merely on boxes or balls. -/
theorem restore_inverse_volume_lintegral {ι : Type*} [Fintype ι]
    (S : Set (ι → ℝ)) (hS : MeasurableSet S)
    (f : (ι → ℝ) → (ι → ℝ)) (hf : Measurable f)
    (K : ℝ≥0) (hanti : ∀ x ∈ S, ∀ y ∈ S, dist x y ≤ (K:ℝ)*dist (f x) (f y))
    (g : (ι → ℝ) → ℝ≥0∞) (hg : Measurable g) :
    (∫⁻ x in S, g (f x)) ≤ (K:ℝ≥0∞)^(Fintype.card ι) * ∫⁻ y, g y := by
  let A : ℝ≥0∞ := (K:ℝ≥0∞)^(Fintype.card ι)
  have hle : Measure.map f (volume.restrict S) ≤ A • volume := by
    apply Measure.le_iff.mpr
    intro Q hQ
    rw [Measure.map_apply hf hQ,Measure.restrict_apply (hf hQ),Measure.smul_apply,smul_eq_mul,inter_comm]
    exact probe_volume_inverse_lip S Q f K hanti
  rw [←lintegral_map hg hf]
  exact (lintegral_mono' hle le_rfl).trans_eq (by rw [lintegral_smul_measure,smul_eq_mul])

end ChaosF.S6
