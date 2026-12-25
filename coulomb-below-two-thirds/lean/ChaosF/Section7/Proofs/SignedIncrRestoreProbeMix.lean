module

public import ChaosF.Section7.Proofs.SignedIncrRestoreProbePerturb
public import ChaosF.Section6.Proofs.RestoreDensityProduct

@[expose] public section
namespace ChaosF.S7
open Set Metric MeasureTheory S6 ChaosF.Proofs
open scoped ENNReal NNReal

/-- Each product-test coordinate can use its own interpolation weight
and its own frozen masks. The shared leading identity is unsplit. -/
theorem signed_restore_anti_mix {ι : Type*} [Fintype ι]
    (f g q : (ι → ℝ) → ι → ℝ) (w : ι → ℝ) (hw : ∀ i, w i ∈ Icc 0 1)
    (X Y : ι → ℝ)
    (hf : ‖(f X-f Y)-(X-Y)‖ ≤ ‖X-Y‖/2)
    (hg : ‖(g X-g Y)-(X-Y)‖ ≤ ‖X-Y‖/2)
    (hq : ‖q X-q Y‖ ≤ ‖X-Y‖/4) :
    let H := fun (z : ι → ℝ) i => (1-w i)*f z i+w i*g z i+q z i
    dist X Y ≤ 4 * dist (H X) (H Y) := by
  let H₀ := fun (z : ι → ℝ) i => (1-w i)*f z i+w i*g z i
  apply signed_restore_anti_add H₀ q X Y _ (by simpa only [dist_eq_norm] using hq)
  rw [dist_eq_norm,dist_eq_norm]
  have hE : ‖(H₀ X-H₀ Y)-(X-Y)‖ ≤ ‖X-Y‖/2 := by
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro i
    have hfi := ((pi_norm_le_iff_of_nonneg (by positivity)).mp hf) i
    have hgi := ((pi_norm_le_iff_of_nonneg (by positivity)).mp hg) i
    have he : ((H₀ X-H₀ Y)-(X-Y)) i =
        (1-w i)*(((f X-f Y)-(X-Y)) i)+w i*(((g X-g Y)-(X-Y)) i) := by
      change (1-w i)*f X i+w i*g X i-((1-w i)*f Y i+w i*g Y i)-(X i-Y i) = _
      simp only [Pi.sub_apply]
      ring
    rw [he]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,norm_mul,Real.norm_of_nonneg (sub_nonneg.mpr (hw i).2),
      Real.norm_of_nonneg (hw i).1]
    exact (add_le_add (mul_le_mul_of_nonneg_left hfi (sub_nonneg.mpr (hw i).2))
      (mul_le_mul_of_nonneg_left hgi (hw i).1)).trans_eq (by ring)
  have h := norm_sub_le (H₀ X-H₀ Y) ((H₀ X-H₀ Y)-(X-Y))
  rw [sub_sub_cancel] at h
  linarith only [h,hE]

end ChaosF.S7
