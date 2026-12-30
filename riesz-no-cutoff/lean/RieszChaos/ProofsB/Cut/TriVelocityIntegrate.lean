module

public import RieszChaos.ProofsB.Cut.TriMixedChart
public import RieszChaos.ProofsB.Cut.TriTubeBudget
public import RieszChaos.ProofsB.Cut.TriRepeatBudget

@[expose] public section

namespace RieszChaos.ProofsB

open Set MeasureTheory
open scoped ENNReal

/-- Integrate the tested satellite velocity first. Its Lebesgue mass may
be estimated in coordinates relative to either frozen endpoint of the
triangle. A weight on the other satellite is retained. -/
theorem cut_tri_integrate_velocity (μroot : Measure Phase) (ν : Measure Pos) [SFinite ν]
    {κ : ℝ≥0∞} (hν : ν ≤ κ • (volume : Measure Pos))
    (J : Phase × Pos × Pos → ℝ≥0∞) (hJ : Measurable J)
    (K : Phase → Pos → ℝ≥0∞) (hK : Measurable (fun p : Phase × Pos => K p.1 p.2))
    (c : Phase → Pos → Pos) (B : Phase → Pos → ℝ≥0∞)
    (hB : ∀ z v, (∫⁻ W, J (z, c z v + W, v) ∂volume) ≤ B z v) :
    (∫⁻ p, J p * K p.1 p.2.2 ∂μroot.prod (ν.prod ν)) ≤
      ∫⁻ z, ∫⁻ v, κ * B z v * K z v ∂ν ∂μroot := by
  let F := fun p : Phase × Pos × Pos => J p * K p.1 p.2.2
  have hproj : Measurable (fun p : Phase × Pos × Pos => (p.1, p.2.2)) :=
    measurable_fst.prodMk (measurable_snd.comp measurable_snd)
  have hF : Measurable F := hJ.mul (hK.comp hproj)
  rw [show (fun p : Phase × Pos × Pos => J p * K p.1 p.2.2) = F from rfl,
    lintegral_prod _ hF.aemeasurable]
  apply lintegral_mono
  intro z
  change (∫⁻ p, F (z,p) ∂ν.prod ν) ≤ ∫⁻ v, κ * B z v * K z v ∂ν
  have hFz : Measurable (fun p : Pos × Pos => F (z,p)) :=
    hF.comp (measurable_const.prodMk measurable_id)
  rw [lintegral_prod _ hFz.aemeasurable, lintegral_lintegral_swap hFz.aemeasurable]
  apply lintegral_mono
  intro v
  let G := fun x : Pos => J (z,x,v)
  have hG : Measurable G := hJ.comp
    (measurable_const.prodMk (measurable_id.prodMk measurable_const))
  change (∫⁻ x, G x * K z v ∂ν) ≤ _
  rw [lintegral_mul_const _ hG]
  refine mul_le_mul' ?_ le_rfl
  calc
    _ ≤ ∫⁻ x, G x ∂(κ • (volume : Measure Pos)) := lintegral_mono' hν le_rfl
    _ = κ * ∫⁻ W, J (z, c z v + W,v) ∂volume := by
      rw [lintegral_smul_measure, smul_eq_mul]
      exact congrArg (κ * ·)
        ((measurePreserving_add_left (volume : Measure Pos) (c z v)).lintegral_comp hG).symm
    _ ≤ _ := mul_le_mul' le_rfl (hB z v)

end RieszChaos.ProofsB
