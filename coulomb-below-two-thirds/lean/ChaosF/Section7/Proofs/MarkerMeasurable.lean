module

public import ChaosF.Section6.PredDefs
public import ChaosF.Level1.Proofs.MarkerProperties
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section

namespace ChaosF.S7

open MeasureTheory Set S6

set_option maxHeartbeats 1000000 in
/-- Markers are measurable in the launch configuration, even for discontinuous
time profiles. For a fixed time the integrand is continuous in the
configuration and in the bump coordinate; the supremum is lower
semicontinuous in these variables jointly. -/
theorem marker_measurable (F : Pred) {N : ℕ} {s pad Cf cf : ℝ}
    (hF : F.E.Good pad Cf cf) (hP : F.P.Ok) (hs : s ∈ paddedWindow F.E.T pad)
    (hwindow : Icc F.α F.θ ⊆ paddedWindow F.E.T pad)
    (Em : ℝ → ℝ) (hEm : ∀ t, 0 ≤ Em t ∧ Em t ≤ 1) (i j : Fin N) :
    Measurable (fun Z : Config N => F.mark s Z Em i j) := by
  classical
  have path_cont (l : Fin N) (t : Icc F.α F.θ) :
      Continuous (fun Z : Config N => F.path s Z l t) := by
    have hc : Continuous (fun Z : Config N => ((t : ℝ),s,Z l)) :=
      continuous_const.prodMk (continuous_const.prodMk (continuous_apply l))
    apply hF.flow.joint_continuous.comp_continuous hc
    exact fun Z => ⟨hwindow t.2,hs,mem_univ (Z l)⟩
  have mw_meas (l k : Fin N) : Measurable (fun Z : Config N => F.mw s Z Em l k) := by
    let u (t : Icc F.α F.θ) (p : Config N × Pos) :=
      Em t * F.P.ωm ((scRf N)⁻¹ * ‖(F.rel s p.1 l k t).1 + scRf N • p.2‖)
    have hc (t : Icc F.α F.θ) : Continuous (u t) := by
      have hr : Continuous (fun p : Config N × Pos => (F.rel s p.1 l k t).1) :=
        continuous_fst.comp (((path_cont l t).sub (path_cont k t)).comp continuous_fst)
      have he : Continuous (fun p : Config N × Pos =>
          (scRf N)⁻¹ * ‖(F.rel s p.1 l k t).1 + scRf N • p.2‖) :=
        continuous_const.mul (hr.add ((continuous_const (y := scRf N)).smul continuous_snd)).norm
      exact continuous_const.mul (hP.ωm.1.continuous.comp he)
    have hb (p : Config N × Pos) : BddAbove (range fun t => u t p) :=
      ⟨1, by rintro _ ⟨t,rfl⟩; exact (Proofs.mul_unit_bounds (hEm t) (hP.ωm.2.1 _)).2⟩
    have hf : Measurable (fun p : Config N × Pos => F.P.ψm p.2 * ⨆ t, u t p) :=
      (hP.ψm.smooth.continuous.measurable.comp measurable_snd).mul
        (Proofs.lsc_ciSup_real u hc hb).measurable
    exact hf.stronglyMeasurable.integral_prod_right'.measurable
  unfold Pred.mark
  apply Finset.measurable_prod
  intro k hk
  exact (measurable_const.sub (mw_meas i k)).mul (measurable_const.sub (mw_meas j k))

end ChaosF.S7
