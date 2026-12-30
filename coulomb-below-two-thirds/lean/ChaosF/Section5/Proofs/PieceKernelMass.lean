module
public import ChaosF.Gen.DensBasicE
public import ChaosF.Section5.Proofs.PieceCentring
public import ChaosF.Section3.Proofs.VisitOne

@[expose] public section
namespace ChaosF.Proofs
open MeasureTheory Set Classical Filter RepulsiveChaos
open scoped ENNReal

/-- A bounded shell kernel with support in radius 2r has convolution
sup norm bounded by the velocity-integrated spatial ball mass. -/
theorem piece_forceMean_bound {T pad C c : ℝ} {f : ℝ → Phase → ℝ}
    (hf : BaseData T pad C c f) {s : ℝ} (hs : s ∈ paddedWindow T pad)
    (K : Pos → Pos) (hKm : Measurable K) (R B M : ℝ)
    (hR : 0 ≤ R) (hB : 0 ≤ B) (hM0 : 0 ≤ M)
    (hK : ∀ x, ‖K x‖ ≤ B) (hSupp : ∀ x, R < ‖x‖ → K x=0)
    (hM : ∫⁻ v : Pos, ENNReal.ofReal (Real.exp (-c*‖v‖)) ≤ ENNReal.ofReal M)
    (x : Pos) :
    ‖forceMean K f s x‖ ≤ B*(C*M*sp_C0*R^3) := by
  let μ := markLaw f s
  letI : IsProbabilityMeasure μ := (dns_markLaw_facts hf.toDensData s hs).1
  let S := Metric.closedBall x R ×ˢ (univ : Set Pos)
  have hm : MeasurableSet S := measurableSet_closedBall.prod MeasurableSet.univ
  have hC : 0 ≤ C := hf.C_pos.le
  have hsp := sp_C0_nonneg
  have hmass : μ S ≤ ENNReal.ofReal (C*M*sp_C0*R^3) := by
    have hh := vp_marg C c M hC (f s) (fun z=>⟨(hf.positive s hs z).le,vp_dens_exp T pad C c f hf s hs z⟩)
      (Metric.closedBall x R) measurableSet_closedBall hM
    rw [vp_vol_ball x R hR,← ENNReal.ofReal_mul (mul_nonneg hC hM0)] at hh
    exact hh.trans_eq (congrArg ENNReal.ofReal (by ring))
  have hI : Integrable (fun z : Phase => K (x-z.1)) μ := by
    refine (integrable_const (μ:=μ) (c:=B)).mono' (hKm.comp (measurable_const.sub measurable_fst)).aestronglyMeasurable ?_
    exact Filter.Eventually.of_forall fun z => hK _
  have hJ : Integrable (S.indicator fun _ => B) μ := (integrable_const B).indicator hm
  unfold forceMean
  change ‖∫ z,K (x-z.1) ∂μ‖ ≤ _
  calc
    _ ≤ ∫ z,‖K (x-z.1)‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ z,S.indicator (fun _=>B) z ∂μ := by
      apply integral_mono hI.norm hJ
      intro z
      by_cases hz : z∈S
      · rw [Set.indicator_of_mem hz]
        exact hK _
      · rw [Set.indicator_of_notMem hz]
        have hh : R < ‖x-z.1‖ := by
          have hh : ¬ ‖z.1-x‖ ≤ R := by simpa [S,Metric.mem_closedBall,dist_eq_norm] using hz
          rw [norm_sub_rev] at hh
          exact not_le.mp hh
        change ‖K (x-z.1)‖ ≤ 0
        rw [hSupp _ hh,norm_zero]
    _ = B*(μ S).toReal := by rw [integral_indicator hm,setIntegral_const,smul_eq_mul,Measure.real_def]; ring
    _ ≤ _ := by
      have hh := (ENNReal.toReal_le_toReal (measure_ne_top _ _) ENNReal.ofReal_ne_top).2 hmass
      rw [ENNReal.toReal_ofReal (by positivity)] at hh
      exact mul_le_mul_of_nonneg_left hh hB

end ChaosF.Proofs
