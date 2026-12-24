module
public import ChaosF.Section6.Proofs.CoarseOccupation
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false

/-- An integrable lag majorant for the two-time mass estimate. -/
noncomputable def coarseLag (r d : ℝ) : ℝ≥0∞ :=
  (Icc (-r) r).indicator (fun _ => ENNReal.ofReal (r^3)) d +
  (Ioi r).indicator (fun x => ENNReal.ofReal (r^6*x^(-3:ℝ))) d +
  (Ioi r).indicator (fun x => ENNReal.ofReal (r^6*x^(-3:ℝ))) (-d)

theorem coarse_inv_cube_meas : Measurable (fun x : ℝ => x^(-3:ℝ)) := by
  have he : (fun x : ℝ => x^(-3:ℝ)) = fun x => (x^3)⁻¹ := by
    funext x
    rw [show (-3:ℝ)=((-3:ℤ):ℝ) by norm_num,Real.rpow_intCast,zpow_neg]
    rfl
  rw [he]
  exact (measurable_id.pow_const 3).inv

theorem coarseLag_meas (r : ℝ) : Measurable (coarseLag r) := by
  have hm : Measurable ((Ioi r).indicator (fun x => ENNReal.ofReal (r^6*x^(-3:ℝ)))) :=
    (ENNReal.measurable_ofReal.comp (measurable_const.mul coarse_inv_cube_meas)).indicator measurableSet_Ioi
  exact ((measurable_const.indicator measurableSet_Icc).add hm).add (hm.comp measurable_id.neg)

theorem coarseLag_integral (r : ℝ) (hr : 0 < r) :
    ∫⁻ d, coarseLag r d = ENNReal.ofReal (3*r^4) := by
  let g := (Ioi r).indicator (fun x : ℝ => ENNReal.ofReal (r^6*x^(-3:ℝ)))
  let b := (Icc (-r) r).indicator (fun _ : ℝ => ENNReal.ofReal (r^3))
  have hg : Measurable g := (ENNReal.measurable_ofReal.comp (measurable_const.mul coarse_inv_cube_meas)).indicator measurableSet_Ioi
  have hb : Measurable b := measurable_const.indicator measurableSet_Icc
  have hneg : ∫⁻ d, g (-d) = ∫⁻ d, g d := (Measure.measurePreserving_neg volume).lintegral_comp hg
  have htail : ∫⁻ d, g d = ENNReal.ofReal (r^4/2) := by
    unfold g
    rw [lintegral_indicator measurableSet_Ioi]
    have hI : IntegrableOn (fun x : ℝ => x^(-3:ℝ)) (Ioi r) := (integrableOn_Ioi_rpow_iff hr).mpr (by norm_num)
    have hnn : ∀ᵐ x ∂(volume.restrict (Ioi r)), 0 ≤ r^6*x^(-3:ℝ) :=
      (ae_restrict_mem measurableSet_Ioi).mono (fun x hx => mul_nonneg (pow_nonneg hr.le _) (Real.rpow_nonneg (hr.trans hx).le _))
    rw [←ofReal_integral_eq_lintegral_ofReal (hI.const_mul _) hnn,integral_const_mul,
      integral_Ioi_rpow_of_lt (by norm_num : (-3:ℝ) < -1) hr]
    congr 1
    norm_num [Real.rpow_neg hr.le]
    field_simp [hr.ne']
  have hmid : ∫⁻ d, b d = ENNReal.ofReal (2*r^4) := by
    unfold b
    rw [lintegral_indicator measurableSet_Icc,lintegral_const,Measure.restrict_apply MeasurableSet.univ,univ_inter,
      Real.volume_Icc,←ENNReal.ofReal_mul (pow_nonneg hr.le _)]
    congr 1
    ring
  change ∫⁻ d, b d+g d+g (-d) = _
  rw [lintegral_add_left (show Measurable (fun d => b d+g d) from hb.add hg) (fun d => g (-d)),lintegral_add_left hb g,hneg,hmid,htail,←ENNReal.ofReal_add (by positivity) (by positivity),
    ←ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  ring

theorem coarseLag_near (r d : ℝ) (hr : 0 < r) (hd : |d| ≤ r) :
    ENNReal.ofReal (r^3) ≤ coarseLag r d := by
  have hb : d ∈ Icc (-r) r := abs_le.mp hd
  unfold coarseLag
  rw [indicator_of_mem hb]
  exact le_self_add.trans le_self_add

theorem coarseLag_far (r d : ℝ) (hr : 0 < r) (hd : r < |d|) :
    ENNReal.ofReal (r^6/|d|^3) ≤ coarseLag r d := by
  have h (a : ℝ) (ha : r < a) : a^(-3:ℝ) = (a^3)⁻¹ := by
    rw [show (-3:ℝ)=-(3:ℕ) by norm_num,Real.rpow_neg (hr.trans ha).le,Real.rpow_natCast]
  by_cases hp : 0 ≤ d
  · rw [abs_of_nonneg hp] at hd ⊢
    unfold coarseLag
    rw [indicator_of_notMem (show d ∉ Icc (-r) r from fun hx => (not_le_of_gt hd) hx.2),zero_add,indicator_of_mem (show d ∈ Ioi r from hd)]
    rw [h d hd,div_eq_mul_inv]
    exact le_self_add
  · rw [abs_of_nonpos (le_of_not_ge hp)] at hd ⊢
    unfold coarseLag
    rw [indicator_of_mem (show -d ∈ Ioi r from hd),h (-d) hd,div_eq_mul_inv]
    exact le_add_self

/-- The inner time integration of the domination kernel over any interval
is bounded by its whole-line integral, uniformly in the starting time. -/
theorem coarseLag_shift (r t : ℝ) (hr : 0 < r) (I : Set ℝ) :
    ∫⁻ u in I, coarseLag r (u-t) ≤ ENNReal.ofReal (3*r^4) := by
  refine (setLIntegral_le_lintegral I _).trans ?_
  have hmp : MeasurePreserving (fun u : ℝ => u-t) volume volume := by
    simpa only [sub_eq_add_neg] using measurePreserving_add_right (volume : Measure ℝ) (-t)
  rw [hmp.lintegral_comp (coarseLag_meas r),coarseLag_integral r hr]
end ChaosF.Proofs
