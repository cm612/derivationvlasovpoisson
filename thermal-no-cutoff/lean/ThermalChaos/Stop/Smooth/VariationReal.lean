module
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

@[expose] public section
namespace ThermalChaos.StopSmoothProofs
open MeasureTheory Set Filter
open scoped ENNReal Topology

/-- Scalar variation inequality behind the smooth-energy exit estimate. -/
theorem lev_real (ℓ ℓ' : ℝ → ℝ) (t M A : ℝ) (ht : 0 ≤ t) (hM : 0 ≤ M) (hA : 0 ≤ A)
    (hc : ContinuousOn ℓ (Icc 0 t))
    (hd : ∀ u ∈ Ico 0 t, HasDerivWithinAt ℓ (ℓ' u) (Ici u) u) (hc' : ContinuousOn ℓ' (Icc 0 t))
    (h0 : |ℓ 0| ≤ M) (ht' : 2 * M * Real.exp (A * t) ≤ |ℓ t|) :
    ENNReal.ofReal M ≤ ∫⁻ u in Icc 0 t, Set.indicator {u | A * (2 * M * Real.exp (A * u)) < |ℓ' u|}
      (fun u => ENNReal.ofReal |ℓ' u|) u := by
  let K := fun u => 2*M*Real.exp (A*u)
  let D := fun u => A*K u
  let E := {u : ℝ | D u < |ℓ' u|}
  let H := E.indicator (fun u => |ℓ' u|)
  have hDc : Continuous D := by unfold D K; fun_prop
  have hI : IntervalIntegrable ℓ' volume 0 t := hc'.intervalIntegrable_of_Icc ht
  have hftc : (∫ u in 0..t, ℓ' u) = ℓ t-ℓ 0 :=
    intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ht hc (fun u hu => (hd u ⟨hu.1.le,hu.2⟩).mono Ioi_subset_Ici_self) hI
  have hnorm : |ℓ t|-|ℓ 0| ≤ ∫ u in 0..t, |ℓ' u| := by
    calc
      _ ≤ |ℓ t-ℓ 0| := abs_sub_abs_le_abs_sub _ _
      _ = |∫ u in 0..t, ℓ' u| := by rw [hftc]
      _ ≤ _ := by
        simp only [← Real.norm_eq_abs]
        exact intervalIntegral.norm_integral_le_integral_norm ht
  have hDi : (∫ u in 0..t, D u) = K t-2*M := by
    have hdK (u : ℝ) : HasDerivAt K (D u) u := by
      unfold K D
      convert ((Real.hasDerivAt_exp (A*u)).comp u ((hasDerivAt_id u).const_mul A)).const_mul (2*M) using 1
      · rfl
      · ring
    have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hdK u) (hDc.intervalIntegrable 0 t)
    simpa [K] using hh
  have hEm : MeasurableSet (E ∩ Icc 0 t) := by
    have hsub : MeasurableSet {u : Icc (0:ℝ) t | D u.val < |ℓ' u.val|} :=
      measurableSet_lt (hDc.measurable.comp measurable_subtypeVal) ((continuous_abs.comp (continuousOn_iff_continuous_domRestrict.mp hc')).measurable)
    have heq : (Subtype.val : Icc (0:ℝ) t → ℝ) '' {u : Icc (0:ℝ) t | D u.val < |ℓ' u.val|} = E ∩ Icc 0 t := by
      ext u
      constructor
      · rintro ⟨v,hv,rfl⟩
        exact ⟨hv,v.property⟩
      · rintro ⟨hu,ht⟩
        exact ⟨⟨u,ht⟩,hu,rfl⟩
    rw [←heq]
    exact (MeasurableEmbedding.subtypeVal measurableSet_Icc).measurableSet_image.mpr hsub
  have hHi : IntegrableOn H (Icc 0 t) := by
    have hi : IntegrableOn (fun u => |ℓ' u|) (Icc 0 t) volume := hc'.abs.integrableOn_Icc
    apply hi.mono'
    · have he : H =ᵐ[volume.restrict (Icc 0 t)] (E ∩ Icc 0 t).indicator (fun u => |ℓ' u|) := by
        filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
        simp [H,indicator,hu]
      exact ((hi.aestronglyMeasurable.indicator hEm).congr he.symm)
    · filter_upwards with u
      by_cases hu : u ∈ E <;> simp [H,hu,Real.norm_eq_abs]
  have hHD (u : ℝ) : |ℓ' u| ≤ D u+H u := by
    by_cases hu : u ∈ E
    · change |ℓ' u| ≤ D u+E.indicator (fun u => |ℓ' u|) u
      rw [indicator_of_mem hu]
      have : 0 ≤ D u := by unfold D K; positivity
      linarith
    · change |ℓ' u| ≤ D u+E.indicator (fun u => |ℓ' u|) u
      rw [indicator_of_notMem hu,add_zero]
      exact le_of_not_gt hu
  have hsum : (∫ u in Icc 0 t, |ℓ' u|) ≤ ∫ u in Icc 0 t, D u + H u :=
    integral_mono hc'.abs.integrableOn_Icc (hDc.continuousOn.integrableOn_Icc.add hHi) hHD
  rw [integral_add hDc.continuousOn.integrableOn_Icc hHi] at hsum
  rw [intervalIntegral.integral_of_le ht,← integral_Icc_eq_integral_Ioc] at hnorm hDi
  have hM' : M ≤ ∫ u in Icc 0 t, H u := by
    change K t ≤ |ℓ t| at ht'
    linarith
  have hH0 (u : ℝ) : 0 ≤ H u := indicator_nonneg (fun u _ => abs_nonneg _) _
  calc
    ENNReal.ofReal M ≤ ENNReal.ofReal (∫ u in Icc 0 t, H u) := ENNReal.ofReal_le_ofReal hM'
    _ = ∫⁻ u in Icc 0 t, ENNReal.ofReal (H u) := ofReal_integral_eq_lintegral_ofReal hHi (ae_of_all _ hH0)
    _ = _ := by
      apply lintegral_congr
      intro u
      change ENNReal.ofReal (E.indicator (fun u => |ℓ' u|) u) = E.indicator (fun u => ENNReal.ofReal |ℓ' u|) u
      by_cases hu : u∈E
      · rw [indicator_of_mem hu,indicator_of_mem hu]
      · rw [indicator_of_notMem hu,indicator_of_notMem hu,ENNReal.ofReal_zero]

end ThermalChaos.StopSmoothProofs
