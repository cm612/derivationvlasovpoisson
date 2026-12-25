module
public import RepulsiveChaos.Step.Rest.DwellMeasure

@[expose] public section
namespace ChaosF.Proofs
open MeasureTheory Set Filter Classical RepulsiveChaos.StepRest
open scoped ENNReal

/-- Real form of the generic Part E dyadic bounds, without its physical-step
interface. -/
theorem ratio_real_dwell_bounds (a b u A q r : ℝ) (hu : 0 < u) (hA : 0 ≤ A)
    (hq : 0 ≤ q) (hr : 0 < r) (J : ℕ) (ρ : ℝ → ℝ) (hc : Continuous ρ)
    (hp : ∀ w,0<ρ w) (hmin : ∀ w ∈ Icc a b,r ≤ ρ w)
    (hmax : ∀ w ∈ Icc a b,ρ w < (2:ℝ)^J*r)
    (hgap : ∀ t ∈ Icc a b,∀ v ∈ Icc a b, |t-v| ≤ A*(ρ t+ρ v)/u) :
      (∫ w in Icc a b,q/(ρ w)^2) ≤ 8*A*q/(r*u) ∧
      (∫ w in Icc a b,q/ρ w) ≤ 4*A*q*J/u := by
  have h2 := dwell_inverse_square a b u A r hu hA hr ρ hc.measurable hmin hgap
  have h1 := dwell_inverse_linear a b u A r hu hA hr J ρ hc.measurable hmin hmax hgap
  have hi2 : IntegrableOn (fun w => q/(ρ w)^2) (Icc a b) :=
    (continuous_const.div (hc.pow 2) (fun w => pow_ne_zero _ (hp w).ne')).continuousOn.integrableOn_compact isCompact_Icc
  have hi1 : IntegrableOn (fun w => q/ρ w) (Icc a b) :=
    (continuous_const.div hc (fun w => (hp w).ne')).continuousOn.integrableOn_compact isCompact_Icc
  have he2 (w : ℝ) : ENNReal.ofReal (q/(ρ w)^2) =
      ENNReal.ofReal q * ENNReal.ofReal ((ρ w)^(-2:ℝ)) := by
    rw [div_eq_mul_inv,ENNReal.ofReal_mul hq,Real.rpow_neg (hp w).le,Real.rpow_ofNat]
  have he1 (w : ℝ) : ENNReal.ofReal (q/ρ w) = ENNReal.ofReal q * ENNReal.ofReal ((ρ w)⁻¹) := by
    rw [div_eq_mul_inv,ENNReal.ofReal_mul hq]
  constructor
  · apply (ENNReal.ofReal_le_ofReal_iff (by positivity : 0 ≤ 8*A*q/(r*u))).mp
    rw [ofReal_integral_eq_lintegral_ofReal hi2 (Filter.Eventually.of_forall fun w => div_nonneg hq (sq_nonneg _))]
    simp_rw [he2]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine (mul_le_mul_right h2 _).trans_eq ?_
    rw [← ENNReal.ofReal_mul hq]
    congr 1
    ring
  · apply (ENNReal.ofReal_le_ofReal_iff (by positivity : 0 ≤ 4*A*q*(J:ℝ)/u)).mp
    rw [ofReal_integral_eq_lintegral_ofReal hi1 (Filter.Eventually.of_forall fun w => div_nonneg hq (hp w).le)]
    simp_rw [he1]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine (mul_le_mul_right h1 _).trans_eq ?_
    rw [← ENNReal.ofReal_mul hq]
    congr 1
    ring

/-- The weighted integral, from the same generic Part E argument. -/
theorem ratio_weighted_dwell_of_single (a b t u A q r J : ℝ) (ht : t ∈ Icc a b)
    (hu : 0 < u) (hA : 0 ≤ A) (hq : 0 ≤ q) (hr : 0 < r) (hJ : 0 ≤ J)
    (ρ : ℝ → ℝ) (hc : Continuous ρ) (hpos : ∀ w,0 < ρ w)
    (hmin : r ≤ ρ t) (hgap : ∀ w ∈ Icc a b, |t-w| ≤ A*(ρ t+ρ w)/u)
    (h2 : (∫ w in Icc a b,q/(ρ w)^2) ≤ 8*A*q/(r*u))
    (h1 : (∫ w in Icc a b,q/ρ w) ≤ 4*A*q*J/u) :
    (∫ w in Icc a b, |t-w| * (q/(ρ w)^2)) ≤
      (8+4*J)*A^2*q*ρ t/(r*u^2) := by
  let g : ℝ → ℝ := fun w => q/(ρ w)^2
  let f : ℝ → ℝ := fun w => q/ρ w
  have hg : Continuous g := continuous_const.div (hc.pow 2) fun w => pow_ne_zero _ (hpos w).ne'
  have hf : Continuous f := continuous_const.div hc fun w => (hpos w).ne'
  have hle : ∀ w ∈ Icc a b, |t-w| * g w ≤ (A/u)*(ρ t*g w+f w) := by
    intro w hw
    have hnon : 0 ≤ g w := div_nonneg hq (sq_nonneg _)
    calc
      _ ≤ (A*(ρ t+ρ w)/u)*g w := mul_le_mul_of_nonneg_right (hgap w hw) hnon
      _ = _ := by dsimp [g,f]; field_simp [hu.ne',(hpos w).ne']
  have hcg : Continuous (fun w => |t-w| * g w) := (continuous_const.sub continuous_id).abs.mul hg
  have hcf : Continuous (fun w => (A/u)*(ρ t*g w+f w)) :=
    continuous_const.mul ((continuous_const.mul hg).add hf)
  change (∫ w in Icc a b, |t-w| * g w) ≤ _
  calc
    _ ≤ ∫ w in Icc a b,(A/u)*(ρ t*g w+f w) :=
      setIntegral_mono_on (hcg.continuousOn.integrableOn_compact isCompact_Icc)
        (hcf.continuousOn.integrableOn_compact isCompact_Icc) measurableSet_Icc hle
    _ = (A/u)*(ρ t*(∫ w in Icc a b,g w)+∫ w in Icc a b,f w) := by
      rw [integral_const_mul,integral_add ((hg.continuousOn.integrableOn_compact isCompact_Icc).const_mul (ρ t))
        (hf.continuousOn.integrableOn_compact isCompact_Icc),integral_const_mul]
    _ ≤ (A/u)*(ρ t*(8*A*q/(r*u))+4*A*q*J/u) :=
      mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left h2 (hpos t).le) h1) (div_nonneg hA hu.le)
    _ ≤ _ := by
      field_simp [hu.ne',hr.ne']
      nlinarith [mul_nonneg (mul_nonneg (sq_nonneg A) (mul_nonneg hq hJ)) (sub_nonneg.mpr hmin)]


end ChaosF.Proofs
