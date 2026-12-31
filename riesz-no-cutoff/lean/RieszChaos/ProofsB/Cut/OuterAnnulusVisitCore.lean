module

public import RieszChaos.ProofsB.ShgL2Core

@[expose] public section
namespace RieszChaos.ProofsB
open Set MeasureTheory Filter
open scoped ENNReal

set_option maxHeartbeats 550000 in
/-- Two-visit second moment for an arbitrary sampling law. The flow enters
only through the joint visit event and its integrated second moment. -/
theorem cut_outer_visit_l2_of_mass {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {V : Set (ℝ × X)} (hV : MeasurableSet V)
    {α d K M r h : ℝ} (hK : 0 ≤ K) (hM : 0 ≤ M) (hr : 0 < r) (hr₁ : r ≤ 1)
    (hh : 0 ≤ h) (hh₁ : h ≤ 1) (hd : 0 ≤ d) (hdα : d ≤ 2-α)
    (hvisit : (∫⁻ z, (∫⁻ u in Ioc (0:ℝ) h, V.indicator (fun _ => (1:ℝ≥0∞)) (u,z))^2 ∂μ)
      ≤ ENNReal.ofReal (3*M*h*(2*r)^4))
    (L : ℝ → X → ℝ)
    (hL : ∀ u ∈ Ioc (0:ℝ) h, ∀ z,
      |L u z| ≤ K*(2:ℝ)^α*r^(-α)*V.indicator (fun _ => (1:ℝ)) (u,z)+K*r^(3-α)) :
    (∫⁻ z, ENNReal.ofReal ((∫ u in (0:ℝ)..h, L u z)^2) ∂μ) ≤
      ENNReal.ofReal ((10*(K*(2:ℝ)^α+K)*(1+M))^2*h*r^(2*d)) := by
  let A := K*(2:ℝ)^α*r^(-α)
  let B := K*r^(3-α)
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  let I (u : ℝ) (z : X) := V.indicator (fun _ => (1:ℝ)) (u,z)
  let J (z : X) := ∫ u in (0:ℝ)..h, I u z
  let Jₑ (z : X) := ∫⁻ u in Ioc (0:ℝ) h, V.indicator (fun _ => (1:ℝ≥0∞)) (u,z)
  have hi (z : X) : IntervalIntegrable (fun u => I u z) volume 0 h := by
    let S := (fun u : ℝ => (u,z)) ⁻¹' V
    have hS : MeasurableSet S := hV.preimage (measurable_id.prodMk measurable_const)
    refine (intervalIntegrable_iff_integrableOn_Ioc_of_le hh).2 ?_
    exact (integrableOn_const (measure_Ioc_lt_top.ne)).indicator hS
  have hJ (z : X) : 0 ≤ J z :=
    intervalIntegral.integral_nonneg hh fun _ _ => indicator_nonneg (fun _ _ => zero_le_one) _
  have hJe (z : X) : ENNReal.ofReal (J z) = Jₑ z := by
    unfold J Jₑ
    rw [intervalIntegral.integral_of_le hh, ofReal_integral_eq_lintegral_ofReal (hi z).1
      (ae_of_all _ fun _ => indicator_nonneg (fun _ _ => zero_le_one) _)]
    apply lintegral_congr
    intro u
    by_cases hu : (u,z) ∈ V
    · simp [I,indicator_of_mem hu]
    · simp [I,indicator_of_notMem hu]
  have hrow (z : X) : |∫ u in (0:ℝ)..h, L u z| ≤ A*J z+B*h := by
    have hb := intervalIntegral.norm_integral_le_of_norm_le (f := fun u => L u z) hh
      (Eventually.of_forall fun u hu => by rw [Real.norm_eq_abs]; exact hL u hu z)
      (((hi z).const_mul A).add intervalIntegrable_const)
    rw [Real.norm_eq_abs,intervalIntegral.integral_add ((hi z).const_mul A) intervalIntegrable_const,
      intervalIntegral.integral_const_mul,intervalIntegral.integral_const,sub_zero,smul_eq_mul] at hb
    change |∫ u in (0:ℝ)..h, L u z| ≤ A * J z + h * B at hb
    rwa [mul_comm h B] at hb
  have hpoint (z : X) :
      ENNReal.ofReal ((∫ u in (0:ℝ)..h, L u z)^2) ≤
        ENNReal.ofReal (2*A^2)*(Jₑ z)^2+ENNReal.ofReal (2*B^2*h^2) := by
    rw [← hJe z,← ENNReal.ofReal_pow (hJ z),← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have hb := pow_le_pow_left₀ (abs_nonneg _) (hrow z) 2
    rw [sq_abs] at hb
    nlinarith only [hb,sq_nonneg (A*J z-B*h)]
  have hJm : Measurable Jₑ := by
    have hq : Measurable (Function.uncurry (fun z u =>
        V.indicator (fun _ => (1:ℝ≥0∞)) (u,z))) := (measurable_const.indicator hV).comp measurable_swap
    exact hq.lintegral_prod_right'
  have hn := shg_numeric (α := α) (d := d) (K := K) (a := (2:ℝ)^α)
    (s1 := M) hK (by positivity) hM hr hr₁ hh hh₁ hdα hd
  calc
    _ ≤ ∫⁻ z, ENNReal.ofReal (2*A^2)*(Jₑ z)^2+ENNReal.ofReal (2*B^2*h^2) ∂μ :=
      lintegral_mono hpoint
    _ = ENNReal.ofReal (2*A^2)*(∫⁻ z, (Jₑ z)^2 ∂μ)+ENNReal.ofReal (2*B^2*h^2) := by
      rw [lintegral_add_right _ measurable_const,lintegral_const_mul _ (hJm.pow_const 2),
        lintegral_const,measure_univ,mul_one]
    _ ≤ ENNReal.ofReal (2*A^2)*ENNReal.ofReal (3*M*h*(2*r)^4)+ENNReal.ofReal (2*B^2*h^2) :=
      add_le_add (mul_le_mul' le_rfl hvisit) le_rfl
    _ = ENNReal.ofReal (2*A^2*(3*M*h*(2*r)^4)+2*B^2*h^2) := by
      rw [ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      exact (ENNReal.ofReal_mul (by positivity)).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal hn

end RieszChaos.ProofsB
