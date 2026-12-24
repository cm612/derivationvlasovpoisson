module
public import RieszChaos.Proofs.PosteriorCubeAverage

@[expose] public section
namespace RieszChaos.Proofs
open MeasureTheory Set
open scoped ENNReal

theorem uniform_average_from_local {ell : ℕ} (a d r : ℝ) (ha : 0<a) (hd : 0<d) (hr : 0<r) (hrd : r≤d)
    (H : Euc ell → ℝ≥0∞) (hH : Measurable H) (T B : ℝ)
    (hT : 0≤T) (hB : 0≤B)
    (hloc : ∀ o∈cube (0:Euc ell) (a+d),
      (∫⁻ x in cube o r, H x)≤ENNReal.ofReal T*volume (cube o d)+ENNReal.ofReal B*volume (cube o r)) :
    (∫⁻ x, H x ∂(uniformParameterMeasure a ell))≤
      ENNReal.ofReal (((a+d)/a)^ell*((d/r)^ell*T+B)) := by
  let V := fun s : ℝ => (ENNReal.ofReal (2*s))^ell
  have hVa : V a≠0 := pow_ne_zero _ (ENNReal.ofReal_ne_zero_iff.mpr (by positivity))
  have hVr : V r≠0 := pow_ne_zero _ (ENNReal.ofReal_ne_zero_iff.mpr (by positivity))
  have hVa' : V a≠⊤ := ENNReal.pow_ne_top ENNReal.ofReal_ne_top
  have hVr' : V r≠⊤ := ENNReal.pow_ne_top ENNReal.ofReal_ne_top
  have hlow := cube_average_lower a d r hr.le hrd H hH
  have hup : (∫⁻ o in cube (0:Euc ell) (a+d), ∫⁻ x in cube o r, H x) ≤
      (ENNReal.ofReal T*V d+ENNReal.ofReal B*V r)*V (a+d) := by
    calc
      _ ≤ ∫⁻ o in cube (0:Euc ell) (a+d), (ENNReal.ofReal T*V d+ENNReal.ofReal B*V r) := by
        apply setLIntegral_mono' (cube_closed _ _).measurableSet
        intro o ho
        exact (hloc o ho).trans_eq (by rw [cube_volume o d hd.le,cube_volume o r hr.le])
      _ = _ := by rw [lintegral_const,Measure.restrict_apply MeasurableSet.univ,Set.univ_inter,cube_volume _ _ (by positivity)]
  have hfinal : V r*(∫⁻ x in cube (0:Euc ell) a, H x)≤
      (ENNReal.ofReal T*V d+ENNReal.ofReal B*V r)*V (a+d) := hlow.trans hup
  rw [uniformParameterMeasure_eq_volume a ha,lintegral_smul_measure,smul_eq_mul]
  change (V a)⁻¹*(∫⁻ x in cube (0:Euc ell) a,H x) ≤ _
  calc
    _ = (V a)⁻¹*(V r)⁻¹*(V r*(∫⁻ x in cube (0:Euc ell) a,H x)) := by
      symm
      rw [mul_assoc,←mul_assoc (V r)⁻¹ (V r),ENNReal.inv_mul_cancel hVr hVr',one_mul]
    _ ≤ (V a)⁻¹*(V r)⁻¹*((ENNReal.ofReal T*V d+ENNReal.ofReal B*V r)*V (a+d)) := by gcongr
    _ = _ := by
      have hvol (s : ℝ) (hs : 0<s) : V s=ENNReal.ofReal ((2*s)^ell) := by
        change (ENNReal.ofReal (2*s))^ell=_
        rw [ENNReal.ofReal_pow (by positivity)]
      rw [hvol a ha,hvol r hr,hvol d hd,hvol (a+d) (by positivity)]
      rw [←ENNReal.ofReal_inv_of_pos (by positivity),←ENNReal.ofReal_inv_of_pos (by positivity)]
      rw [←ENNReal.ofReal_mul (by positivity),←ENNReal.ofReal_mul hT,←ENNReal.ofReal_mul hB,
        ←ENNReal.ofReal_add (by positivity) (by positivity),←ENNReal.ofReal_mul (by positivity),←ENNReal.ofReal_mul (by positivity)]
      congr 1
      rw [div_pow,div_pow]
      simp only [mul_pow]
      field_simp
      <;> ring

end RieszChaos.Proofs
