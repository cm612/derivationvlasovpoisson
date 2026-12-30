module

public import RieszChaos.ProofsB.IndEbA
public import RieszChaos.ProofsB.IndDbMeas

@[expose] public section

open MeasureTheory Filter Set
open scoped ENNReal

namespace RieszChaos.ProofsB

/-- The two row bounds multiply to control the square moment of the
outer force triple. -/
theorem varSup_outer_triple {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hf : BaseProfile α T f) (hα : IsRieszExponent α)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {Φ : ℝ → ℝ → Phase → Phase}
    (hΦ : IsVlasovFrame α T f Φ) {r h s : ℝ} (hr : 0 < r) (hh : 0 < h)
    (hs : s ∈ Icc (0 : ℝ) T) {b A B : ℝ}
    (ha : ∀ x, (∫⁻ y, ENNReal.ofReal (shlGrad T h α χ r f Φ s x y ^ 2)
        ∂vlasovMeasure f s) ≤ ENNReal.ofReal (A^2))
    (hb : ∀ x, (∫⁻ z, ENNReal.ofReal (‖ind_kout α f b s x z‖ ^ 2)
        ∂vlasovMeasure f s) ≤ ENNReal.ofReal (B^2)) :
    let m := fun x y z => ind_g T h α χ r f Φ s x y (ind_kout α f b s x z)
    (∫ x : Fin 3 → Phase, m (x 0) (x 1) (x 2) ^ 2
      ∂(Measure.pi fun _ : Fin 3 => vlasovMeasure f s)) ≤ (A * B)^2 := by
  intro m
  let μ := vlasovMeasure f s
  let _ : IsProbabilityMeasure μ := hf.isProbabilityMeasure_vlasovMeasure hΦ
    ⟨hs.1, by linarith [hs.2]⟩
  let ν := Measure.pi (fun _ : Fin 3 => μ)
  let G := shlGrad T h α χ r f Φ s
  let K := ind_kout α f b s
  have hd := indd_shlP_differentiable hα hf hΦ hχ hr hh hs
  have hGm : Measurable (Function.uncurry G) := inddb_shlGrad_meas hd
  have hKm : Measurable (Function.uncurry K) := inddb_ind_kout_meas (f := f) (s := s) α b
  let X (x : Fin 3 → Phase) := m (x 0) (x 1) (x 2)^2
  change (∫ x, X x ∂ν) ≤ (A*B)^2
  by_cases hXi : Integrable X ν
  · have hpoint (x y z : Phase) :
        ENNReal.ofReal (m x y z ^ 2) ≤ ENNReal.ofReal (G x y ^ 2) * ENNReal.ofReal (‖K x z‖ ^ 2) := by
      rw [← ENNReal.ofReal_mul (sq_nonneg _), ← mul_pow]
      apply ENNReal.ofReal_le_ofReal
      rw [← sq_abs (m x y z)]
      exact pow_le_pow_left₀ (abs_nonneg _) (by
        rw [← Real.norm_eq_abs]
        exact indd_ind_g_le hd x y (K x z)) 2
    have hL : (∫⁻ x, ENNReal.ofReal (X x) ∂ν) ≤ ENNReal.ofReal ((A*B)^2) := by
      rw [mul_pow, ENNReal.ofReal_mul (sq_nonneg A)]
      refine (lintegral_mono (fun x : Fin 3 → Phase => hpoint (x 0) (x 1) (x 2))).trans ?_
      exact indeb_fin3_prod_bound μ (fun x y => ENNReal.ofReal (G x y ^ 2))
        (fun x y => ENNReal.ofReal (‖K x y‖ ^ 2))
        (hGm.pow_const 2).ennreal_ofReal (hKm.norm.pow_const 2).ennreal_ofReal _ _ ha hb
    have hX0 (x : Fin 3 → Phase) : 0 ≤ X x := sq_nonneg _
    rw [← ofReal_integral_eq_lintegral_ofReal hXi (Eventually.of_forall hX0)] at hL
    exact (ENNReal.ofReal_le_ofReal_iff (sq_nonneg (A*B))).mp hL
  · rw [integral_undef hXi]
    exact sq_nonneg _

end RieszChaos.ProofsB
