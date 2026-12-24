module
public import RieszChaos.Proofs.PosteriorGaussianDensity
public import RieszChaos.Proofs.CubeQuadratic
public import Mathlib.Probability.Moments.Variance

@[expose] public section
namespace RieszChaos.Proofs
open MeasureTheory ProbabilityTheory Set Matrix
open scoped ENNReal MatrixOrder Matrix.Norms.L2Operator

theorem gaussian_coordinate_tail {ell : ℕ} (B : Mat ell) (hB : B.PosDef)
    (c C r : ℝ) (hc : 0<c) (hr : 0<r)
    (hb : matrixSpectralBounds c C B) (i : Fin ell) :
    gaussianWithPrecision B {x | r≤|x i|} ≤ ENNReal.ofReal (c⁻¹/r^2) := by
  let μ := gaussianWithPrecision B
  haveI : IsProbabilityMeasure μ := by unfold μ gaussianWithPrecision; infer_instance
  haveI : IsGaussian μ := by unfold μ gaussianWithPrecision; infer_instance
  let L := EuclideanSpace.proj (𝕜:=ℝ) i
  have hm : MemLp (fun x : Space ell => x i) 2 μ := L.comp_memLp' IsGaussian.memLp_two_id
  have hmean : (∫ x : Space ell, x i ∂μ)=0 := by
    change (∫ x : Space ell, L x ∂μ)=0
    rw [L.integral_comp_id_comm IsGaussian.integrable_id,show (∫ x : Space ell, x ∂μ)=0 from integral_id_multivariateGaussian, map_zero]
  have hvar : Var[fun x : Space ell => x i; μ]=B⁻¹ i i := variance_eval_multivariateGaussian hB.inv.posSemidef i
  have htail := meas_ge_le_variance_div_sq hm hr
  rw [hmean,hvar] at htail
  simp only [sub_zero] at htail
  apply htail.trans
  apply ENNReal.ofReal_le_ofReal
  apply div_le_div_of_nonneg_right _ (sq_nonneg r)
  exact (le_abs_self _).trans ((Matrix.norm_apply_le_l2_opNorm _ _ _).trans (spectral_inverse_norm_bound B hB c C hc hb))

theorem gaussian_cube_tail {ell : ℕ} (B : Mat ell) (hB : B.PosDef)
    (c C d r : ℝ) (hc : 0<c) (hr : 0<r)
    (hb : matrixSpectralBounds c C B) (o z : Space ell)
    (hz : z∈cube o (d-r)) :
    ((gaussianWithPrecision B).map (fun x => x+z)) (cube o d)ᶜ ≤
      ENNReal.ofReal ((ell:ℝ)*c⁻¹/r^2) := by
  rw [Measure.map_apply (by fun_prop) (cube_closed o d).measurableSet.compl]
  have hsub : (fun x : Space ell => x+z) ⁻¹' (cube o d)ᶜ ⊆
      ⋃ i : Fin ell, {x : Space ell | r≤|x i|} := by
    intro x hx
    by_contra! hn
    have hh (i : Fin ell) : |x i|<r := by
      apply lt_of_not_ge
      intro hi
      exact hn (mem_iUnion.mpr ⟨i,hi⟩)
    have hh' : x+z∈cube o d := by
      intro i
      change |x i+z i-o i|≤d
      rw [show x i+z i-o i=x i+(z i-o i) by ring]
      exact (abs_add_le _ _).trans (by linarith [hh i,hz i])
    exact hx hh'
  calc
    _ ≤ gaussianWithPrecision B (⋃ i : Fin ell, {x : Space ell | r≤|x i|}) := measure_mono hsub
    _ ≤ ∑ i : Fin ell, gaussianWithPrecision B {x | r≤|x i|} := measure_iUnion_fintype_le _ _
    _ ≤ ∑ _i : Fin ell, ENNReal.ofReal (c⁻¹/r^2) := Finset.sum_le_sum fun i _ => gaussian_coordinate_tail B hB c C r hc hr hb i
    _ = _ := by
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
      rw [←ENNReal.ofReal_natCast,←ENNReal.ofReal_mul (by positivity),←mul_div_assoc]

theorem gaussian_cube_mass {ell : ℕ} (B : Mat ell) (hB : B.PosDef)
    (c C d r : ℝ) (hc : 0<c) (hr : 0<r)
    (hb : matrixSpectralBounds c C B) (o z : Space ell)
    (hz : z∈cube o (d-r)) (hsmall : (ell:ℝ)*c⁻¹/r^2<1) :
    ENNReal.ofReal (1-(ell:ℝ)*c⁻¹/r^2) ≤
      ((gaussianWithPrecision B).map (fun x => x+z)) (cube o d) := by
  let μ := (gaussianWithPrecision B).map (fun x => x+z)
  haveI : IsProbabilityMeasure μ := by dsimp [μ,gaussianWithPrecision]; infer_instance
  have h := gaussian_cube_tail B hB c C d r hc hr hb o z hz
  have hsum := measure_add_measure_compl (μ := μ) (cube_closed o d).measurableSet
  rw [measure_univ] at hsum
  have h2 : 1≤μ (cube o d)+ENNReal.ofReal ((ell:ℝ)*c⁻¹/r^2) := hsum.ge.trans (add_le_add le_rfl h)
  have hh : ENNReal.ofReal (1-(ell:ℝ)*c⁻¹/r^2) = 1-ENNReal.ofReal ((ell:ℝ)*c⁻¹/r^2) := by
    rw [ENNReal.ofReal_sub 1 (by positivity),ENNReal.ofReal_one]
  rw [hh]
  exact tsub_le_iff_right.mpr h2

end RieszChaos.Proofs
