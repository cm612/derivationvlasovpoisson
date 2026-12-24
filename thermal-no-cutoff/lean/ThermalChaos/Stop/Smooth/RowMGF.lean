module
public import ThermalChaos.Stop.Smooth.Gaussian
public import Mathlib.Probability.Moments.SubGaussian
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner

@[expose] public section
namespace ThermalChaos.StopSmoothProofs
open ThermalChaos MeasureTheory ProbabilityTheory Set InnerProductSpace
open scoped ENNReal RealInnerProductSpace

/-- Exact bounded-centred scalar Hoeffding factor, expressed as a lintegral
for use under finite products. -/
theorem scalar_hoeffding_lintegral {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (F : Ω → ℝ) (hF : Measurable F) (B : ℝ) (hB : 0 ≤ B)
    (hb : ∀ x, |F x| ≤ B) (hc : ∫ x,F x ∂μ = 0) (t : ℝ) :
    (∫⁻ x, ENNReal.ofReal (Real.exp (t*F x)) ∂μ) ≤
      ENNReal.ofReal (Real.exp (B^2*t^2/2)) := by
  have hg := hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero (a := -B) (b := B) hF.aemeasurable
    (Filter.Eventually.of_forall fun x => abs_le.mp (hb x)) hc
  have he := hg.mgf_le t
  unfold mgf at he
  have hparam : (((‖B- -B‖₊ / 2)^2 : NNReal) : ℝ) = B^2 := by
    simp [NNReal.coe_div,NNReal.coe_pow,Real.norm_eq_abs]
    rw [abs_of_nonneg (by positivity : 0 ≤ B+B)]
    ring
  rw [hparam] at he
  rw [← ofReal_integral_eq_lintegral_ofReal (hg.integrable_exp_mul t)
    (Filter.Eventually.of_forall fun _=>Real.exp_nonneg _)]
  exact ENNReal.ofReal_le_ofReal he

/-- Product bound for a normalized sum of centred vectors. The Gaussian
linearization of the squared norm avoids choosing a coordinate net. -/
theorem row_vector_linear_mgf {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (μ : Fin n → Measure Ω) [∀ i, IsProbabilityMeasure (μ i)]
    (F : Fin n → Ω → Pos) (hm : ∀ i, Measurable (F i))
    (B : ℝ) (hB : 0 ≤ B) (hb : ∀ i x, ‖F i x‖ ≤ B)
    (hc : ∀ i, ∫ x,F i x ∂μ i = 0) (N : ℕ) (hN : n ≤ N) (hN0 : 0 < N)
    (d : Pos) (θ : ℝ) :
    (∫⁻ X, ENNReal.ofReal (Real.exp (θ*inner ℝ d ((Real.sqrt N)⁻¹ • ∑ i, F i (X i))))
      ∂(Measure.pi μ)) ≤ ENNReal.ofReal (Real.exp (B^2*‖d‖^2*θ^2/2)) := by
  let t := θ/(Real.sqrt N)
  let G := fun i x => inner ℝ d (F i x)
  have hG (i : Fin n) : Measurable (G i) := measurable_const.inner (hm i)
  have hGb (i : Fin n) (x : Ω) : |G i x| ≤ B*‖d‖ := by
    exact (abs_real_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_left (hb i x) (norm_nonneg d)).trans_eq (mul_comm _ _))
  have hGc (i : Fin n) : ∫ x,G i x ∂μ i = 0 := by
    have hi : Integrable (F i) (μ i) := (integrable_const B).mono' (hm i).aestronglyMeasurable
      (Filter.Eventually.of_forall (hb i))
    change (∫ x,(innerSL ℝ d) (F i x) ∂μ i)=0
    rw [(innerSL ℝ d).integral_comp_comm hi,hc i,map_zero]
  have hEq : (fun X : Fin n → Ω => ENNReal.ofReal (Real.exp (θ*inner ℝ d ((Real.sqrt N)⁻¹ • ∑ i, F i (X i))))) =
      fun X => ∏ i, ENNReal.ofReal (Real.exp (t*G i (X i))) := by
    funext X
    rw [real_inner_smul_right,inner_sum]
    have he : θ*((Real.sqrt N)⁻¹*∑ i,G i (X i)) = ∑ i,t*G i (X i) := by
      rw [← Finset.mul_sum]; unfold t; ring
    rw [he,Real.exp_sum,ENNReal.ofReal_prod_of_nonneg (fun _ _ => Real.exp_nonneg _)]
  rw [hEq,CoulombCutoff.lintegral_fin_prod_pi (μ:=μ) (fun i x=>ENNReal.ofReal (Real.exp (t*G i x))) (fun i => (measurable_const.mul (hG i)).exp.ennreal_ofReal)]
  calc
    _ ≤ ∏ i : Fin n, ENNReal.ofReal (Real.exp ((B*‖d‖)^2*t^2/2)) :=
      Finset.prod_le_prod' fun i _ => scalar_hoeffding_lintegral (μ i) (G i) (hG i) _ (by positivity) (hGb i) (hGc i) t
    _ = ENNReal.ofReal (Real.exp ((n:ℝ)*((B*‖d‖)^2*t^2/2))) := by
      rw [← ENNReal.ofReal_prod_of_nonneg (fun _ _ => Real.exp_nonneg _),← Real.exp_sum]
      simp [Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := by
      apply ENNReal.ofReal_le_ofReal
      apply Real.exp_le_exp.mpr
      have hr : 0 < (N:ℝ) := by exact_mod_cast hN0
      have he : Real.sqrt (N:ℝ)^2 = N := Real.sq_sqrt hr.le
      unfold t
      rw [div_pow,he]
      have hn : (n:ℝ) ≤ N := by exact_mod_cast hN
      calc
        _ ≤ (N:ℝ)*((B*‖d‖)^2*(θ^2/N)/2) := mul_le_mul_of_nonneg_right hn (by positivity)
        _ = _ := by field_simp <;> ring

/-- Uniform exponential square moment, with coefficient 1/(8 B²), of a sum
scaled by sqrt N. The reference Gaussian is chosen with inverse temperature 2,
and the Gaussian linearization coefficient is 1/(√2 B). -/
theorem row_vector_square_mgf {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (μ : Fin n → Measure Ω) [∀ i, IsProbabilityMeasure (μ i)]
    (F : Fin n → Ω → Pos) (hm : ∀ i, Measurable (F i)) (B : ℝ) (hB : 0 < B)
    (hb : ∀ i x, ‖F i x‖ ≤ B) (hc : ∀ i, ∫ x,F i x ∂μ i = 0)
    (N : ℕ) (hN : n ≤ N) (hN0 : 0 < N) :
    (∫⁻ X, ENNReal.ofReal (Real.exp ((1/(4*B^2)) * ‖(Real.sqrt N)⁻¹ • ∑ i,F i (X i)‖^2))
      ∂(Measure.pi μ)) ≤ ENNReal.ofReal ((2:ℝ)^(3/2:ℝ)) := by
  let ν : Measure Pos := volume.withDensity (fun v => ENNReal.ofReal (maxwell 1 v))
  let P := Measure.pi μ
  let S := fun X : Fin n → Ω => (Real.sqrt N)⁻¹ • ∑ i,F i (X i)
  let θ := 1/(Real.sqrt 2*B)
  have hSm : Measurable S := by
    unfold S
    exact (Finset.measurable_sum _ fun i _ => (hm i).comp (measurable_pi_apply i)).const_smul ((Real.sqrt (N:ℝ))⁻¹)
  have hmeas : Measurable (fun p : (Fin n → Ω) × Pos => ENNReal.ofReal (Real.exp (θ*inner ℝ (S p.1) p.2))) :=
    ((measurable_const.mul ((hSm.comp measurable_fst).inner measurable_snd)).exp).ennreal_ofReal
  have ht : θ^2/2 = 1/(4*B^2) := by
    unfold θ
    rw [div_pow,mul_pow,Real.sq_sqrt (by norm_num)]
    ring
  have hG (X : Fin n → Ω) : ENNReal.ofReal (Real.exp ((1/(4*B^2))*‖S X‖^2)) =
      ∫⁻ d, ENNReal.ofReal (Real.exp (θ*inner ℝ (S X) d)) ∂ν := by
    rw [gauss_single_mgf 1 one_pos]
    congr 2
    rw [← ht]
    ring
  change (∫⁻ X, ENNReal.ofReal (Real.exp ((1/(4*B^2))*‖S X‖^2)) ∂P) ≤ _
  simp_rw [hG]
  rw [lintegral_lintegral_swap hmeas.aemeasurable]
  calc
    _ ≤ ∫⁻ d, ENNReal.ofReal (Real.exp (‖d‖^2/4)) ∂ν := by
      apply lintegral_mono
      intro d
      have he (X : Fin n→Ω) : inner ℝ (S X) d = inner ℝ d (S X) := real_inner_comm _ _
      simp_rw [he]
      apply (row_vector_linear_mgf μ F hm B hB.le hb hc N hN hN0 d θ).trans
      apply ENNReal.ofReal_le_ofReal
      apply Real.exp_le_exp.mpr
      rw [show θ^2=2*(1/(4*B^2)) by linarith [ht]]
      field_simp <;> exact le_rfl
    _ = _ := by
      unfold ν
      rw [lintegral_withDensity_eq_lintegral_mul _ (maxwell_continuous 1).measurable.ennreal_ofReal (by fun_prop)]
      have he : (fun v : Pos => ENNReal.ofReal (maxwell 1 v)*ENNReal.ofReal (Real.exp (‖v‖^2/4))) =
          fun v => ENNReal.ofReal ((2:ℝ)^(3/2:ℝ))*ENNReal.ofReal (maxwell (1/2) v) := by
        funext v
        rw [← ENNReal.ofReal_mul (maxwell_nonneg _ (by norm_num) _),← ENNReal.ofReal_mul (by positivity)]
        congr 1
        unfold maxwell
        rw [mul_assoc,← Real.exp_add,← mul_assoc,← Real.mul_rpow (by positivity) (by positivity)]
        congr 2 <;> ring
      change (∫⁻ v : Pos, ENNReal.ofReal (maxwell 1 v)*ENNReal.ofReal (Real.exp (‖v‖^2/4))) = _
      rw [he,lintegral_const_mul _ (maxwell_continuous (1/2)).measurable.ennreal_ofReal,
        ← ofReal_integral_eq_lintegral_ofReal (EquilibriumProofs.ea_maxwell (1/2) (by norm_num)).1
          (Filter.Eventually.of_forall (maxwell_nonneg _ (by norm_num))),
        (EquilibriumProofs.ea_maxwell (1/2) (by norm_num)).2,ENNReal.ofReal_one,mul_one]

end ThermalChaos.StopSmoothProofs
