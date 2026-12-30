module

public import RieszChaos.ProofsB.Lead.TnsFub
public import RieszChaos.ProofsB.Lead.TnsKer
public import RieszChaos.ProofsB.Lead.TnsPlane3

@[expose] public section
open MeasureTheory Set Real Filter Topology
open scoped ENNReal InnerProduct InnerProductSpace RealInnerProductSpace
namespace RieszChaos.ProofsB

lemma tns_A_meas (a : EuclideanSpace ℝ (Fin 3)) :
    Measurable (fun p : EuclideanSpace ℝ (Fin 3) × ℝ => tns_A a p.1 p.2) := by
  unfold tns_A
  have h1 : Measurable (fun p : EuclideanSpace ℝ (Fin 3) × ℝ => inner ℝ a p.1) :=
    Measurable.inner measurable_const measurable_fst
  have h2 : Measurable (fun p : EuclideanSpace ℝ (Fin 3) × ℝ =>
      (2 / √π) * (p.2 ^ (1 / 2 : ℝ) * exp (-(p.2 * ‖p.1‖ ^ 2)))) := by
    fun_prop
  exact h1.mul h2

lemma tns_F_meas (a b q : EuclideanSpace ℝ (Fin 3)) :
    Measurable (fun p : EuclideanSpace ℝ (Fin 3) × (ℝ × ℝ) =>
      tns_A a p.1 p.2.1 * tns_A b (p.1 + q) p.2.2) := by
  have hA : Measurable (fun p : EuclideanSpace ℝ (Fin 3) × (ℝ × ℝ) => tns_A a p.1 p.2.1) :=
    (tns_A_meas a).comp (measurable_fst.prodMk measurable_snd.fst)
  have hB : Measurable (fun p : EuclideanSpace ℝ (Fin 3) × (ℝ × ℝ) =>
      tns_A b (p.1 + q) p.2.2) :=
    (tns_A_meas b).comp ((measurable_fst.add_const q).prodMk measurable_snd.snd)
  exact hA.mul hB

lemma tns_inner_y (a b q : EuclideanSpace ℝ (Fin 3)) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    ∫ y : EuclideanSpace ℝ (Fin 3), tns_A a y s * tns_A b (y + q) t
      = (2 / √π) ^ 2 * (s ^ (1 / 2 : ℝ) * t ^ (1 / 2 : ℝ)) * tns_Jint a b q s t := by
  have h : ∀ y : EuclideanSpace ℝ (Fin 3), tns_A a y s * tns_A b (y + q) t
      = (2 / √π) ^ 2 * (s ^ (1 / 2 : ℝ) * t ^ (1 / 2 : ℝ)) *
        (inner ℝ a y * inner ℝ b (y + q) * exp (-(s * ‖y‖ ^ 2)) * exp (-(t * ‖y + q‖ ^ 2))) :=
    fun y => tns_A_mul a b q y s t
  simp only [h]
  rw [integral_const_mul]
  rfl

lemma tns_mu_int (a b q : EuclideanSpace ℝ (Fin 3)) (hq : q ≠ 0) :
    Integrable (fun p : EuclideanSpace ℝ (Fin 3) × (ℝ × ℝ) =>
      tns_A a p.1 p.2.1 * tns_A b (p.1 + q) p.2.2)
      (volume.prod ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ))))) := by
  have hd : 0 < ‖q‖ := norm_pos_iff.mpr hq
  rw [integrable_prod_iff (tns_F_meas a b q).aestronglyMeasurable]
  constructor
  · refine Filter.Eventually.of_forall fun y => ?_
    exact (tns_A_int a y).mul_prod (tns_A_int b (y + q))
  · have hN : ∀ y : EuclideanSpace ℝ (Fin 3),
        ∫ z : ℝ × ℝ, ‖tns_A a y z.1 * tns_A b (y + q) z.2‖
            ∂((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ))))
          = ‖inner ℝ a (rieszKernel 2 y) * inner ℝ b (rieszKernel 2 (y + q))‖ := by
      intro y
      simp only [norm_mul]
      rw [integral_prod_mul (fun s => ‖tns_A a y s‖) (fun t => ‖tns_A b (y + q) t‖),
        tns_norm_intval, tns_norm_intval]
    exact (tns_K_prod_int a b hq).norm.congr (Filter.Eventually.of_forall fun y => (hN y).symm)

lemma tns_main (a b q : EuclideanSpace ℝ (Fin 3)) (hq : q ≠ 0) :
    Integrable (fun y : EuclideanSpace ℝ (Fin 3) =>
      inner ℝ a (rieszKernel 2 y) * inner ℝ b (rieszKernel 2 (y + q))) ∧
    ∫ y : EuclideanSpace ℝ (Fin 3), inner ℝ a (rieszKernel 2 y) * inner ℝ b (rieszKernel 2 (y + q))
      = 2 * π / ‖q‖ * (inner ℝ a b - (‖q‖ ^ 2)⁻¹ * (inner ℝ a q * inner ℝ b q)) := by
  have hd : 0 < ‖q‖ := norm_pos_iff.mpr hq
  have hmu := tns_mu_int a b q hq
  refine ⟨tns_K_prod_int a b hq, ?_⟩
  have hB : ∀ y : EuclideanSpace ℝ (Fin 3),
      ∫ z : ℝ × ℝ, tns_A a y z.1 * tns_A b (y + q) z.2
          ∂((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ))))
        = inner ℝ a (rieszKernel 2 y) * inner ℝ b (rieszKernel 2 (y + q)) := by
    intro y
    have h := integral_prod_mul (μ := volume.restrict (Ioi (0 : ℝ)))
      (ν := volume.restrict (Ioi (0 : ℝ))) (fun s => tns_A a y s) (fun t => tns_A b (y + q) t)
    rw [h, tns_A_intval, tns_A_intval]
  rw [integral_congr_ae (Filter.Eventually.of_forall fun y => (hB y).symm),
    integral_integral_swap (f := fun (y : EuclideanSpace ℝ (Fin 3)) (z : ℝ × ℝ) =>
      tns_A a y z.1 * tns_A b (y + q) z.2) hmu]
  have hpt : ∀ᵐ z ∂((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ)))),
      ∫ y : EuclideanSpace ℝ (Fin 3), tns_A a y z.1 * tns_A b (y + q) z.2
        = 4 * √π * (inner ℝ a b / 2 * tns_Q (1 / 2) ‖q‖ z.1 z.2
            - (inner ℝ a q * inner ℝ b q) * tns_Q (3 / 2) ‖q‖ z.1 z.2) := by
    filter_upwards [tns_ae_pos] with z hz
    rw [tns_inner_y a b q hz.1 hz.2, tns_J_eval hz.1 hz.2]
    exact tns_K_pt z.1 z.2 (inner ℝ a b) (inner ℝ a q * inner ℝ b q) ‖q‖ hz.1 hz.2
  rw [integral_congr_ae hpt]
  have hQ1 : Integrable (fun z : ℝ × ℝ => inner ℝ a b / 2 * tns_Q (1 / 2) ‖q‖ z.1 z.2)
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ)))) :=
    (tns_Q_integrable (by norm_num) hd).const_mul _
  have hQ3 : Integrable (fun z : ℝ × ℝ => (inner ℝ a q * inner ℝ b q) * tns_Q (3 / 2) ‖q‖ z.1 z.2)
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ)))) :=
    (tns_Q_integrable (by norm_num) hd).const_mul _
  rw [integral_const_mul, integral_sub hQ1 hQ3, integral_const_mul, integral_const_mul,
    tns_Q_value (by norm_num) hd, tns_Q_value (by norm_num) hd, tns_gamma_three_half,
    Real.Gamma_one_half_eq]
  have e1 : (‖q‖ ^ 2) ^ (-(1 / 2 : ℝ)) = ‖q‖⁻¹ := by
    rw [Real.rpow_neg (sq_nonneg _), ← Real.sqrt_eq_rpow, Real.sqrt_sq hd.le]
  have e3 : (‖q‖ ^ 2) ^ (-(3 / 2 : ℝ)) = (‖q‖ ^ 3)⁻¹ := by
    rw [Real.rpow_neg (sq_nonneg _), tns_three_half (sq_nonneg _), Real.sqrt_sq hd.le]
  rw [e1, e3]
  have hpi : √π * √π = π := Real.mul_self_sqrt Real.pi_pos.le
  generalize hw : √π = w at hpi ⊢
  rw [← hpi]
  field_simp
  ring

end RieszChaos.ProofsB
