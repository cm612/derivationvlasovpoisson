module

public import RieszChaos.ProofsB.Lead.TnsGauss4

@[expose] public section
open MeasureTheory Set Real
namespace RieszChaos.ProofsB

lemma tns_L_all {b : ℝ} (hb : 0 < b) (i : Fin 3) :
    Integrable (fun x : Fin 3 → ℝ => x i * tns_E3 b x) ∧
    ∫ x : Fin 3 → ℝ, x i * tns_E3 b x = 0 := by
  have hi : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
  rcases hi with rfl | rfl | rfl
  · have e : (fun x : Fin 3 → ℝ => x 0 * tns_E3 b x)
        = fun x => tns_e1 b (x 0) * tns_e0 b (x 1) * tns_e0 b (x 2) := by
      funext x; simp only [tns_E3, tns_e0, tns_e1]; ring
    rw [e]
    refine ⟨tns_P_int _ _ _ (tns_e1_int hb) (tns_e0_int hb) (tns_e0_int hb), ?_⟩
    rw [tns_t4, tns_e1_val]; ring
  · have e : (fun x : Fin 3 → ℝ => x 1 * tns_E3 b x)
        = fun x => tns_e0 b (x 0) * tns_e1 b (x 1) * tns_e0 b (x 2) := by
      funext x; simp only [tns_E3, tns_e0, tns_e1]; ring
    rw [e]
    refine ⟨tns_P_int _ _ _ (tns_e0_int hb) (tns_e1_int hb) (tns_e0_int hb), ?_⟩
    rw [tns_t4, tns_e1_val]; ring
  · have e : (fun x : Fin 3 → ℝ => x 2 * tns_E3 b x)
        = fun x => tns_e0 b (x 0) * tns_e0 b (x 1) * tns_e1 b (x 2) := by
      funext x; simp only [tns_E3, tns_e0, tns_e1]; ring
    rw [e]
    refine ⟨tns_P_int _ _ _ (tns_e0_int hb) (tns_e0_int hb) (tns_e1_int hb), ?_⟩
    rw [tns_t4, tns_e1_val]; ring

/-- Expansion of a bilinear Gaussian moment into the nine monomial moments. -/
lemma tns_bilin {b : ℝ} (hb : 0 < b) (a c : EuclideanSpace ℝ (Fin 3)) :
    ∫ x : Fin 3 → ℝ, (∑ i, a i * x i) * (∑ j, c j * x j) * tns_E3 b x
      = ∑ i, ∑ j, a i * c j * ∫ x : Fin 3 → ℝ, x i * x j * tns_E3 b x := by
  have h1 : ∀ x : Fin 3 → ℝ, (∑ i, a i * x i) * (∑ j, c j * x j) * tns_E3 b x
      = ∑ i, ∑ j, a i * c j * (x i * x j * tns_E3 b x) := by
    intro x
    rw [Finset.sum_mul_sum]
    simp only [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  simp_rw [h1]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _
    (fun j _ => (tns_M_all hb i j).1.const_mul _))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ (fun j _ => (tns_M_all hb i j).1.const_mul _)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_const_mul]

lemma tns_gauss_zero {b : ℝ} (hb : 0 < b) :
    ∫ z : EuclideanSpace ℝ (Fin 3), exp (-(b * ‖z‖ ^ 2)) = (√(π / b)) ^ 3 := by
  rw [tns_t3]
  simp only [tns_norm_exp]
  unfold tns_E3
  rw [tns_t4, tns_e0_val hb]; ring

lemma tns_gauss_lin {b : ℝ} (hb : 0 < b) (a : EuclideanSpace ℝ (Fin 3)) :
    ∫ z : EuclideanSpace ℝ (Fin 3), inner ℝ a z * exp (-(b * ‖z‖ ^ 2)) = 0 := by
  rw [tns_t3]
  simp only [tns_inner_sum, PiLp.toLp_apply, tns_norm_exp]
  have h1 : ∀ x : Fin 3 → ℝ, (∑ i, a i * x i) * tns_E3 b x
      = ∑ i, a i * (x i * tns_E3 b x) := by
    intro x; rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  simp_rw [h1]
  rw [integral_finsetSum _ (fun i _ => (tns_L_all hb i).1.const_mul _)]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [integral_const_mul, (tns_L_all hb i).2, mul_zero]

lemma tns_gauss_quad {b : ℝ} (hb : 0 < b) (a c : EuclideanSpace ℝ (Fin 3)) :
    ∫ z : EuclideanSpace ℝ (Fin 3), inner ℝ a z * inner ℝ c z * exp (-(b * ‖z‖ ^ 2))
      = inner ℝ a c * ((√(π / b)) ^ 3 / (2 * b)) := by
  rw [tns_t3]
  simp only [tns_inner_sum, PiLp.toLp_apply, tns_norm_exp]
  rw [tns_bilin hb a c]
  simp only [(tns_M_all hb _ _).2, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
    ite_true, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

lemma tns_gauss_int0 {b : ℝ} (hb : 0 < b) :
    Integrable (fun z : EuclideanSpace ℝ (Fin 3) => exp (-(b * ‖z‖ ^ 2))) := by
  rw [tns_int_transfer]
  simp only [tns_norm_exp]
  exact tns_P_int _ _ _ (tns_e0_int hb) (tns_e0_int hb) (tns_e0_int hb)

lemma tns_gauss_int1 {b : ℝ} (hb : 0 < b) (a : EuclideanSpace ℝ (Fin 3)) :
    Integrable (fun z : EuclideanSpace ℝ (Fin 3) => inner ℝ a z * exp (-(b * ‖z‖ ^ 2))) := by
  rw [tns_int_transfer]
  simp only [tns_inner_sum, PiLp.toLp_apply, tns_norm_exp]
  have h1 : ∀ x : Fin 3 → ℝ, (∑ i, a i * x i) * tns_E3 b x
      = ∑ i, a i * (x i * tns_E3 b x) := by
    intro x; rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  simp_rw [h1]
  exact integrable_finsetSum _ (fun i _ => (tns_L_all hb i).1.const_mul _)

lemma tns_gauss_int2 {b : ℝ} (hb : 0 < b) (a c : EuclideanSpace ℝ (Fin 3)) :
    Integrable (fun z : EuclideanSpace ℝ (Fin 3) =>
      inner ℝ a z * inner ℝ c z * exp (-(b * ‖z‖ ^ 2))) := by
  rw [tns_int_transfer]
  simp only [tns_inner_sum, PiLp.toLp_apply, tns_norm_exp]
  have h1 : ∀ x : Fin 3 → ℝ, (∑ i, a i * x i) * (∑ j, c j * x j) * tns_E3 b x
      = ∑ i, ∑ j, a i * c j * (x i * x j * tns_E3 b x) := by
    intro x
    rw [Finset.sum_mul_sum]
    simp only [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  simp_rw [h1]
  exact integrable_finsetSum _ (fun i _ => integrable_finsetSum _
    (fun j _ => (tns_M_all hb i j).1.const_mul _))

end RieszChaos.ProofsB
