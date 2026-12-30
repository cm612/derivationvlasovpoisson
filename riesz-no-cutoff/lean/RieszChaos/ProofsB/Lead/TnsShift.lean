module

public import RieszChaos.ProofsB.Lead.TnsKer
public import RieszChaos.ProofsB.Lead.TnsGauss5

@[expose] public section
open MeasureTheory Set Real
open scoped ENNReal
namespace RieszChaos.ProofsB

/-- The two-centre Gaussian moment `∫ ⟪a,y⟫ ⟪b,y+q⟫ e^{-s|y|^2 - t|y+q|^2} dy`. -/
noncomputable def tns_Jint (a b q : EuclideanSpace ℝ (Fin 3)) (s t : ℝ) : ℝ :=
  ∫ y : EuclideanSpace ℝ (Fin 3),
    inner ℝ a y * inner ℝ b (y + q) * exp (-(s * ‖y‖ ^ 2)) * exp (-(t * ‖y + q‖ ^ 2))

lemma tns_A_mul (a b q y : EuclideanSpace ℝ (Fin 3)) (s t : ℝ) :
    tns_A a y s * tns_A b (y + q) t
      = (2 / √π) ^ 2 * (s ^ (1 / 2 : ℝ) * t ^ (1 / 2 : ℝ))
        * (inner ℝ a y * inner ℝ b (y + q) * exp (-(s * ‖y‖ ^ 2)) * exp (-(t * ‖y + q‖ ^ 2))) := by
  unfold tns_A
  ring

lemma tns_shift_exp {a b q : EuclideanSpace ℝ (Fin 3)} {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (z : EuclideanSpace ℝ (Fin 3)) :
    exp (-(s * ‖z - (t / (s + t)) • q‖ ^ 2)) * exp (-(t * ‖z - (t / (s + t)) • q + q‖ ^ 2))
      = exp (-(s * t / (s + t) * ‖q‖ ^ 2)) * exp (-((s + t) * ‖z‖ ^ 2)) := by
  rw [← Real.exp_add, ← Real.exp_add]
  congr 1
  have hm : s + t ≠ 0 := by linarith
  have hv : z - (t / (s + t)) • q + q = z + (s / (s + t)) • q := by
    have : s / (s + t) = 1 - t / (s + t) := by field_simp; ring
    rw [this, sub_smul, one_smul]; abel
  rw [hv, norm_sub_sq_real, norm_add_sq_real, real_inner_smul_right, real_inner_smul_right,
    norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs]
  field_simp
  ring

lemma tns_J_eval {a b q : EuclideanSpace ℝ (Fin 3)} {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    tns_Jint a b q s t
      = (√(π / (s + t))) ^ 3 * exp (-(s * t / (s + t) * ‖q‖ ^ 2))
        * (inner ℝ a b / (2 * (s + t)) - s * t / (s + t) ^ 2 * (inner ℝ a q * inner ℝ b q)) := by
  have hm : 0 < s + t := by linarith
  unfold tns_Jint
  rw [show (∫ y : EuclideanSpace ℝ (Fin 3),
      inner ℝ a y * inner ℝ b (y + q) * exp (-(s * ‖y‖ ^ 2)) * exp (-(t * ‖y + q‖ ^ 2)))
      = ∫ z : EuclideanSpace ℝ (Fin 3),
      inner ℝ a (z - (t / (s + t)) • q) * inner ℝ b (z - (t / (s + t)) • q + q)
        * exp (-(s * ‖z - (t / (s + t)) • q‖ ^ 2))
        * exp (-(t * ‖z - (t / (s + t)) • q + q‖ ^ 2)) from
      (integral_sub_right_eq_self (fun y : EuclideanSpace ℝ (Fin 3) =>
        inner ℝ a y * inner ℝ b (y + q) * exp (-(s * ‖y‖ ^ 2)) * exp (-(t * ‖y + q‖ ^ 2)))
        ((t / (s + t)) • q)).symm]
  have hpt : ∀ z : EuclideanSpace ℝ (Fin 3),
      inner ℝ a (z - (t / (s + t)) • q) * inner ℝ b (z - (t / (s + t)) • q + q)
        * exp (-(s * ‖z - (t / (s + t)) • q‖ ^ 2))
        * exp (-(t * ‖z - (t / (s + t)) • q + q‖ ^ 2))
      = exp (-(s * t / (s + t) * ‖q‖ ^ 2)) *
        ((inner ℝ a z * inner ℝ b z) * exp (-((s + t) * ‖z‖ ^ 2))
          + (s / (s + t) * inner ℝ b q) * (inner ℝ a z * exp (-((s + t) * ‖z‖ ^ 2)))
          - (t / (s + t) * inner ℝ a q) * (inner ℝ b z * exp (-((s + t) * ‖z‖ ^ 2)))
          - (t / (s + t) * inner ℝ a q) * (s / (s + t) * inner ℝ b q)
              * exp (-((s + t) * ‖z‖ ^ 2))) := by
    intro z
    have e := tns_shift_exp (a := a) (b := b) (q := q) hs ht z
    have hv : z - (t / (s + t)) • q + q = z + (s / (s + t)) • q := by
      have : s / (s + t) = 1 - t / (s + t) := by field_simp; ring
      rw [this, sub_smul, one_smul]; abel
    rw [show inner ℝ a (z - (t / (s + t)) • q) * inner ℝ b (z - (t / (s + t)) • q + q)
        * exp (-(s * ‖z - (t / (s + t)) • q‖ ^ 2)) * exp (-(t * ‖z - (t / (s + t)) • q + q‖ ^ 2))
        = (inner ℝ a (z - (t / (s + t)) • q) * inner ℝ b (z - (t / (s + t)) • q + q))
          * (exp (-(s * ‖z - (t / (s + t)) • q‖ ^ 2)) * exp (-(t * ‖z - (t / (s + t)) • q + q‖ ^ 2)))
        by ring, e, hv]
    simp only [inner_sub_right, inner_add_right, real_inner_smul_right]
    ring
  simp only [hpt]
  have hE := tns_gauss_zero hm
  have i0 := tns_gauss_int0 (b := s + t) hm
  have i1a := tns_gauss_int1 (b := s + t) hm a
  have i1b := tns_gauss_int1 (b := s + t) hm b
  have i2 := tns_gauss_int2 (b := s + t) hm a b
  have h1 : Integrable (fun z : EuclideanSpace ℝ (Fin 3) =>
      inner ℝ a z * inner ℝ b z * exp (-((s + t) * ‖z‖ ^ 2))) := i2
  have h2 : Integrable (fun z : EuclideanSpace ℝ (Fin 3) =>
      s / (s + t) * inner ℝ b q * (inner ℝ a z * exp (-((s + t) * ‖z‖ ^ 2)))) :=
    i1a.const_mul _
  have h3 : Integrable (fun z : EuclideanSpace ℝ (Fin 3) =>
      t / (s + t) * inner ℝ a q * (inner ℝ b z * exp (-((s + t) * ‖z‖ ^ 2)))) :=
    i1b.const_mul _
  have h4 : Integrable (fun z : EuclideanSpace ℝ (Fin 3) =>
      t / (s + t) * inner ℝ a q * (s / (s + t) * inner ℝ b q) * exp (-((s + t) * ‖z‖ ^ 2))) :=
    i0.const_mul _
  have k1 : Integrable (fun z : EuclideanSpace ℝ (Fin 3) =>
      inner ℝ a z * inner ℝ b z * exp (-((s + t) * ‖z‖ ^ 2))
        + s / (s + t) * inner ℝ b q * (inner ℝ a z * exp (-((s + t) * ‖z‖ ^ 2)))) := h1.add h2
  have k2 : Integrable (fun z : EuclideanSpace ℝ (Fin 3) =>
      inner ℝ a z * inner ℝ b z * exp (-((s + t) * ‖z‖ ^ 2))
        + s / (s + t) * inner ℝ b q * (inner ℝ a z * exp (-((s + t) * ‖z‖ ^ 2)))
        - t / (s + t) * inner ℝ a q * (inner ℝ b z * exp (-((s + t) * ‖z‖ ^ 2)))) := k1.sub h3
  rw [integral_const_mul, integral_sub k2 h4, integral_sub k1 h3, integral_add h1 h2,
    integral_const_mul (s / (s + t) * inner ℝ b q), integral_const_mul (t / (s + t) * inner ℝ a q),
    integral_const_mul (t / (s + t) * inner ℝ a q * (s / (s + t) * inner ℝ b q)), hE,
    tns_gauss_quad hm a b, tns_gauss_lin hm a, tns_gauss_lin hm b]
  field_simp
  ring

end RieszChaos.ProofsB
