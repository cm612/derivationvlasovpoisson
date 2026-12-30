module

public import RieszChaos.ProofsB.Lead.TnsInt

@[expose] public section
open MeasureTheory Set Real
open scoped ENNReal
namespace RieszChaos.ProofsB

/-- Substituted integrand `s^{p-1} u^p (1+u)^{-(p+2)} e^{-s u d^2/(1+u)}`. -/
noncomputable def tns_G (p d s u : ℝ) : ℝ :=
  s ^ (p - 1) * (u ^ p * (1 + u) ^ (-(p + 2))) * exp (-(s * (u * d ^ 2 / (1 + u))))

/-- The two-variable integrand `(st)^p (s+t)^{-(p+2)} e^{-st d^2/(s+t)}`. -/
noncomputable def tns_Q (p d s t : ℝ) : ℝ :=
  (s * t) ^ p * (s + t) ^ (-(p + 2)) * exp (-(s * t / (s + t) * d ^ 2))

lemma tns_one_dim_int : IntegrableOn (fun u : ℝ => (1 + u) ^ (-2 : ℝ)) (Ioi 0) := by
  have h := integrable_one_add_norm (μ := volume) (E := ℝ) (r := 2) (by simp)
  refine (h.integrableOn).congr_fun ?_ measurableSet_Ioi
  intro u hu
  simp only [Real.norm_eq_abs, abs_of_nonneg (le_of_lt (show (0:ℝ) < u from hu))]

lemma tns_pow_nonneg {u e : ℝ} (hu : 0 < u) : 0 ≤ u ^ e := Real.rpow_nonneg hu.le e

/-- Pointwise bound of the `u`-integrand by `s^{p-1} (1+u)^{-2}`. -/
lemma tns_G_le {p d s u : ℝ} (hp : 0 < p) (hs : 0 < s) (hu : 0 < u) :
    tns_G p d s u ≤ s ^ (p - 1) * (1 + u) ^ (-2 : ℝ) := by
  unfold tns_G
  have e1 : (1 + u) ^ (-(p + 2)) = (1 + u) ^ (-2 : ℝ) * (1 + u) ^ (-p) := by
    rw [← Real.rpow_add (by linarith)]; congr 1; ring
  have e2 : (1 + u) ^ p * (1 + u) ^ (-p) = 1 := by
    rw [← Real.rpow_add (by linarith)]; simp
  have h1 : u ^ p ≤ (1 + u) ^ p := Real.rpow_le_rpow hu.le (by linarith) hp.le
  have hX : u ^ p * (1 + u) ^ (-(p + 2)) ≤ (1 + u) ^ (-2 : ℝ) := by
    rw [e1]
    calc u ^ p * ((1 + u) ^ (-2 : ℝ) * (1 + u) ^ (-p))
        ≤ (1 + u) ^ p * ((1 + u) ^ (-2 : ℝ) * (1 + u) ^ (-p)) :=
          mul_le_mul_of_nonneg_right h1
            (mul_nonneg (Real.rpow_nonneg (by linarith) _) (Real.rpow_nonneg (by linarith) _))
      _ = (1 + u) ^ (-2 : ℝ) := by
          rw [show (1 + u) ^ p * ((1 + u) ^ (-2 : ℝ) * (1 + u) ^ (-p))
            = (1 + u) ^ (-2 : ℝ) * ((1 + u) ^ p * (1 + u) ^ (-p)) by ring, e2, mul_one]
  have hX0 : 0 ≤ u ^ p * (1 + u) ^ (-(p + 2)) :=
    mul_nonneg (tns_pow_nonneg hu) (Real.rpow_nonneg (by linarith) _)
  have hE : exp (-(s * (u * d ^ 2 / (1 + u)))) ≤ 1 := by
    apply Real.exp_le_one_iff.mpr
    have : 0 ≤ s * (u * d ^ 2 / (1 + u)) :=
      mul_nonneg hs.le (div_nonneg (mul_nonneg hu.le (sq_nonneg d)) (by linarith))
    linarith
  calc s ^ (p - 1) * (u ^ p * (1 + u) ^ (-(p + 2))) * exp (-(s * (u * d ^ 2 / (1 + u))))
      ≤ s ^ (p - 1) * (u ^ p * (1 + u) ^ (-(p + 2))) * 1 :=
        mul_le_mul_of_nonneg_left hE (mul_nonneg (Real.rpow_nonneg hs.le _) hX0)
    _ = s ^ (p - 1) * (u ^ p * (1 + u) ^ (-(p + 2))) := mul_one _
    _ ≤ s ^ (p - 1) * (1 + u) ^ (-2 : ℝ) :=
        mul_le_mul_of_nonneg_left hX (Real.rpow_nonneg hs.le _)

lemma tns_G_nonneg {p d s u : ℝ} (hs : 0 < s) (hu : 0 < u) : 0 ≤ tns_G p d s u := by
  unfold tns_G
  exact mul_nonneg (mul_nonneg (Real.rpow_nonneg hs.le _)
    (mul_nonneg (tns_pow_nonneg hu) (Real.rpow_nonneg (by linarith) _))) (exp_pos _).le

/-- For fixed `s > 0` the `u`-integrand is integrable on `(0, ∞)`. -/
lemma tns_G_int_u {p d s : ℝ} (hp : 0 < p) (hs : 0 < s) :
    IntegrableOn (fun u => tns_G p d s u) (Ioi 0) := by
  refine Integrable.mono' (g := fun u => s ^ (p - 1) * (1 + u) ^ (-2 : ℝ))
    ((tns_one_dim_int).const_mul _) ?_ ?_
  · apply Measurable.aestronglyMeasurable
    unfold tns_G; fun_prop
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu' : (0 : ℝ) < u := hu
    rw [Real.norm_of_nonneg (tns_G_nonneg hs hu')]
    exact tns_G_le hp hs hu'

/-- For fixed `u > 0` the `s`-integrand is integrable on `(0, ∞)`. -/
lemma tns_G_int_s {p d u : ℝ} (hp : 0 < p) (hd : 0 < d) (hu : 0 < u) :
    IntegrableOn (fun s => tns_G p d s u) (Ioi 0) := by
  have hκ : 0 < u * d ^ 2 / (1 + u) := div_pos (mul_pos hu (pow_pos hd 2)) (by linarith)
  have h : IntegrableOn (fun s : ℝ => (u ^ p * (1 + u) ^ (-(p + 2))) *
      (s ^ (p - 1) * exp (-(u * d ^ 2 / (1 + u)) * s ^ (1 : ℝ)))) (Ioi 0) :=
    (integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := p - 1)
      (b := u * d ^ 2 / (1 + u)) (by linarith) one_pos hκ).const_mul
      (u ^ p * (1 + u) ^ (-(p + 2)))
  refine IntegrableOn.congr_fun h ?_ measurableSet_Ioi
  intro s _
  simp only [tns_G, Real.rpow_one]
  ring_nf

end RieszChaos.ProofsB
