module

public import RieszChaos.ProofsB.Lead.TnsPlane1

@[expose] public section
open MeasureTheory Set Real
open scoped ENNReal
namespace RieszChaos.ProofsB

lemma tns_L1 {p d s u : ℝ} (hs : 0 < s) (hu : 0 < u) :
    s * tns_Q p d s (s * u) = tns_G p d s u := by
  unfold tns_Q tns_G
  have hu1 : (0 : ℝ) ≤ 1 + u := by linarith
  have e1 : s + s * u = s * (1 + u) := by ring
  have e3 : s * (s * u) / (s + s * u) * d ^ 2 = s * (u * d ^ 2 / (1 + u)) := by
    rw [e1]; field_simp
  have hsp : s ^ (p - 1) = s * s ^ p * s ^ p * s ^ (-(p + 2)) := by
    rw [show p - 1 = 1 + p + p + (-(p + 2)) by ring, Real.rpow_add hs, Real.rpow_add hs,
      Real.rpow_add hs, Real.rpow_one]
  rw [e3, e1, Real.mul_rpow hs.le (mul_nonneg hs.le hu.le), Real.mul_rpow hs.le hu.le,
    Real.mul_rpow hs.le hu1, hsp]
  ring

/-- Bound of the `t`-integrand by `C_s (1+t)^{-2}`. -/
lemma tns_Q_le {p d s t : ℝ} (hp : 0 < p) (hs : 0 < s) (ht : 0 < t) :
    tns_Q p d s t ≤ s ^ p * ((1 + s) / s) ^ 2 * (1 + t) ^ (-2 : ℝ) := by
  unfold tns_Q
  have hst : 0 < s + t := by linarith
  have hE : exp (-(s * t / (s + t) * d ^ 2)) ≤ 1 := by
    apply Real.exp_le_one_iff.mpr
    have : 0 ≤ s * t / (s + t) * d ^ 2 := by
      have : 0 ≤ s * t / (s + t) := div_nonneg (mul_nonneg hs.le ht.le) hst.le
      exact mul_nonneg this (sq_nonneg d)
    linarith
  have e2 : (s + t) ^ (-(p + 2)) = (s + t) ^ p * (s + t) ^ (-2 : ℝ) * (s + t) ^ (-p) * 0 + (s + t) ^ (-(p + 2)) := by ring
  have hA : (s * t) ^ p * (s + t) ^ (-(p + 2)) ≤ s ^ p * (s + t) ^ (-2 : ℝ) := by
    rw [Real.mul_rpow hs.le ht.le]
    have h1 : t ^ p ≤ (s + t) ^ p := Real.rpow_le_rpow ht.le (by linarith) hp.le
    have h2 : (s + t) ^ p * (s + t) ^ (-(p + 2)) = (s + t) ^ (-2 : ℝ) := by
      rw [← Real.rpow_add hst]; congr 1; ring
    calc s ^ p * t ^ p * (s + t) ^ (-(p + 2)) ≤ s ^ p * (s + t) ^ p * (s + t) ^ (-(p + 2)) := by
          apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hst.le _)
          exact mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hs.le _)
      _ = s ^ p * ((s + t) ^ p * (s + t) ^ (-(p + 2))) := by ring
      _ = s ^ p * (s + t) ^ (-2 : ℝ) := by rw [h2]
  have hB : (s + t) ^ (-2 : ℝ) ≤ ((1 + s) / s) ^ 2 * (1 + t) ^ (-2 : ℝ) := by
    rw [tns_rpow_m2 hst.le, tns_rpow_m2 (by linarith)]
    have hs0 : s ≠ 0 := hs.ne'
    have hpos : 0 < (1 + t) ^ 2 := by positivity
    have hpos2 : 0 < (s + t) ^ 2 := by positivity
    have h3 : (1 + t) ≤ ((1 + s) / s) * (s + t) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hs]
      nlinarith
    have key : (1 + t) ^ 2 ≤ ((1 + s) / s) ^ 2 * (s + t) ^ 2 := by
      have h4 : 0 ≤ 1 + t := by linarith
      have := pow_le_pow_left₀ h4 h3 2
      calc (1 + t) ^ 2 ≤ (((1 + s) / s) * (s + t)) ^ 2 := this
        _ = ((1 + s) / s) ^ 2 * (s + t) ^ 2 := by ring
    rw [← sub_nonneg]
    have e : ((1 + s) / s) ^ 2 * ((1 + t) ^ 2)⁻¹ - ((s + t) ^ 2)⁻¹
        = (((1 + s) / s) ^ 2 * (s + t) ^ 2 - (1 + t) ^ 2) / ((1 + t) ^ 2 * (s + t) ^ 2) := by
      field_simp
    rw [e]
    apply div_nonneg
    · linarith
    · positivity
  calc (s * t) ^ p * (s + t) ^ (-(p + 2)) * exp (-(s * t / (s + t) * d ^ 2))
      ≤ (s * t) ^ p * (s + t) ^ (-(p + 2)) * 1 :=
        mul_le_mul_of_nonneg_left hE (mul_nonneg (Real.rpow_nonneg (mul_nonneg hs.le ht.le) _)
          (Real.rpow_nonneg hst.le _))
    _ = (s * t) ^ p * (s + t) ^ (-(p + 2)) := mul_one _
    _ ≤ s ^ p * (s + t) ^ (-2 : ℝ) := hA
    _ ≤ s ^ p * (((1 + s) / s) ^ 2 * (1 + t) ^ (-2 : ℝ)) :=
        mul_le_mul_of_nonneg_left hB (Real.rpow_nonneg hs.le _)
    _ = s ^ p * ((1 + s) / s) ^ 2 * (1 + t) ^ (-2 : ℝ) := by ring

lemma tns_Q_nonneg {p d s t : ℝ} (hs : 0 < s) (ht : 0 < t) : 0 ≤ tns_Q p d s t := by
  unfold tns_Q
  exact mul_nonneg (mul_nonneg (Real.rpow_nonneg (mul_nonneg hs.le ht.le) _)
    (Real.rpow_nonneg (by linarith) _)) (exp_pos _).le

lemma tns_Q_slice_int {p d s : ℝ} (hp : 0 < p) (hs : 0 < s) :
    IntegrableOn (fun t => tns_Q p d s t) (Ioi 0) := by
  refine Integrable.mono' (g := fun t => s ^ p * ((1 + s) / s) ^ 2 * (1 + t) ^ (-2 : ℝ))
    ((tns_one_dim_int).const_mul _) ?_ ?_
  · apply Measurable.aestronglyMeasurable
    unfold tns_Q; fun_prop
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht' : (0 : ℝ) < t := ht
    rw [Real.norm_of_nonneg (tns_Q_nonneg hs ht')]
    exact tns_Q_le hp hs ht'

lemma tns_Q_slice_eq {p d s : ℝ} (hs : 0 < s) :
    ∫ t in Ioi 0, tns_Q p d s t = ∫ u in Ioi 0, tns_G p d s u := by
  have h := integral_comp_mul_left_Ioi (fun t => tns_Q p d s t) 0 hs
  rw [mul_zero] at h
  calc ∫ t in Ioi 0, tns_Q p d s t = s * ∫ x in Ioi 0, tns_Q p d s (s * x) := by
        rw [h, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hs.ne', one_mul]
    _ = ∫ x in Ioi 0, s * tns_Q p d s (s * x) := (integral_const_mul _ _).symm
    _ = ∫ x in Ioi 0, tns_G p d s x :=
        setIntegral_congr_fun measurableSet_Ioi (fun x hx => tns_L1 hs hx)

lemma tns_G_s_val {p d u : ℝ} (hp : 0 < p) (hd : 0 < d) (hu : 0 < u) :
    ∫ s in Ioi 0, tns_G p d s u = Real.Gamma p * (d ^ 2) ^ (-p) * (1 + u) ^ (-2 : ℝ) := by
  have hκ : 0 < u * d ^ 2 / (1 + u) := div_pos (mul_pos hu (pow_pos hd 2)) (by linarith)
  have h := integral_rpow_mul_exp_neg_mul_Ioi (a := p) (r := u * d ^ 2 / (1 + u)) hp hκ
  have e : ∫ s in Ioi 0, tns_G p d s u
      = (u ^ p * (1 + u) ^ (-(p + 2))) * ∫ s in Ioi 0, s ^ (p - 1) * exp (-((u * d ^ 2 / (1 + u)) * s)) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi (fun s _ => ?_)
    simp only [tns_G]
    rw [show -(s * (u * d ^ 2 / (1 + u))) = -((u * d ^ 2 / (1 + u)) * s) by ring]
    ring
  rw [e, h]
  have hA : (1 + u) ^ (-(p + 2)) * (1 + u) ^ p = (1 + u) ^ (-2 : ℝ) := by
    rw [← Real.rpow_add (by linarith)]; congr 1; ring
  have hk : 1 / (u * d ^ 2 / (1 + u)) = (1 + u) / (u * d ^ 2) := by
    field_simp
  have hC : (u ^ p * (1 + u) ^ (-(p + 2))) * (1 / (u * d ^ 2 / (1 + u))) ^ p
      = (d ^ 2) ^ (-p) * (1 + u) ^ (-2 : ℝ) := by
    rw [hk, Real.div_rpow (by linarith) (mul_nonneg hu.le (sq_nonneg d)),
      Real.mul_rpow hu.le (sq_nonneg d), Real.rpow_neg (sq_nonneg d)]
    have hu_p : u ^ p ≠ 0 := (Real.rpow_pos_of_pos hu p).ne'
    have hd_p : (d ^ 2) ^ p ≠ 0 := (Real.rpow_pos_of_pos (by positivity) p).ne'
    rw [← hA]
    field_simp
  rw [← mul_assoc, hC]
  ring

end RieszChaos.ProofsB
