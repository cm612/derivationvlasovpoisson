module
public import ChaosF.Section4.Proofs.PairKernelSecant
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory
open scoped Interval

theorem pair_inv_square_side (r c a b : ℝ) (hr : 0<r) (hc : 0<c) (hab : a≤b) :
    (∫ t in a..b,((r+c*(t-a))^2)⁻¹)≤(c*r)⁻¹ := by
  let F := fun t : ℝ=>-(c⁻¹*(r+c*(t-a))⁻¹)
  let G := fun t : ℝ=>((r+c*(t-a))^2)⁻¹
  have hpos (t : ℝ) (ht : t∈Icc a b) : 0<r+c*(t-a) := by positivity [sub_nonneg.mpr ht.1]
  have hderiv (t : ℝ) (ht : t∈Icc a b) : HasDerivAt F (G t) t := by
    have hh := ((((hasDerivAt_id t).sub_const a).const_mul c).const_add r).inv (hpos t ht).ne'
    have he := (hh.const_mul c⁻¹).neg
    convert he using 1
    · rfl
    · unfold G
      simp only [id_eq,mul_one]
      field_simp [hc.ne', (hpos t ht).ne']
      <;> ring
  have hGc : ContinuousOn G (Icc a b) := by
    unfold G
    apply ContinuousOn.inv₀ (by fun_prop)
    intro t ht
    exact pow_ne_zero _ (hpos t ht).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (by simpa only [uIcc_of_le hab] using hderiv) (hGc.intervalIntegrable_of_Icc hab)]
  unfold F
  have he : c⁻¹*(r+c*(a-a))⁻¹=(c*r)⁻¹ := by rw [sub_self,mul_zero,add_zero,mul_inv]
  rw [he]
  have h : 0≤c⁻¹*(r+c*(b-a))⁻¹ := by positivity [sub_nonneg.mpr hab]
  linarith

/-- A single minimum plus the time-gap estimate controls the
exterior inverse-square occupation, even without a fast projection. -/
theorem pair_far_integral {a b t₀ : ℝ} (hab : a≤b) (ht₀ : t₀∈Icc a b) (r u : ℝ) (hr : 0<r) (hu : 0<u)
    (ρ : ℝ→ℝ) (hρc : ContinuousOn ρ (Icc a b)) (hmin : ∀ t∈Icc a b,r≤ρ t)
    (hgap : ∀ t∈Icc a b,|t-t₀|≤4*ρ t/u) :
    (∫ t in a..b,(ρ t^2)⁻¹)≤32/(r*u) := by
  let c := u/4
  have hc : 0<c := by positivity
  let G := fun t : ℝ=>((r+c*|t-t₀|)^2)⁻¹
  have hG : Continuous G := by
    unfold G
    apply Continuous.inv₀ (by fun_prop)
    intro t; exact ne_of_gt (by positivity [abs_nonneg (t-t₀)] : 0<(r+c*|t-t₀|)^2)
  have hρ : IntervalIntegrable (fun t=>(ρ t^2)⁻¹) volume a b :=
    (ContinuousOn.inv₀ (hρc.pow 2) fun t ht=>pow_ne_zero _ (hr.trans_le (hmin t ht)).ne').intervalIntegrable_of_Icc hab
  have hpt (t : ℝ) (ht : t∈Icc a b) : (ρ t^2)⁻¹≤4*G t := by
    have h := (le_div_iff₀ hu).1 (hgap t ht)
    have h' : r+c*|t-t₀|≤2*ρ t := by unfold c; linarith [h,hmin t ht]
    have hρn := hr.trans_le (hmin t ht)
    have hx := inv_anti₀ (by positivity [abs_nonneg (t-t₀)] : 0<(r+c*|t-t₀|)^2)
      (pow_le_pow_left₀ (by positivity [abs_nonneg (t-t₀)]) h' 2)
    unfold G
    calc
      _ = 4*((2*ρ t)^2)⁻¹ := by rw [mul_pow,mul_inv]; norm_num; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hx (by norm_num)
  have hGint : (∫ t in a..b,G t)≤2/(c*r) := by
    rw [←intervalIntegral.integral_add_adjacent_intervals (hG.intervalIntegrable a t₀) (hG.intervalIntegrable t₀ b)]
    have hL : (∫ t in a..t₀,G t)≤(c*r)⁻¹ := by
      let H := fun t : ℝ=>((r+c*(t-(-t₀)))^2)⁻¹
      calc
        _ = ∫ t in a..t₀,H (-t) := by
          apply intervalIntegral.integral_congr
          intro t ht
          rw [uIcc_of_le ht₀.1] at ht
          unfold G H
          rw [abs_of_nonpos (sub_nonpos.mpr ht.2)]
          congr 3; ring
        _ = ∫ t in (-t₀)..(-a),H t := by
          simpa only [H] using (intervalIntegral.integral_comp_neg (a:=a) (b:=t₀) (f:=H))
        _ ≤ _ := pair_inv_square_side r c (-t₀) (-a) hr hc (by linarith [ht₀.1])
    have hR : (∫ t in t₀..b,G t)≤(c*r)⁻¹ := by
      calc
        _ = ∫ t in t₀..b,((r+c*(t-t₀))^2)⁻¹ := by
          apply intervalIntegral.integral_congr; intro t ht
          rw [uIcc_of_le ht₀.2] at ht
          unfold G; rw [abs_of_nonneg (sub_nonneg.mpr ht.1)]
        _ ≤ _ := pair_inv_square_side r c t₀ b hr hc ht₀.2
    exact (add_le_add hL hR).trans_eq (by ring)
  calc
    _ ≤ ∫ t in a..b,4*G t := intervalIntegral.integral_mono_on hab hρ ((hG.intervalIntegrable _ _).const_mul _) hpt
    _ = 4*(∫ t in a..b,G t) := by rw [intervalIntegral.integral_const_mul]
    _ ≤ 4*(2/(c*r)) := mul_le_mul_of_nonneg_left hGint (by norm_num)
    _ = _ := by unfold c; ring
end ChaosF.Proofs
