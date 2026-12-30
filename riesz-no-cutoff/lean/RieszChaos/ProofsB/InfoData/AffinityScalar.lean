module
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

@[expose] public section

namespace RieszChaos.ProofsB
open MeasureTheory

/-- The square-root map contracts squared distance into absolute distance. -/
theorem w1_affinity_sqrt_sub_sq {a b : ℝ} (ha : 0≤a) (hb : 0≤b) :
    (Real.sqrt a-Real.sqrt b)^2≤|a-b| := by
  rcases le_total a b with h|h
  · rw [abs_of_nonpos (sub_nonpos.mpr h)]
    have h₁ : Real.sqrt a≤Real.sqrt b := Real.sqrt_le_sqrt h
    have h₂ := mul_nonneg (Real.sqrt_nonneg a) (sub_nonneg.mpr h₁)
    nlinarith only [Real.sq_sqrt ha,Real.sq_sqrt hb,h₂]
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    have h₁ : Real.sqrt b≤Real.sqrt a := Real.sqrt_le_sqrt h
    have h₂ := mul_nonneg (Real.sqrt_nonneg b) (sub_nonneg.mpr h₁)
    nlinarith only [Real.sq_sqrt ha,Real.sq_sqrt hb,h₂]

/-- Scalar quadratic estimate with an arbitrary strictly positive
parameter. It permits the Hellinger modulus without a normalized quotient
when the distance is zero. -/
theorem w1_affinity_pointwise {p q r d : ℝ} (hp : 0≤p) (hq : 0≤q) (hr : 0≤r)
    (hd : 0<d) :
    |Real.sqrt (p*q)-Real.sqrt (p*r)|≤(d*p+|q-r|/d)/2 := by
  rw [Real.sqrt_mul hp,Real.sqrt_mul hp,←mul_sub,abs_mul,abs_of_nonneg (Real.sqrt_nonneg p)]
  have h := w1_affinity_sqrt_sub_sq hq hr
  have hs : (|Real.sqrt q-Real.sqrt r|)^2≤|q-r| := by simpa only [sq_abs] using h
  have H := sq_nonneg (d*Real.sqrt p-|Real.sqrt q-Real.sqrt r|)
  have h₁ : d^2*(Real.sqrt p)^2 + |q-r| ≥ 2*d*Real.sqrt p*|Real.sqrt q-Real.sqrt r| := by
    nlinarith only [H,hs]
  apply (le_div_iff₀ (by norm_num : (0:ℝ)<2)).2
  rw [Real.sq_sqrt hp] at h₁
  apply le_of_mul_le_mul_right _ hd
  have he : (d*p+|q-r|/d)*d=d^2*p+|q-r| := by field_simp
  rw [he]
  nlinarith only [h₁,Real.sq_sqrt hp]

/-- Affinity against a fixed probability density is one-half Hölder
in the L¹ distance of two varying reference densities. -/
theorem w1_affinity_integral_modulus {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (p q r : α→ℝ) (hp : ∀ x,0≤p x) (hq : ∀ x,0≤q x) (hr : ∀ x,0≤r x)
    (hip : Integrable p μ) (hiq : Integrable q μ) (hir : Integrable r μ)
    (hpm : ∫ x,p x ∂μ = 1) :
    |(∫ x,Real.sqrt (p x*q x) ∂μ)-(∫ x,Real.sqrt (p x*r x) ∂μ)|≤
      Real.sqrt (∫ x,|q x-r x| ∂μ) := by
  have hInt (f : α→ℝ) (hf : ∀ x,0≤f x) (hif : Integrable f μ) :
      Integrable (fun x=>Real.sqrt (p x*f x)) μ := by
    apply ((hip.add hif).div_const 2).mono'
    · exact Real.continuous_sqrt.comp_aestronglyMeasurable (hip.aestronglyMeasurable.mul hif.aestronglyMeasurable)
    · filter_upwards [] with x
      have H := w1_affinity_pointwise (hp x) (hf x) (show 0≤(0:ℝ) by norm_num) zero_lt_one
      simpa [Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),abs_of_nonneg (hf x)] using H
  have hq' := hInt q hq hiq
  have hr' := hInt r hr hir
  let D := ∫ x,|q x-r x| ∂μ
  have hD : 0≤D := integral_nonneg (fun x=>abs_nonneg _)
  have hDint : Integrable (fun x=>|q x-r x|) μ := (hiq.sub hir).abs
  rw [←integral_sub hq' hr']
  have hbound (d : ℝ) (hd : 0<d) :
      |∫ x,Real.sqrt (p x*q x)-Real.sqrt (p x*r x) ∂μ|≤(d+D/d)/2 := by
    calc
      _ ≤ ∫ x,|Real.sqrt (p x*q x)-Real.sqrt (p x*r x)| ∂μ := abs_integral_le_integral_abs
      _ ≤ ∫ x,(d*p x+|q x-r x|/d)/2 ∂μ := by
        exact integral_mono ((hq'.sub hr').abs)
          (((hip.const_mul d).add (hDint.div_const d)).div_const 2)
          (fun x=>w1_affinity_pointwise (hp x) (hq x) (hr x) hd)
      _ = _ := by
        rw [integral_div,integral_add (hip.const_mul d) (hDint.div_const d),
          integral_const_mul,hpm,integral_div,mul_one]
  change _ ≤ Real.sqrt D
  by_cases hzero : D=0
  · rw [hzero,Real.sqrt_zero]
    by_contra! h
    let a := |∫ x,Real.sqrt (p x*q x)-Real.sqrt (p x*r x) ∂μ|
    have h' := hbound a h
    rw [hzero,zero_div,add_zero] at h'
    change a≤a/2 at h'
    linarith
  · have hd : 0<Real.sqrt D := Real.sqrt_pos.2 (lt_of_le_of_ne hD (Ne.symm hzero))
    refine (hbound (Real.sqrt D) hd).trans_eq ?_
    have he : D/Real.sqrt D=Real.sqrt D := (div_eq_iff (ne_of_gt hd)).2 (by nlinarith [Real.sq_sqrt hD])
    rw [he]
    ring

end RieszChaos.ProofsB
