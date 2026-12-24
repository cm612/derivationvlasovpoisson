module
public import ThermalChaos.Paths.Force.Row
public import Mathlib.Probability.Moments.Variance

@[expose] public section
namespace ThermalChaos.PathsProofs
open ThermalChaos MeasureTheory ProbabilityTheory
open scoped ENNReal

theorem bounded_memLp_two {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    (f : α→ℝ) (hf : Measurable f) (B : ℝ) (hb : ∀ x,|f x|≤B) : MemLp f 2 μ :=
  MemLp.of_bound hf.aestronglyMeasurable B (ae_of_all _ fun x=>by simpa only [Real.norm_eq_abs] using hb x)

theorem bounded_integral {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    (f : α→ℝ) (hf : Measurable f) (B : ℝ) (hb : ∀ x,|f x|≤B) : |∫ x,f x ∂μ|≤B := by
  have hi := (bounded_memLp_two μ f hf B hb).integrable (by norm_num)
  calc
    _ ≤ ∫ x,|f x| ∂μ := by simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm f
    _ ≤ ∫ _x : α,B ∂μ := integral_mono (by simpa only [Real.norm_eq_abs] using hi.norm) (integrable_const _) hb
    _ = _ := by simp

theorem bounded_integral_sq {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    (f : α→ℝ) (hf : Measurable f) (B : ℝ) (hb : ∀ x,|f x|≤B) :
    (∫ x,f x ∂μ)^2≤∫ x,(f x)^2 ∂μ := by
  have h := variance_nonneg f μ
  rw [variance_eq_sub (bounded_memLp_two μ f hf B hb)] at h
  change 0≤(∫ x,f x^2 ∂μ)-(∫ x,f x ∂μ)^2 at h
  linarith

theorem variance_pair_difference {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    (f : α→ℝ) (hf : Measurable f) (B : ℝ) (hb : ∀ x,|f x|≤B) :
    variance f μ = (1/2)*(∫ x,∫ y,(f x-f y)^2 ∂μ ∂μ) := by
  have hmem := bounded_memLp_two μ f hf B hb
  have hi := hmem.integrable (by norm_num)
  have hsq : Integrable (fun x=>f x^2) μ := by
    simpa only [Real.norm_eq_abs,sq_abs] using (memLp_two_iff_integrable_sq_norm hmem.aestronglyMeasurable).mp hmem
  have hinner (x : α) : ∫ y,(f x-f y)^2 ∂μ=f x^2-2*f x*(∫ y,f y ∂μ)+(∫ y,f y^2 ∂μ) := by
    have he (y : α) : (f x-f y)^2=f x^2-2*f x*f y+f y^2 := by ring
    simp_rw [he]
    have hc : Integrable (fun _y : α=>f x^2) μ := integrable_const _
    have hf2 : Integrable (fun y=>2*f x*f y) μ := hi.const_mul _
    have hs : Integrable (fun y=>f x^2-2*f x*f y) μ := hc.sub hf2
    rw [integral_add hs hsq,integral_sub hc hf2,integral_const,integral_const_mul]
    simp
  rw [variance_eq_sub hmem]
  change (∫ x,f x^2 ∂μ)-(∫ x,f x ∂μ)^2 = _
  simp_rw [hinner]
  have hi2 : Integrable (fun x=>2*f x*(∫ y,f y ∂μ)) μ := (hi.const_mul 2).mul_const _
  have hs : Integrable (fun x=>f x^2-2*f x*(∫ y,f y ∂μ)) μ := hsq.sub hi2
  rw [integral_add hs (integrable_const _),integral_sub hsq hi2,
    integral_mul_const,integral_const_mul,integral_const]
  simp
  ring

theorem bounded_section_meas {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (f : α×β→ℝ) (hf : Measurable f) (x : α) : Measurable (fun y=>f (x,y)) :=
  hf.comp (measurable_const.prodMk measurable_id)

theorem bounded_section_meas_left {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (f : α×β→ℝ) (hf : Measurable f) (y : β) : Measurable (fun x=>f (x,y)) :=
  hf.comp (measurable_id.prodMk measurable_const)

theorem variance_prod_le {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (f : α×β→ℝ) (hf : Measurable f) (B : ℝ) (hB : 0≤B) (hb : ∀ z,|f z|≤B) :
    variance f (μ.prod ν) ≤
      (∫ x,variance (fun y=>f (x,y)) ν ∂μ)+(∫ y,variance (fun x=>f (x,y)) μ ∂ν) := by
  let m := fun x=>∫ y,f (x,y) ∂ν
  let c := fun y=>∫ x,f (x,y) ∂μ
  let M := ∫ z,f z ∂μ.prod ν
  have hm : Measurable m := hf.stronglyMeasurable.integral_prod_right'.measurable
  have hc : Measurable c := hf.stronglyMeasurable.integral_prod_left'.measurable
  have hmb (x : α) : |m x|≤B := bounded_integral ν _ (bounded_section_meas f hf x) B (fun y=>hb (x,y))
  have hcb (y : β) : |c y|≤B := bounded_integral μ _ (bounded_section_meas_left f hf y) B (fun x=>hb (x,y))
  have hmem := bounded_memLp_two (μ.prod ν) f hf B hb
  have hi := hmem.integrable (by norm_num)
  have hsq : Integrable (fun z=>f z^2) (μ.prod ν) := by
    simpa only [Real.norm_eq_abs,sq_abs] using (memLp_two_iff_integrable_sq_norm hmem.aestronglyMeasurable).mp hmem
  have hmI := (bounded_memLp_two μ m hm B hmb).integrable (by norm_num)
  have hcI := (bounded_memLp_two ν c hc B hcb).integrable (by norm_num)
  have hm2 : Integrable (fun x=>m x^2) μ := by
    simpa only [Real.norm_eq_abs,sq_abs] using (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mp (bounded_memLp_two μ m hm B hmb)
  have hmean : (∫ x,m x ∂μ)=M := (integral_prod f hi).symm
  have hmeanC : (∫ y,c y ∂ν)=M := (integral_prod_symm f hi).symm
  have hvrow (x : α) : variance (fun y=>f (x,y)) ν = (∫ y,f (x,y)^2 ∂ν)-m x^2 := by
    rw [variance_eq_sub (bounded_memLp_two ν _ (bounded_section_meas f hf x) B (fun y=>hb (x,y)))]
    rfl
  have hvcol (y : β) : variance (fun x=>f (x,y)) μ = ∫ x,(f (x,y)-c y)^2 ∂μ :=
    variance_eq_integral (bounded_section_meas_left f hf y).aemeasurable
  have hdecomp : variance f (μ.prod ν) =
      (∫ x,variance (fun y=>f (x,y)) ν ∂μ)+variance m μ := by
    rw [variance_eq_sub hmem,variance_eq_sub (bounded_memLp_two μ m hm B hmb)]
    change (∫ z,f z^2 ∂μ.prod ν)-M^2 = _ + ((∫ x,m x^2 ∂μ)-(∫ x,m x ∂μ)^2)
    simp_rw [hvrow]
    have hrint : Integrable (fun x=>∫ y,f (x,y)^2 ∂ν) μ := hsq.integral_prod_left
    rw [integral_sub hrint hm2,←integral_prod _ hsq,hmean]
    ring
  let D := fun z : α×β=>f z-c z.2
  have hDm : Measurable D := hf.sub (hc.comp measurable_snd)
  have hDb (z : α×β) : |D z|≤2*B := (abs_sub _ _).trans (by linarith [hb z,hcb z.2])
  have hDmem := bounded_memLp_two (μ.prod ν) D hDm (2*B) hDb
  have hD2 : Integrable (fun z=>D z^2) (μ.prod ν) := by
    simpa only [Real.norm_eq_abs,sq_abs] using (memLp_two_iff_integrable_sq_norm hDmem.aestronglyMeasurable).mp hDmem
  rw [hdecomp]
  apply add_le_add le_rfl
  rw [variance_eq_integral hm.aemeasurable,hmean]
  have hpt (x : α) : (m x-M)^2≤∫ y,D (x,y)^2 ∂ν := by
    have hxI := (bounded_memLp_two ν _ (bounded_section_meas f hf x) B (fun y=>hb (x,y))).integrable (by norm_num)
    have he : ∫ y,D (x,y) ∂ν=m x-M := by
      unfold D m
      rw [integral_sub hxI hcI,hmeanC]
    rw [←he]
    exact bounded_integral_sq ν _ (bounded_section_meas D hDm x) (2*B) (fun y=>hDb (x,y))
  have hL : Integrable (fun x=>(m x-M)^2) μ := by
    have hh := (bounded_memLp_two μ m hm B hmb).sub (memLp_const (p:=2) M)
    simpa only [Pi.sub_apply,Real.norm_eq_abs,sq_abs] using (memLp_two_iff_integrable_sq_norm hh.aestronglyMeasurable).mp hh
  calc
    _≤∫ x,∫ y,D (x,y)^2 ∂ν ∂μ := integral_mono hL hD2.integral_prod_left hpt
    _=∫ y,∫ x,D (x,y)^2 ∂μ ∂ν := integral_integral_swap hD2
    _=_ := by simp_rw [hvcol];rfl

end ThermalChaos.PathsProofs
