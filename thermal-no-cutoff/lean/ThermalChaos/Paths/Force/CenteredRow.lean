module
public import ThermalChaos.Paths.Force.NearAssembly
public import ThermalChaos.Infra.OneSided.Centered
public import Mathlib.MeasureTheory.SpecificCodomains.WithLp

@[expose] public section
namespace ThermalChaos.PathsProofs
open ThermalChaos MeasureTheory Set ProbabilityTheory
open scoped ENNReal

theorem iid_scalar_centered_abs {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    (n : ℕ) (F : α→ℝ) (hF : Measurable F) (B : ℝ) (hB : ∀ x,|F x|≤B) :
    ∫ X : Fin n→α, |∑ j,(F (X j)-(∫ y,F y ∂μ))| ∂Measure.pi (fun _=>μ)≤
      Real.sqrt ((n:ℝ)*(∫ y,F y^2 ∂μ)) := by
  let m := ∫ y,F y ∂μ
  let G := fun y=>F y-m
  have hmG : Measurable G := hF.sub_const _
  have hGB (y : α) : |G y|≤B+|m| := by
    unfold G
    have hh := abs_sub_le (F y) 0 m
    simpa using hh.trans (add_le_add (by simpa using hB y) (by simp))
  have hmem : MemLp F 2 μ := MemLp.of_bound hF.aestronglyMeasurable B (ae_of_all _ fun y=>by simpa only [Real.norm_eq_abs] using hB y)
  have hI := hmem.integrable (by norm_num)
  have hI2 : Integrable (fun y=>F y^2) μ := (memLp_two_iff_integrable_sq hF.aestronglyMeasurable).mp hmem
  have hmean : ∫ y,G y ∂μ=0 := by unfold G;rw [integral_sub hI (integrable_const _),integral_const];simp [m]
  have hGsq : (∫ y,G y^2 ∂μ)≤∫ y,F y^2 ∂μ := by
    have he := variance_eq_integral (μ:=μ) hF.aemeasurable
    change variance F μ=∫ y,G y^2 ∂μ at he
    rw [←he]
    exact variance_le_expectation_sq hmem.aestronglyMeasurable
  let ν := Measure.pi (fun _ : Fin n=>μ)
  letI : IsProbabilityMeasure ν := inferInstanceAs (IsProbabilityMeasure (Measure.pi (fun _ : Fin n=>μ)))
  let f := fun X : Fin n→α=>∑ j,G (X j)
  have hfm : Measurable f := Finset.measurable_sum _ fun j _=>hmG.comp (measurable_pi_apply j)
  have hfb (X : Fin n→α) : ‖f X‖≤(n:ℝ)*(B+|m|) := by
    unfold f
    calc
      _≤∑ j,‖G (X j)‖ := norm_sum_le _ _
      _≤∑ _j : Fin n,(B+|m|) := Finset.sum_le_sum fun j _=>by simpa only [Real.norm_eq_abs] using hGB (X j)
      _=_ := by simp;ring
  have hfmem : MemLp f 2 ν := MemLp.of_bound hfm.aestronglyMeasurable _ (ae_of_all _ hfb)
  have hfI := (hfmem.integrable (by norm_num)).abs
  have hfI2 : Integrable (fun X=>f X^2) ν := (memLp_two_iff_integrable_sq hfm.aestronglyMeasurable).mp hfmem
  have hh := iid_scalar_second μ n G hmG _ hGB
  rw [hmean] at hh
  simp only [ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,mul_zero,add_zero] at hh
  have hsq := OneSidedProofs.oa_sq_le_integral ν (fun X=>|f X|) hfI
    (by simpa only [sq_abs] using hfI2)
  simp only [sq_abs] at hsq
  change (∫ X,|f X| ∂ν)≤_
  have hnn : 0≤∫ y,F y^2 ∂μ := integral_nonneg (fun _=>sq_nonneg _)
  rw [Real.le_sqrt (integral_nonneg fun _=>abs_nonneg _) (by positivity)]
  exact hsq.trans (hh.trans (mul_le_mul_of_nonneg_left hGsq (Nat.cast_nonneg _)))

theorem norm_le_sum_coords (z : Pos) : ‖z‖≤∑ i,|z i| := by
  apply (sq_le_sq₀ (norm_nonneg z) (Finset.sum_nonneg fun i _=>abs_nonneg (z i))).mp
  rw [EuclideanSpace.real_norm_sq_eq]
  have h := Finset.sum_sq_le_sq_sum_of_nonneg (s:=Finset.univ) (f:=fun i : Fin 3=>|z i|) (fun i _=>abs_nonneg _)
  simpa only [sq_abs] using h

theorem iid_vector_centered_mean {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    (n : ℕ) (F : α→Pos) (hF : Measurable F) (B : ℝ) (hB : ∀ x,‖F x‖≤B) :
    ∫ X : Fin n→α, ‖∑ j,(F (X j)-(∫ y,F y ∂μ))‖ ∂Measure.pi (fun _=>μ)≤
      3*Real.sqrt ((n:ℝ)*(∫ y,‖F y‖^2 ∂μ)) := by
  let m := ∫ y,F y ∂μ
  let ν := Measure.pi (fun _ : Fin n=>μ)
  letI : IsProbabilityMeasure ν := inferInstanceAs (IsProbabilityMeasure (Measure.pi (fun _ : Fin n=>μ)))
  let S := fun X : Fin n→α=>∑ j,(F (X j)-m)
  have hmem : MemLp F 2 μ := MemLp.of_bound hF.aestronglyMeasurable _ (ae_of_all _ hB)
  have hI := hmem.integrable (by norm_num)
  have hI2 : Integrable (fun y=>‖F y‖^2) μ := by
    exact (memLp_two_iff_integrable_sq_norm hF.aestronglyMeasurable).mp hmem
  have hSm : Measurable S := Finset.measurable_sum _ fun j _=>(hF.comp (measurable_pi_apply j)).sub_const _
  have hSb (X : Fin n→α) : ‖S X‖≤(n:ℝ)*(B+‖m‖) := by
    unfold S
    calc
      _≤∑ j,‖F (X j)-m‖ := norm_sum_le _ _
      _≤∑ _j : Fin n,(B+‖m‖) := Finset.sum_le_sum fun j _=>(norm_sub_le _ _).trans (add_le_add (hB _) le_rfl)
      _=_ := by simp;ring
  have hSI : Integrable S ν := (MemLp.of_bound (p:=1) hSm.aestronglyMeasurable _ (ae_of_all _ hSb)).integrable (by norm_num)
  have hcoord (k : Fin 3) : Integrable (fun X=>|S X k|) ν := (hSI.eval_piLp k).abs
  have hcoord_meas (k : Fin 3) : Measurable (fun y=>F y k) := (PiLp.continuous_apply 2 _ k).measurable.comp hF
  have hcoord_mean (k : Fin 3) : ∫ X,|S X k| ∂ν≤Real.sqrt ((n:ℝ)*(∫ y,‖F y‖^2 ∂μ)) := by
    have hc := iid_scalar_centered_abs μ n (fun y=>F y k) (hcoord_meas k) B (fun y=>
      (show |F y k|≤‖F y‖ from by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (F y) k).trans (hB y))
    have he (X : Fin n→α) : S X k=∑ j,(F (X j) k - ∫ y,F y k ∂μ) := by
      unfold S
      have hm : m k=∫ y,F y k ∂μ := eval_integral_piLp (fun i=>hI.eval_piLp i) k
      change (PiLp.proj (𝕜:=ℝ) 2 (fun _ : Fin 3=>ℝ) k) (∑ j,(F (X j)-m))=_
      rw [map_sum]
      simp only [map_sub,PiLp.proj_apply,hm]
    simp_rw [he]
    refine hc.trans (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)))
    have hi : Integrable (fun y=>(F y k)^2) μ := hI2.mono'
      ((hcoord_meas k).pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun y=>by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        rw [←sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (show |F y k|≤‖F y‖ from by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (F y) k) _)
    exact integral_mono hi hI2 fun y=>by
      rw [←sq_abs]
      exact pow_le_pow_left₀ (norm_nonneg _) (PiLp.norm_apply_le (F y) k) _
  change ∫ X,‖S X‖ ∂ν≤_
  calc
    _≤∫ X,∑ i,|S X i| ∂ν := integral_mono hSI.norm (integrable_finsetSum _ fun i _=>hcoord i) (fun X=>norm_le_sum_coords _)
    _=∑ i,∫ X,|S X i| ∂ν := integral_finsetSum _ (fun i _=>hcoord i)
    _≤∑ _i : Fin 3,Real.sqrt ((n:ℝ)*(∫ y,‖F y‖^2 ∂μ)) := Finset.sum_le_sum fun i _=>hcoord_mean i
    _=_ := by simp

end ThermalChaos.PathsProofs
