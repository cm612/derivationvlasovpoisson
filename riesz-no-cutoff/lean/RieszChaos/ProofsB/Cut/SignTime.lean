module

public import RieszChaos.ProofsB.Cut.PackTuple
public import RieszChaos.Estimates.SignDefsPart2
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section
namespace RieszChaos.ProofsB
open MeasureTheory Set Filter

noncomputable def cut_timeLaw (h : ℝ) (r : ℕ) : Measure (Fin r → ℝ) :=
  Measure.pi fun _ : Fin r => volume.restrict (Ioc (0:ℝ) h)

theorem cut_timeLaw_ae (h : ℝ) (r : ℕ) :
    ∀ᵐ u ∂cut_timeLaw h r, ∀ i, u i ∈ Icc 0 h := by
  refine eventually_all.mpr fun i => ?_
  exact (Measure.tendsto_eval_ae_ae (μ := fun _ : Fin r => volume.restrict (Ioc (0:ℝ) h))
    (i := i)).eventually ((ae_restrict_mem measurableSet_Ioc).mono
      fun _ hu => Ioc_subset_Icc_self hu)

theorem cut_timeLaw_mass {h : ℝ} (hh : 0 ≤ h) (r : ℕ) :
    (cut_timeLaw h r).real univ = h^r := by
  simp [cut_timeLaw, Measure.real, Measure.pi_univ, Real.volume_Ioc, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal hh]

/-- Integrate a fixed-time signed product estimate over independent time
variables. The weight at each slot need only be bounded by one. -/
theorem cut_sign_time_conditional {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [SFinite μ] {r : ℕ} {h C : ℝ} (hh : 0 ≤ h) (F : Fin r → ℝ → X → ℝ)
    (w : Fin r → ℝ → ℝ) (hw : ∀ i, ∀ t ∈ Icc 0 h, |w i t| ≤ 1)
    (hi : Integrable (fun q : X × (Fin r → ℝ) => ∏ i, w i (q.2 i) * F i (q.2 i) q.1)
      (μ.prod (cut_timeLaw h r)))
    (hs : ∀ u : Fin r → ℝ, (∀ i, u i ∈ Icc 0 h) → |∫ x, ∏ i, F i (u i) x ∂μ| ≤ C) :
    Integrable (fun x => ∏ i, ∫ t in Ioc 0 h, w i t * F i t x) μ ∧
      |∫ x, (∏ i, ∫ t in Ioc 0 h, w i t * F i t x) ∂μ| ≤ C * h^r := by
  let ν := cut_timeLaw h r
  let : IsFiniteMeasure ν := by unfold ν cut_timeLaw; infer_instance
  let G := fun x (u : Fin r → ℝ) => ∏ i, w i (u i) * F i (u i) x
  have he (x : X) : (∏ i, ∫ t in Ioc 0 h, w i t * F i t x) = ∫ u, G x u ∂ν :=
    (integral_fintype_prod_eq_prod (E := fun _ : Fin r => ℝ)
      (μ := fun _ => volume.restrict (Ioc (0:ℝ) h)) (fun i t => w i t * F i t x)).symm
  have hg : Integrable (Function.uncurry G) (μ.prod ν) := hi
  simp_rw [he]
  refine ⟨hg.integral_prod_left, ?_⟩
  rw [integral_integral_swap hg, ← cut_timeLaw_mass hh r, ← Real.norm_eq_abs]
  apply norm_integral_le_of_norm_le_const
  filter_upwards [cut_timeLaw_ae h r] with u hu
  have hw' : |∏ i, w i (u i)| ≤ 1 := by
    rw [Finset.abs_prod]
    exact Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) (fun i _ => hw i _ (hu i))
  simp only [G, Finset.prod_mul_distrib, integral_const_mul, Real.norm_eq_abs, abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) hw').trans (hs u hu)

end RieszChaos.ProofsB
