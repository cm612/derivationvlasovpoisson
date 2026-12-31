module

public import RieszChaos.ProofsB.Cut.SwcInterval
public import RieszChaos.ProofsB.Cut.AsmNorm
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section
namespace RieszChaos.ProofsB

open Set MeasureTheory Filter

/-- Joint integrability on the time window from a measurable representative
and a configuration majorant. -/
theorem cut_asm_joint_of_majorant {N : ℕ} {μ : Measure (Config N)} [SFinite μ]
    {h : ℝ} {F J : ℝ × Config N → ℝ} (hJ : Measurable J)
    {K : Config N → ℝ} (hK : Integrable K μ)
    (hEq : ∀ u ∈ Ioc 0 h, ∀ Z, J (u,Z) = F (u,Z))
    (hbound : ∀ u ∈ Ioc 0 h, ∀ Z, ‖F (u,Z)‖ ≤ K Z) :
    Integrable F ((volume.restrict (Ioc 0 h)).prod μ) := by
  let ν := volume.restrict (Ioc 0 h)
  let : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr measure_Ioc_lt_top.ne
  have hu : ∀ᵐ u ∂ν, u ∈ Ioc 0 h := ae_restrict_mem measurableSet_Ioc
  have hjoint : ∀ᵐ p : ℝ × Config N ∂(ν.prod μ), p.1 ∈ Ioc 0 h :=
    (Measure.quasiMeasurePreserving_fst (μ := ν) (ν := μ)).tendsto_ae.eventually hu
  have hi : Integrable J (ν.prod μ) := by
    refine (hK.comp_snd ν).mono' hJ.aestronglyMeasurable ?_
    filter_upwards [hjoint] with p hp
    rw [show J p = F p from hEq p.1 hp p.2]
    exact hbound p.1 hp p.2
  exact hi.congr (hjoint.mono fun p hp => hEq p.1 hp p.2)

/-- Time integration of a tapered jointly integrable pair term gives a
configuration-integrable term. -/
theorem cut_asm_integrable_taper {N : ℕ} {μ : Measure (Config N)} [SFinite μ]
    {h : ℝ} (hh : 0 < h) {Q : ℝ → Config N → ℝ}
    (hq : Integrable (Function.uncurry Q) ((volume.restrict (Ioc 0 h)).prod μ)) :
    Integrable (fun Z => ∫ u in (0:ℝ)..h, (1-u/h)*Q u Z) μ := by
  let ν := volume.restrict (Ioc 0 h)
  have hT : ∀ᵐ u ∂ν, ‖1-u/h‖ ≤ (1:ℝ) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    obtain ⟨h₀,h₁⟩ := cut_asm_taper_bounds hh ⟨hu.1.le,hu.2⟩
    simpa only [Real.norm_eq_abs,abs_of_nonneg h₀] using h₁
  have hT' : ∀ᵐ q : ℝ × Config N ∂(ν.prod μ), ‖1-q.1/h‖ ≤ (1:ℝ) :=
    (Measure.quasiMeasurePreserving_fst (μ := ν) (ν := μ)).tendsto_ae.eventually hT
  have hW := hq.bdd_mul
    ((measurable_const.sub (measurable_fst.div_const _)).aestronglyMeasurable) hT'
  simp_rw [intervalIntegral.integral_of_le hh.le]
  exact hW.integral_prod_right

end RieszChaos.ProofsB
