module

public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

@[expose] public section

open MeasureTheory Set Filter Topology

namespace RieszChaos.ProofsB

lemma hsj_inner_low (G : ℝ → ℝ → ℝ) {a t : ℝ} (ha0 : 0 ≤ a) (hat : a ≤ t) :
    ∫ b in Icc (0:ℝ) t, (Iio a).indicator (G a) b = ∫ b in (0:ℝ)..a, G a b := by
  rw [setIntegral_indicator measurableSet_Iio]
  have hs : Icc (0:ℝ) t ∩ Iio a = Ico 0 a := by
    ext x
    simp only [mem_inter_iff, mem_Icc, mem_Iio, mem_Ico]
    constructor
    · rintro ⟨⟨h1, _⟩, h3⟩
      exact ⟨h1, h3⟩
    · rintro ⟨h1, h3⟩
      exact ⟨⟨h1, by linarith⟩, h3⟩
  rw [hs, integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le ha0]

lemma hsj_inner_up (G : ℝ → ℝ → ℝ) {b t : ℝ} (hb0 : 0 ≤ b) (hbt : b ≤ t) :
    ∫ a in Icc (0:ℝ) t, (Iio a).indicator (G a) b = ∫ a in b..t, G a b := by
  have hpt : ∀ a : ℝ, (Iio a).indicator (G a) b = (Ioi b).indicator (fun a => G a b) a := by
    intro a
    simp only [Set.indicator_apply, mem_Iio, mem_Ioi]
  simp only [hpt]
  rw [setIntegral_indicator measurableSet_Ioi]
  have hs : Icc (0:ℝ) t ∩ Ioi b = Ioc b t := by
    ext x
    simp only [mem_inter_iff, mem_Icc, mem_Ioi, mem_Ioc]
    constructor
    · rintro ⟨⟨_, h2⟩, h3⟩
      exact ⟨h3, h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨⟨by linarith, h2⟩, h1⟩
  rw [hs, ← intervalIntegral.integral_of_le hbt]

lemma hsj_tri (G : ℝ → ℝ → ℝ) (hG : Continuous (Function.uncurry G)) {t : ℝ} (ht : 0 ≤ t) :
    ∫ a in (0:ℝ)..t, ∫ b in (0:ℝ)..a, G a b = ∫ x in (0:ℝ)..t, ∫ y in x..t, G y x := by
  set μ : Measure ℝ := volume.restrict (Icc (0:ℝ) t) with hμ
  have hFu : Function.uncurry (fun a b => (Iio a).indicator (G a) b)
      = {p : ℝ × ℝ | p.2 < p.1}.indicator (Function.uncurry G) := by
    funext p
    obtain ⟨a, b⟩ := p
    simp [Set.indicator_apply, Function.uncurry]
  have hGint : Integrable (Function.uncurry G) (μ.prod μ) := by
    rw [hμ, Measure.prod_restrict]
    exact hG.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have hFint : Integrable (Function.uncurry (fun a b => (Iio a).indicator (G a) b)) (μ.prod μ) := by
    rw [hFu]
    exact hGint.indicator (measurableSet_lt measurable_snd measurable_fst)
  have hswap := integral_integral_swap hFint
  have hL : ∫ x in Icc (0:ℝ) t, ∫ y in Icc (0:ℝ) t, (Iio x).indicator (G x) y
      = ∫ a in (0:ℝ)..t, ∫ b in (0:ℝ)..a, G a b := by
    rw [intervalIntegral.integral_of_le ht, integral_Icc_eq_integral_Ioc]
    refine setIntegral_congr_fun measurableSet_Ioc (fun a ha => ?_)
    exact hsj_inner_low G ha.1.le ha.2
  have hR : ∫ y in Icc (0:ℝ) t, ∫ x in Icc (0:ℝ) t, (Iio x).indicator (G x) y
      = ∫ x in (0:ℝ)..t, ∫ y in x..t, G y x := by
    rw [intervalIntegral.integral_of_le ht, integral_Icc_eq_integral_Ioc]
    refine setIntegral_congr_fun measurableSet_Ioc (fun b hb => ?_)
    exact hsj_inner_up G hb.1.le hb.2
  rw [hμ] at hswap
  rw [hL, hR] at hswap
  exact hswap

end RieszChaos.ProofsB
