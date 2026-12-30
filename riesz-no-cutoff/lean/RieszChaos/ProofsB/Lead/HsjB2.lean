module

public import RieszChaos.ProofsB.Lead.HsjB1

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

@[expose] public section

open MeasureTheory Set Filter Topology
open RieszChaos RieszChaos.ProofsB

namespace RieszChaos.ProofsB.HsjB

lemma hsj_fub (ν : Measure (Phase × Phase)) [IsFiniteMeasure ν] (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (G : ℝ → ℝ → Phase × Phase → ℝ)
    (hG : Continuous (fun q : ℝ × ℝ × (Phase × Phase) => G q.1 q.2.1 q.2.2))
    (M : ℝ) (hM : ∀ r r' p, |G r r' p| ≤ M) :
    ∫ p, (∫ r in (0:ℝ)..a, ∫ r' in (0:ℝ)..b, G r r' p) ∂ν
      = ∫ r in (0:ℝ)..a, ∫ r' in (0:ℝ)..b, ∫ p, G r r' p ∂ν := by
  -- continuity of the inner integral in (p, r)
  have hcin : Continuous (fun x : (Phase × Phase) × ℝ => ∫ r' in (0:ℝ)..b, G x.2 r' x.1) := by
    have hf : Continuous (Function.uncurry (fun (x : (Phase × Phase) × ℝ) (r' : ℝ) => G x.2 r' x.1)) := by
      have : Function.uncurry (fun (x : (Phase × Phase) × ℝ) (r' : ℝ) => G x.2 r' x.1)
          = (fun q : ℝ × ℝ × (Phase × Phase) => G q.1 q.2.1 q.2.2) ∘
            (fun w : ((Phase × Phase) × ℝ) × ℝ => (w.1.2, w.2, w.1.1)) := rfl
      rw [this]
      exact hG.comp (by fun_prop)
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hf 0 b
  have hcinb : ∀ x : (Phase × Phase) × ℝ, ‖∫ r' in (0:ℝ)..b, G x.2 r' x.1‖ ≤ M * b := by
    intro x
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := b)
      (C := M) (f := fun r' => G x.2 r' x.1) (fun r' _ => hM _ _ _)
    rw [sub_zero, abs_of_nonneg hb] at h
    exact h
  haveI : IsFiniteMeasure (volume.restrict (Ioc (0:ℝ) a)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
  haveI : IsFiniteMeasure (volume.restrict (Ioc (0:ℝ) b)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
  have hint1 : Integrable
      (Function.uncurry (fun (p : Phase × Phase) (r : ℝ) => ∫ r' in (0:ℝ)..b, G r r' p))
      (ν.prod (volume.restrict (Ioc (0:ℝ) a))) := by
    refine Integrable.mono' (integrable_const (M * b)) ?_ (Filter.Eventually.of_forall (fun z => ?_))
    · exact hcin.aestronglyMeasurable
    · exact hcinb z
  have hint2 : ∀ r : ℝ, Integrable (Function.uncurry (fun (p : Phase × Phase) (r' : ℝ) => G r r' p))
      (ν.prod (volume.restrict (Ioc (0:ℝ) b))) := by
    intro r
    have hc : Continuous (Function.uncurry (fun (p : Phase × Phase) (r' : ℝ) => G r r' p)) := by
      have : Function.uncurry (fun (p : Phase × Phase) (r' : ℝ) => G r r' p)
          = (fun q : ℝ × ℝ × (Phase × Phase) => G q.1 q.2.1 q.2.2) ∘
            (fun w : (Phase × Phase) × ℝ => (r, w.2, w.1)) := rfl
      rw [this]
      exact hG.comp (by fun_prop)
    refine Integrable.mono' (integrable_const M) hc.aestronglyMeasurable
      (Filter.Eventually.of_forall (fun z => ?_))
    exact hM _ _ _
  have stepB : ∀ r : ℝ, (∫ p, (∫ r' in (0:ℝ)..b, G r r' p) ∂ν)
      = ∫ r' in (0:ℝ)..b, ∫ p, G r r' p ∂ν := by
    intro r
    simp only [intervalIntegral.integral_of_le hb]
    exact integral_integral_swap (μ := ν) (ν := volume.restrict (Ioc (0:ℝ) b))
      (f := fun p r' => G r r' p) (hint2 r)
  have stepA : (∫ p, (∫ r in (0:ℝ)..a, ∫ r' in (0:ℝ)..b, G r r' p) ∂ν)
      = ∫ r in (0:ℝ)..a, ∫ p, (∫ r' in (0:ℝ)..b, G r r' p) ∂ν := by
    simp only [intervalIntegral.integral_of_le ha]
    exact integral_integral_swap (μ := ν) (ν := volume.restrict (Ioc (0:ℝ) a))
      (f := fun p r => ∫ r' in (0:ℝ)..b, G r r' p) hint1
  rw [stepA]
  congr 1
  funext r
  exact stepB r

end RieszChaos.ProofsB.HsjB
