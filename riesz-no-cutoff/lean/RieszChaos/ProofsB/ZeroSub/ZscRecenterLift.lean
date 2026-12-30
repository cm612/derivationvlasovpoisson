module

public import RieszChaos.ProofsB.ZeroSub.ZscLiftCompare
public import RieszChaos.ProofsB.ZeroSub.ZscRecenter
public import RieszChaos.ProofsB.Zero.ZerTVMain

/-! # Changing centering in the weighted second norm -/

@[expose] public section

open MeasureTheory Filter
open scoped ENNReal

namespace RieszChaos.ProofsB

theorem zsc_recenter_lift_bound {u g h : Phase → ℝ}
    (hu : ZerProbDens u) (hum : Measurable u)
    (hgm : Measurable g) (hhm : Measurable h)
    {A B a b : ℝ} (hA : ∀ z, |g z| ≤ A) (hB : ∀ z, |h z| ≤ B)
    (ha : |∫ z, g z ∂oneParticleMeasure u| ≤ a)
    (hb : |∫ z, h z ∂oneParticleMeasure u| ≤ b) :
    eLpNorm
      (zsbLift u (fun x y => zsc_recenter (oneParticleMeasure u) g x *
          zsc_recenter (oneParticleMeasure u) h y) - zsbLift u (fun x y => g x * h y))
      2 volume ≤ ENNReal.ofReal (A*b + B*a + a*b) := by
  let μ := oneParticleMeasure u
  let _ : IsProbabilityMeasure μ := zer_oneParticle_isProb u hu
  let _ : IsProbabilityMeasure (μ.prod μ) := inferInstance
  let K (x y : Phase) := zsc_recenter μ g x * zsc_recenter μ h y - g x * h y
  have hm : Measurable (Function.uncurry K) :=
    (((hgm.sub_const _).comp measurable_fst).mul
      ((hhm.sub_const _).comp measurable_snd)).sub
      ((hgm.comp measurable_fst).mul (hhm.comp measurable_snd))
  have hD : (zsbLift u (fun x y => zsc_recenter μ g x * zsc_recenter μ h y) -
      zsbLift u (fun x y => g x * h y)) = zsbLift u K := by
    funext p
    exact (mul_sub _ _ _).symm
  have he : eLpNorm (Function.uncurry K) 2 (μ.prod μ) ≤ ENNReal.ofReal (A*b + B*a + a*b) := by
    simpa only [measure_univ, ENNReal.one_rpow, mul_one, one_mul] using
      (eLpNorm_le_of_ae_bound (μ := μ.prod μ) (p := (2 : ℝ≥0∞)) hm.aestronglyMeasurable
        (Eventually.of_forall fun p => by
          simpa only [Function.uncurry, K, Real.norm_eq_abs] using
            zsc_recenter_tensor_bound μ hA hB ha hb p.1 p.2))
  rw [hD, ← zsc_lift_norm hum hu.1 hm]
  exact he

#print axioms zsc_recenter_lift_bound

end RieszChaos.ProofsB
