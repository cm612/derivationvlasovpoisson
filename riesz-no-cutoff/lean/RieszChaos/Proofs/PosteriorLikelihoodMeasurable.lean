module
public import RieszChaos.Proofs.PosteriorSelectionMeasurable

@[expose] public section
namespace RieszChaos.Proofs
open MeasureTheory Set
open scoped ENNReal Matrix.Norms.L2Operator

theorem productLog_joint_measurable {ell k : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (g : ParameterSpace ell → Phase → ℝ) (a : ℝ) (hg : JointMeasurableOnDoubledBox g a)
    (V : Ω→Config k) (hV : Measurable V) :
    Measurable (fun p : doubledParameterBox a ell × Ω => Real.log (productDensity (g p.1) (V p.2))) := by
  apply Measurable.log
  unfold productDensity
  exact Finset.measurable_prod _ (fun i _ => hg.comp (measurable_fst.prodMk ((measurable_pi_apply i).comp (hV.comp measurable_snd))))

theorem productDensity_positive {ell k : ℕ} (g : ParameterSpace ell → Phase → ℝ) (a : ℝ)
    (hg : ∀ x∈doubledParameterBox a ell, IsPositiveProbabilityDensity (g x))
    (x : ParameterSpace ell) (hx : x∈doubledParameterBox a ell) (Z : Config k) :
    0<productDensity (g x) Z := by
  unfold productDensity
  exact Finset.prod_pos (fun i _ => (hg x hx).positive (Z i))

theorem posteriorP0Log_mod_measurable {ell N : ℕ}
    (a : ℝ) (S : ℝ → Config N → Config N) (D : ParameterizedLaw ell) (t : ℝ)
    (hS : IsRieszParticleFlow 2 S) (hD : JointMeasurableOnDoubledBox D.f0 a) :
    Measurable (fun p : doubledParameterBox a ell × Config N =>
      posteriorP0Log (collisionFreeFlowModification S) D t p.2 p.1) :=
  productLog_joint_measurable D.f0 a hD _ (measurable_collisionFreeFlowModification S (-t) (hS.measurable _))

theorem posteriorP1Log_measurable {ell : ℕ}
    (a : ℝ) (N k : ℕ) (D : ParameterizedLaw ell) (t : ℝ)
    (hD : JointMeasurableOnDoubledBox (D.qt N t) a) :
    Measurable (fun p : doubledParameterBox a ell × Config k => posteriorP1Log D N k t p.2 p.1) :=
  productLog_joint_measurable (D.qt N t) a hD id measurable_id

theorem posteriorFullDensity_exp_log {ell N : ℕ}
    (a : ℝ) (S : ℝ → Config N → Config N) (D : ParameterizedLaw ell) (t : ℝ)
    (hD : ∀ x∈doubledParameterBox a ell, IsPositiveProbabilityDensity (D.f0 x))
    (x : ParameterSpace ell) (hx : x∈doubledParameterBox a ell) (Z : Config N) :
    posteriorFullDensity S D t x Z =
      ENNReal.ofReal (Real.exp (posteriorP0Log (collisionFreeFlowModification S) D t Z x)) := by
  unfold posteriorFullDensity posteriorP0Log jointDensity
  rw [Real.exp_log (Finset.prod_pos (fun i _ => (hD x hx).positive (collisionFreeFlowModification S (-t) Z i)))]

theorem posteriorQDensity_exp_log {ell : ℕ}
    (a : ℝ) (D : ParameterizedLaw ell) (N k : ℕ) (t : ℝ)
    (hD : ∀ x∈doubledParameterBox a ell, IsPositiveProbabilityDensity (D.qt N t x))
    (x : ParameterSpace ell) (hx : x∈doubledParameterBox a ell) (Y : Config k) :
    posteriorQDensity D N k t x Y =
      ENNReal.ofReal (Real.exp (posteriorP1Log D N k t Y x)) := by
  unfold posteriorQDensity posteriorP1Log
  rw [Real.exp_log (productDensity_positive (D.qt N t) a hD x hx Y)]
  symm
  exact ENNReal.ofReal_prod_of_nonneg (fun i _ => (hD x hx).positive (Y i) |>.le)

end RieszChaos.Proofs
