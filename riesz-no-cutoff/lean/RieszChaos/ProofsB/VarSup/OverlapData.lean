module

public import RieszChaos.ProofsB.VarSup.ProjectionFlow
public import RieszChaos.Infra.TV
public import RieszChaos.Infra.Asymptotics
public import RieszChaos.Setting.Empirical

/-! # Transport quantities for the Coulomb overlap estimate (TeX 368–429) -/

@[expose] public section
namespace RieszChaos.ProofsB

open MeasureTheory Filter
open scoped InnerProductSpace

variable {N : ℕ}

/-- The residual in the microscopic estimate, written out to avoid
depending on the node which states that estimate. -/
noncomputable def varSupResidualAt (T : ℝ) (f : ℝ → Phase → ℝ)
    (S : ℝ → Config N → Config N) (P : ℝ → Config N → ℝ) (s : ℝ) (Z : Config N) : ℝ :=
  derivWithin (fun t : ℝ => P t (S (t - s) Z)) (profileTimeInterval T) s +
    pairKernelAverage (bKernel (linearisedKernel 2 f) s) Z

/-- The one-particle term in the logarithmic derivative. -/
noncomputable def varSupSelfField (f : ℝ → Phase → ℝ) (s : ℝ) (Z : Config N) : ℝ :=
  (N : ℝ)⁻¹ * ∑ i : Fin N,
    inner ℝ (velocityScore f s (Z i)) (rieszField 2 f s (position (Z i)))

/-- Reference likelihood and correction, pulled back along the exact flow. -/
noncomputable def varSupOverlapWeight (f : ℝ → Phase → ℝ) (S : ℝ → Config N → Config N)
    (r : ℝ) (Z : Config N) : ℝ := Real.exp (-pathLogRatio S f (f 0) r Z)

noncomputable def varSupCorrected (f : ℝ → Phase → ℝ) (S : ℝ → Config N → Config N)
    (P : ℝ → Config N → ℝ) (r : ℝ) (Z : Config N) : ℝ :=
  Real.exp (P r (S r Z) - pathLogRatio S f (f 0) r Z)

noncomputable def varSupCorrectedDeriv (T : ℝ) (f : ℝ → Phase → ℝ)
    (S : ℝ → Config N → Config N) (P : ℝ → Config N → ℝ) (r : ℝ) (Z : Config N) : ℝ :=
  varSupCorrected f S P r Z * (varSupResidualAt T f S P r (S r Z) - varSupSelfField f r (S r Z))

def VarSupTransport (T : ℝ) (S : ℝ → Config N → Config N) (P : ℝ → Config N → ℝ) : Prop :=
  ∀ s ∈ profileTimeInterval T, ∀ Z : Config N, IsCollisionFree Z →
    DifferentiableWithinAt ℝ (fun t : ℝ => P t (S (t - s) Z)) (profileTimeInterval T) s

/-- The precise time and particle number factor in the overlap bound. -/
noncomputable def varSupOverlapRate (n : ℕ) (τ : ℝ) : ℝ :=
  (n : ℝ) ^ (-coulombOmega) + τ * (n : ℝ) ^ coulombOmega

theorem varSup_weight_measurable {T : ℝ} {f : ℝ → Phase → ℝ}
    (hf : BaseProfile 2 T f) {S : ℝ → Config N → Config N} (hS : IsRieszParticleFlow 2 S)
    {r : ℝ} (hr : r ∈ profileTimeInterval T) : Measurable (varSupOverlapWeight f S r) :=
  Real.measurable_exp.comp (varSup_projection_log hf hS hr).neg

theorem varSup_corrected_measurable {T : ℝ} {f : ℝ → Phase → ℝ}
    (hf : BaseProfile 2 T f) {S : ℝ → Config N → Config N} (hS : IsRieszParticleFlow 2 S)
    {P : ℝ → Config N → ℝ} (hP : Measurable (Function.uncurry P))
    {r : ℝ} (hr : r ∈ profileTimeInterval T) : Measurable (varSupCorrected f S P r) := by
  have hm : Measurable (fun z => P r (S r z)) :=
    hP.comp (measurable_const.prodMk (hS.measurable r))
  exact Real.measurable_exp.comp (hm.sub (varSup_projection_log hf hS hr))

end RieszChaos.ProofsB
