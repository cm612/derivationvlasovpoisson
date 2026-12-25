module

public import RieszChaos.ProofsB.Dense.JointProfileDensity
public import RieszChaos.ProofsB.Dense.JointObservedAffinity

/-! # Joint observed affinity on the compatible profile and time product -/

@[expose] public section
namespace RieszChaos.ProofsB
open Set MeasureTheory

/-- Joint Borel measurability after restricting to the actual profile
ball and time interval; the reference uses the original population N. -/
theorem dense_joint_profile_affinity {A T : ℝ} {X : CbSmoothProfile→FixedDatumRaw}
    (hA : 0≤A) (hT : 0≤T) (hdata : ∀ u∈profileOA A,IsSmoothFixedDatum T (X u))
    (hinit : ∀ u∈profileOA A,fixedDatumInitial (X u)=normalizedExpDensity u)
    (B : DenseCommonFrameBounds A T X) (N k : ℕ) (choice : FixedQChoice) :
    Measurable (fun p : profileOA A×fixedTimeInterval T =>
      denseActualMarginalAffinity choice N k (denseCanonicalNewton N)
        (fixedDatumProfile (X p.1)) p.2) := by
  let U := profileOA A
  let I := fixedTimeInterval T
  let Ω := U×I
  let g (p : U) := fixedDatumProfile (X p)
  let t₀ : I := ⟨0,⟨le_rfl,hT⟩⟩
  have H := (dense_joint_profile_density hA hdata hinit B).measurable
  have hf₀ : Measurable (fun p : Ω×Phase=>g p.1.1 0 p.2) := by
    have hh : Measurable (fun p : Ω×Phase=> (p.1.1,(t₀,p.2))) :=
      (measurable_fst.comp measurable_fst).prodMk (measurable_const.prodMk measurable_snd)
    exact H.comp hh
  have hf : Measurable (fun p : Ω×Phase=>g p.1.1 p.1.2 p.2) := by
    have hh : Measurable (fun p : Ω×Phase=> (p.1.1,(p.1.2,p.2))) :=
      (measurable_fst.comp measurable_fst).prodMk ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
    exact H.comp hh
  have hq : Measurable (fun p : Ω×Phase=>fixedQ choice (g p.1.1) N p.1.2 p.2) := by
    cases choice
    · exact hf
    · simp only [fixedQ_mixture]
      exact (hf.const_mul _).add ((fixedW_measurable.comp measurable_snd).const_mul _)
  by_cases hk : k≤N
  · have hm := dense_joint_observed_affinity (Ω:=Ω) (f:=fun p=>g p.1 0)
      (q:=fun p=>fixedQ choice (g p.1) N p.2) (t:=fun p=>(p.2:ℝ))
      hk (dense_canonical_newton_isFlow N) (measurable_subtype_coe.comp measurable_snd)
      hf₀ hq (fun p z=>((hdata p.1 p.1.2).positive 0 t₀.2 z).le)
    simpa only [denseActualMarginalAffinity,dite_eq_left hk,fixedReferenceMarginalLaw,
      fixedReferenceMeasure,initialProductLaw] using hm
  · simp only [denseActualMarginalAffinity,dite_eq_right hk]
    exact measurable_const

end RieszChaos.ProofsB
