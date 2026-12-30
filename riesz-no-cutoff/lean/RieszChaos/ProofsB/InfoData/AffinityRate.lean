module
public import RieszChaos.Information.FixedDefs
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

@[expose] public section
namespace RieszChaos.ProofsB
open MeasureTheory Set Filter
open scoped InnerProductSpace

/-- The score identity for the actual finite-data regularity
assumption, rather than assuming an all-orders soft profile. -/
theorem w1_fixed_score_inner {T : ℝ} {x : FixedDatumRaw} (hx : IsFiniteFixedDatum 1 T x)
    {t : ℝ} (ht : t∈fixedTimeInterval T) (z : Phase) (w : Pos) :
    fixedDatumProfile x t z * inner ℝ (velocityScore (fixedDatumProfile x) t z) w =
      fderiv ℝ (fixedDatumProfile x t) z (0,w) := by
  let f := fixedDatumProfile x
  have hne : f t z≠0 := (hx.positive t ht z).ne'
  have hd : Differentiable ℝ (f t) := (hx.contDiff_time t ht).differentiable (by simp)
  have hφ : HasFDerivAt (fun u : Pos=>(z.1,u)) (ContinuousLinearMap.inr ℝ Pos Pos) z.2 :=
    hasFDerivAt_prodMk_right z.1 z.2
  have hg : HasFDerivAt (fun u : Pos=>f t (z.1,u))
      ((fderiv ℝ (f t) (z.1,z.2)).comp (ContinuousLinearMap.inr ℝ Pos Pos)) z.2 :=
    (hd (z.1,z.2)).hasFDerivAt.comp z.2 hφ
  have hlog := hg.log (by simpa using hne)
  have hval : velocityScore f t z=
      (InnerProductSpace.toDual ℝ Pos).symm
        (fderiv ℝ (fun u : Pos=>Real.log (f t (z.1,u))) z.2) := by
    unfold velocityScore gradient
    rw [if_neg hne]
  change f t z*inner ℝ (velocityScore f t z) w=fderiv ℝ (f t) z (0,w)
  rw [hval,InnerProductSpace.toDual_symm_apply,hlog.fderiv]
  change f t z*((f t z)⁻¹*fderiv ℝ (f t) z (0,w))=_
  field_simp

/-- Closed-strip spatial slice of the actual joint derivative.
In particular this works at t=0 and t=T. -/
theorem w1_fixed_space_deriv {T : ℝ} {x : FixedDatumRaw} (hx : IsFiniteFixedDatum 1 T x)
    {t : ℝ} (ht : t∈fixedTimeInterval T) (z c : Phase) :
    fderiv ℝ (fixedDatumProfile x t) z c=
      fderivWithin ℝ (fun p : ℝ×Phase=>fixedDatumProfile x p.1 p.2)
        (fixedTimeInterval T ×ˢ univ) (t,z) (0,c) := by
  let f := fixedDatumProfile x
  let F := fun p : ℝ×Phase=>f p.1 p.2
  have hF : HasFDerivWithinAt F (fderivWithin ℝ F (fixedTimeInterval T×ˢ univ) (t,z))
      (fixedTimeInterval T×ˢ univ) (t,z) :=
    ((hx.classical.contDiffOn.differentiableOn one_ne_zero) (t,z) ⟨ht,mem_univ z⟩).hasFDerivWithinAt
  let G : Phase→L[ℝ] ℝ×Phase := (0:Phase→L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ Phase)
  have hg : HasFDerivAt (fun w : Phase=>((t,w):ℝ×Phase)) G z :=
    (hasFDerivAt_const t z).prodMk (hasFDerivAt_id z)
  have hmaps : MapsTo (fun w : Phase=>((t,w):ℝ×Phase)) univ (fixedTimeInterval T×ˢ univ) :=
    fun w _=>⟨ht,mem_univ _⟩
  have hc := hF.comp z hg.hasFDerivWithinAt hmaps
  have hfd := hc.fderivWithin uniqueDiffWithinAt_univ
  rw [fderivWithin_univ] at hfd
  have hfun : (F ∘ fun w : Phase=>((t,w):ℝ×Phase))=fun w=>f t w := rfl
  change fderiv ℝ (F ∘ Prod.mk t) z c=_
  rw [hfd]
  simp [G,F,f]

/-- Cancellation of the transport part against Vlasov, in closed
time-strip notation. This is the exact derivative needed for the
pure choice and for the moving part of the mixture. -/
theorem w1_fixed_vlasov_rate {T : ℝ} {x : FixedDatumRaw} (hx : IsFiniteFixedDatum 1 T x)
    {t : ℝ} (ht : t∈fixedTimeInterval T) (z : Phase) (A : Pos) :
    fderivWithin ℝ (fun p : ℝ×Phase=>fixedDatumProfile x p.1 p.2)
      (fixedTimeInterval T ×ˢ univ) (t,z) (1,(velocity z,A))=
      fixedDatumProfile x t z*inner ℝ (velocityScore (fixedDatumProfile x) t z)
        (A-rieszField 2 (fixedDatumProfile x) t (position z)) := by
  let f := fixedDatumProfile x
  let E := rieszField 2 f t (position z)
  have he : ((1:ℝ),(velocity z,A))=((1:ℝ),(velocity z,E))+((0:ℝ),((0:Pos),A-E)) := by
    ext <;> simp [E,sub_eq_add_neg]
  change fderivWithin ℝ (fun p : ℝ×Phase=>f p.1 p.2)
    (fixedTimeInterval T×ˢ univ) (t,z) (1,(velocity z,A))=_
  rw [he,map_add]
  have hEq := hx.classical.equation t ht z
  change fderivWithin ℝ (fun p : ℝ×Phase=>f p.1 p.2)
    (fixedTimeInterval T×ˢ univ) (t,z) (1,(velocity z,E))=0 at hEq
  rw [hEq,zero_add,←w1_fixed_space_deriv hx ht z (0,A-E),←w1_fixed_score_inner hx ht]

end RieszChaos.ProofsB
