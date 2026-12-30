module
public import RieszChaos.ProofsB.InfoData.VariantPathRate

@[expose] public section
namespace RieszChaos.ProofsB
open MeasureTheory Set Filter
open scoped InnerProductSpace

/-- The score identity for the actual finite-data regularity
assumption, rather than assuming an all-orders soft profile. -/
theorem w1_variant_score_inner {M : ℕ} {T : ℝ} {α ρ : ℕ → ℝ} {χ : ℝ → ℝ} {x : VariantDatumRaw} (hx : IsFiniteVariantDatum M T α ρ χ x) (hM : 1≤M) {N : ℕ} (hN : 2≤N)
    {t : ℝ} (ht : t∈fixedTimeInterval T) (z : Phase) (w : Pos) :
    variantDatumProfile x N t z * inner ℝ (velocityScore (variantDatumProfile x N) t z) w =
      fderiv ℝ (variantDatumProfile x N t) z (0,w) := by
  let f := variantDatumProfile x N
  have hne : f t z≠0 := (hx.positive N hN t ht z).ne'
  have hd : Differentiable ℝ (f t) := (hx.contDiff_time N hN t ht).differentiable (by exact_mod_cast (show M≠0 by omega))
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

/-- Cancellation of the transport part against Vlasov, in closed
time-strip notation. This is the exact derivative needed for the
pure choice and for the moving part of the mixture. -/
theorem w1_variant_vlasov_rate {M : ℕ} {T : ℝ} {α ρ : ℕ → ℝ} {χ : ℝ → ℝ} {x : VariantDatumRaw} (hx : IsFiniteVariantDatum M T α ρ χ x) (hM : 1≤M) {N : ℕ} (hN : 2≤N)
    {t : ℝ} (ht : t∈fixedTimeInterval T) (z : Phase) (A : Pos) :
    fderivWithin ℝ (fun p : ℝ×Phase=>variantDatumProfile x N p.1 p.2)
      (fixedTimeInterval T ×ˢ univ) (t,z) (1,(velocity z,A))=
      variantDatumProfile x N t z*inner ℝ (velocityScore (variantDatumProfile x N) t z)
        (A-variantRieszField (α N) (ρ N) χ (variantDatumProfile x N) t (position z)) := by
  let f := variantDatumProfile x N
  let E := variantRieszField (α N) (ρ N) χ f t (position z)
  have he : ((1:ℝ),(velocity z,A))=((1:ℝ),(velocity z,E))+((0:ℝ),((0:Pos),A-E)) := by
    ext <;> simp [E,sub_eq_add_neg]
  change fderivWithin ℝ (fun p : ℝ×Phase=>f p.1 p.2)
    (fixedTimeInterval T×ˢ univ) (t,z) (1,(velocity z,A))=_
  rw [he,map_add]
  have hEq := (hx.classical N hN).equation t ht z
  change fderivWithin ℝ (fun p : ℝ×Phase=>f p.1 p.2)
    (fixedTimeInterval T×ˢ univ) (t,z) (1,(velocity z,E))=0 at hEq
  rw [hEq,zero_add,←w1_variant_space_deriv hx hN ht z (0,A-E),←w1_variant_score_inner hx hM hN ht]


end RieszChaos.ProofsB
