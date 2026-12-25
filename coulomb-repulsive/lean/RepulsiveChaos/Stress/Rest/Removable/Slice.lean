module

public import RepulsiveChaos.Stress.Rest.Removable.AffineBump

/-! # Removable work: closed forms for the active sum of bumps (R2 helper). -/

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [RepulsiveChaos.ProfileFamily]
namespace RepulsiveChaos
open MeasureTheory Set Metric Finset Filter Topology

/-- The free coordinate at time `t` is linear in the phase variable. -/
noncomputable def freeLin (T t : ℝ) : Phase →L[ℝ] Phase :=
  LinearMap.toContinuousLinearMap
    { toFun := freeCoordinate T t
      map_add' := fun a b => by
        apply Prod.ext
        · simp only [freeCoordinate, Prod.fst_add, Prod.snd_add, smul_add, Prod.mk_add_mk]
          module
        · simp [freeCoordinate]
      map_smul' := fun c a => by
        apply Prod.ext
        · simp only [freeCoordinate, Prod.smul_fst, Prod.smul_snd, RingHom.id_apply, smul_sub, smul_smul]
          module
        · simp [freeCoordinate] }

theorem freeLin_apply (T t : ℝ) (z : Phase) : freeLin T t z = freeCoordinate T t z := rfl

/-- Iterated derivative of one bump composed with the free coordinate. -/
theorem iteratedFDeriv_bump_free (T t : ℝ) (b : Phase → ℝ) (hb : ContDiff ℝ 3 b) (c : Phase)
    (j : ℕ) (hj : j ≤ 3) (z : Phase) (m : Fin j → Phase) :
    iteratedFDeriv ℝ j (fun z => b (freeCoordinate T t z - c)) z m =
      iteratedFDeriv ℝ j b (freeCoordinate T t z - c) (fun k => freeLin T t (m k)) := by
  have hsub : ContDiff ℝ 3 (fun u : Phase => b (u - c)) := hb.comp (contDiff_id.sub contDiff_const)
  have hcomp : (fun z => b (freeCoordinate T t z - c)) = (fun u : Phase => b (u - c)) ∘ freeLin T t := rfl
  have htr : iteratedFDeriv ℝ j (fun u : Phase => b (u - c)) (freeLin T t z) =
      iteratedFDeriv ℝ j b (freeLin T t z - c) := by
    have e : (fun u : Phase => b (u - c)) = fun u => b (u + (-c)) := by
      funext u; rw [sub_eq_add_neg]
    rw [e, iteratedFDeriv_comp_add_right]
    congr 1
  rw [hcomp, ContinuousLinearMap.iteratedFDeriv_comp_right (freeLin T t) hsub z (by exact_mod_cast hj),
    ContinuousMultilinearMap.compContinuousLinearMap_apply, htr, freeLin_apply]

end RepulsiveChaos
