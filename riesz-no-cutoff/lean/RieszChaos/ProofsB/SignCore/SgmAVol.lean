module

public import RieszChaos.ProofsB.S5.Limit.S5LimitCore
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

@[expose] public section
namespace RieszChaos.ProofsB

open MeasureTheory Set
open scoped ENNReal

theorem sgma_posPar_vol : volume (posBasis.parallelepiped : Set Pos) = 1 :=
  (EuclideanSpace.basisFun (Fin 3) ℝ).volume_parallelepiped

theorem sgma_phasePar :
    (phaseBasis.parallelepiped : Set Phase) =
      (posBasis.parallelepiped : Set Pos) ×ˢ (posBasis.parallelepiped : Set Pos) := by
  ext ⟨x, v⟩
  simp only [Module.Basis.coe_parallelepiped, mem_parallelepiped_iff, Set.mem_prod,
    Fintype.sum_sum_type]
  constructor
  · rintro ⟨t, ht, h⟩
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sum, Prod.snd_sum, phaseBasis_inl,
      phaseBasis_inr, Prod.smul_mk, smul_zero, Finset.sum_const_zero, add_zero, zero_add,
      posBasis_apply] at h1 h2
    exact ⟨⟨fun i => t (Sum.inl i), ⟨fun i => ht.1 _, fun i => ht.2 _⟩, by simpa [posBasis_apply] using h1⟩,
      ⟨fun i => t (Sum.inr i), ⟨fun i => ht.1 _, fun i => ht.2 _⟩, by simpa [posBasis_apply] using h2⟩⟩
  · rintro ⟨⟨t1, ht1, h1⟩, ⟨t2, ht2, h2⟩⟩
    refine ⟨fun a => Sum.elim t1 t2 a, ⟨fun a => ?_, fun a => ?_⟩, ?_⟩
    · rcases a with a | a
      · exact ht1.1 a
      · exact ht2.1 a
    · rcases a with a | a
      · exact ht1.2 a
      · exact ht2.2 a
    · simp only [posBasis_apply] at h1 h2
      simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, phaseBasis_inl,
        phaseBasis_inr, Prod.mk_add_mk, Prod.smul_mk, smul_zero, zero_add, add_zero]
      refine Prod.ext ?_ ?_ <;> simp [Prod.fst_sum, Prod.snd_sum, h1, h2]

theorem sgma_phase_vol : (phaseBasis.addHaar : Measure Phase) = volume := by
  rw [Module.Basis.addHaar_eq_iff, sgma_phasePar, Measure.volume_eq_prod, Measure.prod_prod,
    sgma_posPar_vol, mul_one]


/-- The Lebesgue measure on a finite product of copies of `ℝ` is the Haar basis measure. -/
theorem sgma_pi_addHaar (ι : Type) [Fintype ι] :
    (Pi.basisFun ℝ ι).addHaar = (volume : Measure (ι → ℝ)) := by
  rw [Module.Basis.addHaar_def, Module.Basis.parallelepiped_basisFun, addHaarMeasure_eq_volume_pi]

/-- The linear map from the coordinates `x (e, a)` to the phase points `∑ a, x (e, a) • phaseBasis a`. -/
noncomputable def sgmaLc (r : ℕ) :
    (Fin r × (Sum (Fin 3) (Fin 3)) → ℝ) ≃ₗ[ℝ] (Fin r → Phase) :=
  (LinearEquiv.funCongrLeft ℝ ℝ (Equiv.sigmaEquivProd (Fin r) (Sum (Fin 3) (Fin 3)))).trans
    ((LinearEquiv.piCurry ℝ (fun _ _ => ℝ)).trans
      (LinearEquiv.piCongrRight fun _ => phaseBasis.equivFun.symm))

theorem sgmaLc_apply (r : ℕ) (x : Fin r × (Sum (Fin 3) (Fin 3)) → ℝ) (e : Fin r) :
    sgmaLc r x e = ∑ a, x (e, a) • phaseBasis a := by
  simp only [sgmaLc, LinearEquiv.trans_apply, LinearEquiv.piCongrRight_apply, LinearEquiv.piCurry_apply,
    ]
  rw [Module.Basis.equivFun_symm_apply]
  rfl


theorem sgma_phasePar_vol : volume (phaseBasis.parallelepiped : Set Phase) = 1 := by
  rw [← sgma_phase_vol]
  exact Module.Basis.addHaar_self phaseBasis

/-- The pushforward of the coordinate volume under `sgmaLc` is the phase volume. -/
theorem sgma_map_lc (r : ℕ) :
    Measure.map (sgmaLc r) (volume : Measure (Fin r × (Sum (Fin 3) (Fin 3)) → ℝ)) =
      (volume : Measure (Fin r → Phase)) := by
  rw [← sgma_pi_addHaar]
  refine (Module.Basis.map_addHaar _ (sgmaLc r).toContinuousLinearEquiv).trans ?_
  have hSF : SigmaFinite (volume : Measure (Fin r → Phase)) := by
    haveI : ∀ _ : Fin r, SigmaFinite (volume : Measure Phase) := fun _ => inferInstance
    exact Measure.pi.sigmaFinite _
  haveI := hSF
  refine (Module.Basis.addHaar_eq_iff _ (volume : Measure (Fin r → Phase))).mpr ?_
  have hsum : ∀ t : Fin r × (Sum (Fin 3) (Fin 3)) → ℝ,
      ∑ i, t i • ((Pi.basisFun ℝ (Fin r × (Sum (Fin 3) (Fin 3)))).map
        (sgmaLc r).toContinuousLinearEquiv.toLinearEquiv) i = sgmaLc r t := by
    intro t
    have h := (Pi.basisFun ℝ (Fin r × (Sum (Fin 3) (Fin 3)))).sum_repr t
    simp only [Pi.basisFun_repr] at h
    simp only [Module.Basis.map_apply, ← map_smul, ← map_sum]
    rw [h]
    rfl
  have hset : ((Pi.basisFun ℝ (Fin r × (Sum (Fin 3) (Fin 3)))).map
      (sgmaLc r).toContinuousLinearEquiv.toLinearEquiv).parallelepiped
      = Set.pi Set.univ (fun _ : Fin r => (phaseBasis.parallelepiped : Set Phase)) := by
    ext w
    rw [Module.Basis.coe_parallelepiped, mem_parallelepiped_iff, Set.mem_univ_pi]
    constructor
    · rintro ⟨t, ht, rfl⟩ e
      rw [hsum, sgmaLc_apply, Module.Basis.coe_parallelepiped, mem_parallelepiped_iff]
      exact ⟨fun a => t (e, a), ⟨fun a => ht.1 (e, a), fun a => ht.2 (e, a)⟩, rfl⟩
    · intro hw
      have hw' : ∀ e : Fin r, ∃ t ∈ Set.Icc (0 : Sum (Fin 3) (Fin 3) → ℝ) 1,
          w e = ∑ a, t a • phaseBasis a := by
        intro e
        have h := hw e
        rw [Module.Basis.coe_parallelepiped, mem_parallelepiped_iff] at h
        exact h
      choose s hs hws using hw'
      refine ⟨fun p => s p.1 p.2, ⟨fun p => (hs p.1).1 p.2, fun p => (hs p.1).2 p.2⟩, ?_⟩
      rw [hsum (fun p => s p.1 p.2)]
      funext e
      rw [sgmaLc_apply]
      exact hws e
  rw [hset]
  show Measure.pi (fun _ : Fin r => (volume : Measure Phase))
    (Set.pi Set.univ fun _ => (phaseBasis.parallelepiped : Set Phase)) = 1
  have hP : volume (parallelepiped ℝ ⇑phaseBasis) = 1 := sgma_phasePar_vol
  rw [Measure.pi_pi]
  simp [hP]

end RieszChaos.ProofsB
