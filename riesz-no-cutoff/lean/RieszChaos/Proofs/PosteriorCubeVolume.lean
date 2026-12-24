module
public import RieszChaos.Proofs.PosteriorSelectionMeasurable

@[expose] public section
namespace RieszChaos.Proofs
open MeasureTheory Set
open scoped ENNReal

theorem cube_zero_eq_parameterBox {ell : ℕ} (a : ℝ) :
    cube (0 : Euc ell) a=parameterBox a ell := by
  ext x; simp [cube,parameterBox]

theorem cube_volume {ell : ℕ} (o : Euc ell) (r : ℝ) (hr : 0≤r) :
    volume (cube o r) = (ENNReal.ofReal (2*r))^ell := by
  rw [←(PiLp.volume_preserving_toLp (Fin ell)).measure_preimage (cube_closed o r).measurableSet.nullMeasurableSet]
  have he : (WithLp.toLp 2 : (Fin ell → ℝ) → Euc ell) ⁻¹' cube o r =
    univ.pi (fun i => Icc (o i-r) (o i+r)) := by
    ext x
    simp only [mem_preimage,mem_univ_pi,cube,mem_setOf_eq]
    constructor
    · intro h i
      have hh := abs_le.mp (h i)
      exact ⟨by linarith [hh.1],by linarith [hh.2]⟩
    · intro h i
      exact abs_le.mpr ⟨by linarith [(h i).1],by linarith [(h i).2]⟩
  rw [he,volume_pi,Measure.pi_pi]
  simp only [Real.volume_Icc,show ∀ i : Fin ell, o i+r-(o i-r)=2*r by intro i; ring,
    Finset.prod_const,Finset.card_univ,Fintype.card_fin]

theorem uniformParameterMeasure_eq_volume {ell : ℕ} (a : ℝ) (ha : 0<a) :
    uniformParameterMeasure a ell =
      ((ENNReal.ofReal (2*a))^ell)⁻¹ • (volume : Measure (Euc ell)).restrict (cube 0 a) := by
  let s : Set (Fin ell → ℝ) := univ.pi (fun _ => Icc (-a) a)
  let q := (ENNReal.ofReal (2*a))⁻¹
  haveI : IsProbabilityMeasure (uniformIntervalMeasure a) := isProbabilityMeasure_uniformIntervalMeasure ha
  have hp : Measure.pi (fun _ : Fin ell => uniformIntervalMeasure a) =
      q^ell • (volume : Measure (Fin ell → ℝ)).restrict s := by
    apply Measure.pi_eq
    intro u hu
    rw [smul_apply,smul_eq_mul,Measure.restrict_apply (MeasurableSet.univ_pi hu)]
    unfold s
    rw [←Set.pi_inter_distrib,volume_pi,Measure.pi_pi]
    simp only [uniformIntervalMeasure,if_pos ha,smul_apply,smul_eq_mul,Measure.restrict_apply (hu _),←Finset.prod_mul_distrib]
    rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  unfold uniformParameterMeasure
  rw [hp,Measure.map_smul _ (PiLp.volume_preserving_toLp (Fin ell)).measurable.aemeasurable]
  have he : (WithLp.toLp 2 : (Fin ell → ℝ) → Euc ell) ⁻¹' cube 0 a = s := by
    ext x; simp [s,cube,abs_le,forall_and,Pi.le_def]
  have hmap : ((volume : Measure (Fin ell → ℝ)).restrict s).map (WithLp.toLp 2) =
    (volume : Measure (Euc ell)).restrict (cube 0 a) := by
    rw [←he,←Measure.restrict_map (PiLp.volume_preserving_toLp (Fin ell)).measurable (cube_closed (0:Euc ell) a).measurableSet,
      (PiLp.volume_preserving_toLp (Fin ell)).map_eq]
  rw [hmap]
  simp [q,ENNReal.inv_pow]

theorem cube_subset_doubled {ell : ℕ} (a d : ℝ) (o : Euc ell)
    (hd : 2*d≤a) (ho : o∈cube (0:Euc ell) (a+d)) :
    cube o d ⊆ doubledParameterBox a ell := by
  intro x hx i
  have h := abs_add_le (x i-o i) (o i)
  rw [sub_add_cancel] at h
  exact h.trans (by have h1 := hx i; have h2 := ho i; simp at h2; linarith)

theorem cube_center_set {ell : ℕ} (a d r : ℝ) (hr : r≤d) (x : Euc ell)
    (hx : x∈cube (0:Euc ell) a) :
    {o : Euc ell | o∈cube 0 (a+d) ∧ x∈cube o r} = cube x r := by
  ext o
  constructor
  · rintro ⟨_,h⟩ i
    rw [abs_sub_comm]
    exact h i
  · intro h
    refine ⟨?_,?_⟩
    · intro i
      have he := abs_add_le (o i-x i) (x i)
      rw [sub_add_cancel] at he
      simp only [PiLp.zero_apply, sub_zero]
      exact he.trans (by have h1 := h i; have h2 := hx i; simp at h2; linarith)
    · intro i
      rw [abs_sub_comm]
      exact h i

end RieszChaos.Proofs
