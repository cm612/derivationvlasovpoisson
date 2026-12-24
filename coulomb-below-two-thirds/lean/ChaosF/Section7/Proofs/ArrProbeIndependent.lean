module

public import ChaosF.Section7.Proofs.ArrProbeCount

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

/-- Reading distinct coordinates from an i.i.d. array gives the product law on those coordinates. -/
theorem arr_tuple_preserving {α : Type*} [MeasurableSpace α] {d N : ℕ}
    (μ : Measure α) [IsProbabilityMeasure μ] (f : Fin d → Fin N) (hf : Function.Injective f) :
    MeasurePreserving (fun Z : Fin N → α => fun r => Z (f r))
      (Measure.pi fun _ : Fin N => μ) (Measure.pi fun _ : Fin d => μ) := by
  let P := Measure.pi fun _ : Fin N => μ
  have hind : iIndepFun (fun (i : Fin N) (Z : Fin N → α) => Z i) P :=
    iIndepFun_pi (X := fun _ => id) (fun _ => aemeasurable_id)
  refine ⟨measurable_pi_iff.mpr (fun r => measurable_pi_apply (f r)), ?_⟩
  rw [(hind.precomp hf).map_fun_eq_pi_map (fun r => (measurable_pi_apply (f r)).aemeasurable)]
  congr 1
  funext r
  exact (measurePreserving_eval (fun _ : Fin N => μ) (f r)).map_eq

/-- The coarse restrictions on disjoint tuples have exactly the product probability. -/
theorem arr_coarse_family {α : Type*} [MeasurableSpace α] {N n k : ℕ}
    (μ : Measure α) [IsProbabilityMeasure μ] (A : Set (Fin (n + 2) → α)) (hA : MeasurableSet A)
    (M : Fin k → Fin (n + 2) → Fin N) (hM : Function.Injective (Function.uncurry M)) :
    (Measure.pi fun _ : Fin N => μ) {Z | ∀ e, (fun r => Z (M e r)) ∈ A} =
      ((Measure.pi fun _ : Fin (n + 2) => μ) A) ^ k := by
  classical
  let P := Measure.pi fun _ : Fin N => μ
  let S := fun e : Fin k => Finset.univ.image (M e)
  let E := fun e : Fin k => {Z : Fin N → α | (fun r => Z (M e r)) ∈ A}
  let g := fun e => (E e).indicator (fun _ => (1 : ℝ≥0∞))
  have hE (e) : MeasurableSet (E e) :=
    hA.preimage (measurable_pi_iff.mpr (fun r => measurable_pi_apply (M e r)))
  have hg (e) : Measurable (g e) := measurable_const.indicator (hE e)
  have hdis (e e' : Fin k) (hne : e ≠ e') : Disjoint (S e) (S e') := by
    rw [Finset.disjoint_left]
    intro i hi hi'
    obtain ⟨r, _, hr⟩ := Finset.mem_image.mp hi
    obtain ⟨r', _, hr'⟩ := Finset.mem_image.mp hi'
    exact (arr_family_disjoint hM).2 hne r r' (hr.trans hr'.symm)
  have hdep (e) (Z Z' : Fin N → α) (hZ : ∀ i ∈ S e, Z i = Z' i) : g e Z = g e Z' := by
    have ht : (fun r => Z (M e r)) = (fun r => Z' (M e r)) :=
      funext fun r => hZ _ (Finset.mem_image.mpr ⟨r, Finset.mem_univ _, rfl⟩)
    simp only [g, indicator_apply, E, mem_ofPred_eq, ht]
  have heq (Z : Fin N → α) :
      {Z' : Fin N → α | ∀ e, Z' ∈ E e}.indicator (fun _ => (1 : ℝ≥0∞)) Z =
        ∏ e, g e Z := by
    by_cases h : ∀ e, Z ∈ E e
    · simp only [indicator_of_mem (show Z ∈ {Z' | ∀ e, Z' ∈ E e} from h), g,
        indicator_of_mem (h _), Finset.prod_const_one]
    · rw [indicator_of_notMem (show Z ∉ {Z' | ∀ e, Z' ∈ E e} from h)]
      obtain ⟨e, he⟩ := not_forall.mp h
      symm
      exact Finset.prod_eq_zero (Finset.mem_univ e) (indicator_of_notMem he _)
  have hall : MeasurableSet {Z : Fin N → α | ∀ e, Z ∈ E e} := by
    rw [show {Z : Fin N → α | ∀ e, Z ∈ E e} = ⋂ e, E e by ext Z; exact mem_iInter.symm]
    exact MeasurableSet.iInter hE
  have hmass (e : Fin k) : P (E e) = (Measure.pi fun _ : Fin (n + 2) => μ) A := by
    have hinj : Function.Injective (M e) := by
      intro r r' hr
      have hslot : (e, r) = (e, r') := hM hr
      exact congrArg Prod.snd hslot
    exact (arr_tuple_preserving μ (M e) hinj).measure_preimage hA.nullMeasurableSet
  change P {Z | ∀ e, Z ∈ E e} = _
  rw [← one_mul (P {Z | ∀ e, Z ∈ E e}), ← lintegral_indicator_const hall,
    lintegral_congr heq, CoulombCutoff.lintegral_prod_indep μ Finset.univ S (fun e _ e' _ => hdis e e') g hg hdep]
  simp only [g, lintegral_indicator_const (hE _), one_mul]
  change (∏ e, P (E e)) = _
  simp only [hmass, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

end ChaosF.Proofs
