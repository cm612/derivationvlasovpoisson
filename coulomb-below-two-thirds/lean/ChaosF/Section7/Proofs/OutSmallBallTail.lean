module

public import ChaosF.Section7.Proofs.ArrProbeIndependent
public import ChaosF.Setting.Basic

/-! # Tails for disjoint tuples in a product array -/

@[expose] public section

namespace ChaosF.Proofs

open Set MeasureTheory Classical
open scoped ENNReal

/-- Positive arity ensures that a slot-injective family consists of distinct tuples. -/
theorem out_small_tail {N d : ℕ} (hd : 0 < d) (μ : Measure Phase) [IsProbabilityMeasure μ]
    (U : Set (Fin d → Phase)) (hU : MeasurableSet U) (C : ℝ) (hC : 0 ≤ C)
    (hmean : (N:ℝ≥0∞)^d * (Measure.pi fun _ : Fin d => μ) U ≤ ENNReal.ofReal C) (t : ℕ) :
    (Measure.pi fun _ : Fin N => μ) {Z | ∃ M : Fin t → Fin d → Fin N,
      Function.Injective (Function.uncurry M) ∧ ∀ e, (Z ∘ M e) ∈ U} ≤
      ENNReal.ofReal (C^t / t.factorial) := by
  let P := Measure.pi fun _ : Fin N => μ
  let Q := Measure.pi fun _ : Fin d => μ
  let ι := {a : Fin d → Fin N // Function.Injective a}
  let support (a : ι) := Finset.univ.image a.val
  let W (a : ι) := {Z : Config N | Z ∘ a.val ∈ U}
  have hW (a : ι) : MeasurableSet (W a) :=
    hU.preimage (arr_tuple_preserving μ a.val a.property).measurable
  have hdep (a : ι) (Z Z' : Config N) (hZ : ∀ i ∈ support a, Z i = Z' i) :
      Z ∈ W a ↔ Z' ∈ W a := by
    change Z ∘ a.val ∈ U ↔ Z' ∘ a.val ∈ U
    have he : Z ∘ a.val = Z' ∘ a.val := funext fun i =>
      hZ _ (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)
    rw [he]
  have hsub : {Z : Config N | ∃ M : Fin t → Fin d → Fin N,
      Function.Injective (Function.uncurry M) ∧ ∀ e, Z ∘ M e ∈ U} ⊆
      {Z | ∃ A : Finset ι, A.card = t ∧ (A : Set ι).PairwiseDisjoint support ∧ ∀ a ∈ A, Z ∈ W a} := by
    rintro Z ⟨M,hM,hZ⟩
    let f (e : Fin t) : ι := ⟨M e,fun i j h => congrArg Prod.snd (hM (show
      Function.uncurry M (e,i) = Function.uncurry M (e,j) from h))⟩
    have hi : Function.Injective f := by
      intro e e' he
      let i : Fin d := ⟨0,hd⟩
      have h : M e i = M e' i := congrFun (congrArg Subtype.val he) i
      exact congrArg Prod.fst (hM (show Function.uncurry M (e,i) =
        Function.uncurry M (e',i) from h))
    refine ⟨Finset.univ.image f,by simp [Finset.card_image_of_injective _ hi],?_,?_⟩
    · intro a ha a' ha' hne
      obtain ⟨e,_,rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp ha)
      obtain ⟨e',_,rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp ha')
      change Disjoint (support (f e)) (support (f e'))
      rw [Finset.disjoint_left]
      intro i hi' hi''
      obtain ⟨j,_,hj⟩ := Finset.mem_image.mp hi'
      obtain ⟨j',_,hj'⟩ := Finset.mem_image.mp hi''
      have h := hM (show Function.uncurry M (e,j) = Function.uncurry M (e',j')
        from hj.trans hj'.symm)
      exact hne (congrArg f (congrArg Prod.fst h))
    · intro a ha
      obtain ⟨e,_,rfl⟩ := Finset.mem_image.mp ha
      exact hZ e
  have hmass (a : ι) : P (W a) = Q U :=
    (arr_tuple_preserving μ a.val a.property).measure_preimage hU.nullMeasurableSet
  have hι : Fintype.card ι ≤ N^d := (Fintype.card_subtype_le _).trans_eq (by simp)
  have hsum : ∑ a : ι, P (W a) ≤ ENNReal.ofReal C := by
    simp only [hmass,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_right
      (by exact_mod_cast hι : (Fintype.card ι : ℝ≥0∞) ≤ (N:ℝ≥0∞)^d)
      (show 0 ≤ Q U from bot_le)).trans hmean
  have hr : ∑ a : ι, (P (W a)).toReal ≤ C := by
    have he : ENNReal.ofReal (∑ a : ι, (P (W a)).toReal) = ∑ a : ι, P (W a) := by
      rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => ENNReal.toReal_nonneg)]
      exact Finset.sum_congr rfl fun a _ => ENNReal.ofReal_toReal (measure_ne_top _ _)
    have hm := ENNReal.toReal_mono ENNReal.ofReal_ne_top (he.symm ▸ hsum)
    simpa only [ENNReal.toReal_ofReal (Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg),
      ENNReal.toReal_ofReal hC] using hm
  refine ((measure_mono hsub).trans (disjoint_witness_tail_proof μ support W hW hdep t)).trans ?_
  exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right
    (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg) hr _) (Nat.cast_nonneg _))

end ChaosF.Proofs
