module

public import ChaosF.MathlibImports
public import CoulombCutoff.Short.S3Product.Disjoint

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace ChaosF.Proofs
universe u v

theorem witness_factorial_count {ι : Type v} [Fintype ι] (b : ℕ) (s : Finset ι) (hs : s.card=b)
    (G : (Fin b→ι)→ℝ≥0∞)
    (hG : ∀ f : Fin b→ι, Function.Injective f→(∀ i,f i∈s)→G f=1) :
    (b.factorial:ℝ≥0∞)≤∑ f,G f := by
  classical
  let e : Fin b ≃ s := Fintype.equivOfCardEq (by simpa using hs.symm)
  let v := fun π : Equiv.Perm (Fin b)=>fun i=>(e (π i)).val
  have hv : Function.Injective v := by
    intro π σ h
    apply Equiv.ext
    intro i
    exact e.injective (Subtype.ext (congrFun h i))
  let emb : Equiv.Perm (Fin b) ↪ (Fin b→ι) := ⟨v,hv⟩
  calc
    _=∑ π : Equiv.Perm (Fin b),G (v π) := by
      have he (π : Equiv.Perm (Fin b)) : G (v π)=1 :=
        hG _ (Subtype.val_injective.comp (e.injective.comp π.injective)) (fun i=>(e (π i)).property)
      simp [he,Fintype.card_perm]
    _=∑ f∈Finset.univ.map emb,G f := (Finset.sum_map _ emb G).symm
    _≤_ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _=>zero_le)

theorem disjoint_witness_tail_proof {α : Type u} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    {N : ℕ} {ι : Type v} [Fintype ι] (support : ι → Finset (Fin N))
    (W : ι → Set (Fin N → α)) (hW : ∀ a, MeasurableSet (W a))
    (hdep : ∀ a (Z Z' : Fin N → α), (∀ i ∈ support a, Z i = Z' i) → (Z ∈ W a ↔ Z' ∈ W a)) (b : ℕ) :
    Measure.pi (fun _ : Fin N => μ)
        {Z | ∃ s : Finset ι, s.card = b ∧ (s : Set ι).PairwiseDisjoint support ∧ ∀ a ∈ s, Z ∈ W a}
      ≤ ENNReal.ofReal
          ((∑ a, (Measure.pi (fun _ : Fin N => μ) (W a)).toReal) ^ b / (b.factorial : ℝ)) := by
  classical
  let P := Measure.pi (fun _ : Fin N=>μ)
  letI : IsProbabilityMeasure P := inferInstanceAs (IsProbabilityMeasure (Measure.pi (fun _ : Fin N=>μ)))
  let A := fun a : ι=> (W a).indicator (fun _ : Fin N→α=>(1:ℝ≥0∞))
  have hAm (a) : Measurable (A a) := measurable_const.indicator (hW a)
  let good := fun f : Fin b→ι=> Function.Injective f ∧ ∀ i j, i≠j→Disjoint (support (f i)) (support (f j))
  let G := fun Z (f : Fin b→ι)=>if good f then ∏ i,A (f i) Z else 0
  let F := fun Z=>∑ f : Fin b→ι,G Z f
  have hG (f : Fin b→ι) : Measurable (fun Z=>G Z f) := by
    unfold G
    split
    · exact Finset.measurable_prod _ fun i _=>hAm (f i)
    · exact measurable_const
  have hFm : Measurable F := Finset.measurable_sum _ fun f _=>hG f
  have hEV : ∫⁻ Z,F Z ∂P≤(∑ a,P (W a))^b := by
    have he : (∫⁻ Z,F Z ∂P)=∑ f : Fin b→ι,if good f then ∏ i,P (W (f i)) else 0 := by
      unfold F
      rw [lintegral_finsetSum _ (fun f _=>hG f)]
      apply Finset.sum_congr rfl
      intro f hf
      unfold G
      by_cases h : good f
      · simp only [if_pos h]
        rw [CoulombCutoff.lintegral_prod_indep μ Finset.univ (fun i=>support (f i))
          (fun i _ j _ hij=>h.2 i j hij) (fun i=>A (f i)) (fun i=>hAm (f i))]
        · simp_rw [A,lintegral_indicator_const (hW _),one_mul]
          rfl
        · intro i Z Z' hZ
          unfold A
          simp only [indicator_apply]
          rw [hdep (f i) Z Z' hZ]
      · simp [h]
    rw [he]
    calc
      _≤∑ f : Fin b→ι,∏ i,P (W (f i)) := Finset.sum_le_sum fun f _=>by split_ifs <;> simp
      _=_ := by simpa using (Finset.prod_univ_sum (fun _ : Fin b=>(Finset.univ : Finset ι)) (fun _ a=>P (W a))).symm
  have hsub : {Z : Fin N→α|∃ s : Finset ι,s.card=b∧(s : Set ι).PairwiseDisjoint support∧∀ a∈s,Z∈W a}⊆
      {Z|(b.factorial:ℝ≥0∞)≤F Z} := by
    rintro Z ⟨s,hs,hdis,hall⟩
    apply witness_factorial_count b s hs (G Z)
    intro f hf hmem
    have hgood : good f := ⟨hf,fun i j hij=>hdis (hmem i) (hmem j) (hf.ne hij)⟩
    unfold G
    rw [if_pos hgood]
    have he (i : Fin b) : A (f i) Z=1 := indicator_of_mem (hall _ (hmem i)) _
    simp [he]
  have hmark := mul_meas_ge_le_lintegral₀ (μ:=P) hFm.aemeasurable (b.factorial:ℝ≥0∞)
  have hmul : (b.factorial:ℝ≥0∞)*P {Z|(b.factorial:ℝ≥0∞)≤F Z} ≤ (∑ a,P (W a))^b :=
    hmark.trans hEV
  have hfac : 0<(b.factorial:ℝ≥0∞) := by exact_mod_cast Nat.factorial_pos b
  have hfacfin : (b.factorial:ℝ≥0∞)≠⊤ := ENNReal.natCast_ne_top _
  have hsum : (∑ a,P (W a))=ENNReal.ofReal (∑ a,(P (W a)).toReal) := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun _ _=>ENNReal.toReal_nonneg)]
    exact Finset.sum_congr rfl fun a _=>(ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
  calc
    _≤P {Z|(b.factorial:ℝ≥0∞)≤F Z} := measure_mono hsub
    _≤(∑ a,P (W a))^b/(b.factorial:ℝ≥0∞) := (ENNReal.le_div_iff_mul_le (Or.inl hfac.ne') (Or.inl hfacfin)).mpr (by simpa [mul_comm] using hmul)
    _=_ := by rw [hsum,←ENNReal.ofReal_pow (Finset.sum_nonneg fun _ _=>ENNReal.toReal_nonneg),←ENNReal.ofReal_natCast,←ENNReal.ofReal_div_of_pos (by exact_mod_cast Nat.factorial_pos b)]

end ChaosF.Proofs
