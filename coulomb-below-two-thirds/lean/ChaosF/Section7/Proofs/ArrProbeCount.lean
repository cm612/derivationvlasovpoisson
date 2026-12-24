module

public import ChaosF.Level0.Proofs.DisjointWitness

@[expose] public section

namespace ChaosF.Proofs

open Set MeasureTheory
open scoped ENNReal

/-- Injectivity on all slots makes the ordered tuples distinct and their label sets disjoint. -/
theorem arr_family_disjoint {N n k : ℕ} {M : Fin k → Fin (n + 2) → Fin N}
    (hM : Function.Injective (Function.uncurry M)) :
    Function.Injective M ∧
      (∀ ⦃e e'⦄, e ≠ e' → ∀ r r', M e r ≠ M e' r') := by
  constructor
  · intro e e' h
    have hslot : (e, (0 : Fin (n + 2))) = (e', (0 : Fin (n + 2))) :=
      hM (congrFun h 0)
    exact congrArg Prod.fst hslot
  · intro e e' he r r' h
    have hslot : (e, r) = (e', r') := hM h
    exact he (congrArg Prod.fst hslot)

/-- The witness event is empty when there are fewer labels than tuple slots. -/
theorem arr_event_empty_of_lt {Ω : Type*} {N n k : ℕ} (hN : N < k * (n + 2))
    (W : (Fin (n + 2) → Fin N) → Set Ω) :
    {Z | ∃ M : Fin k → Fin (n + 2) → Fin N,
      Function.Injective (Function.uncurry M) ∧ ∀ e, Z ∈ W (M e)} = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  rintro Z ⟨M, hM, _⟩
  have hslots : k * (n + 2) ≤ N := by
    simpa only [Fintype.card_prod, Fintype.card_fin] using
      Fintype.card_le_of_injective (Function.uncurry M) hM
  exact (Nat.not_le_of_gt hN) hslots

/-- A witness family gives at least `k!` enumerations in the sum of family indicators. -/
theorem arr_event_subset {Ω : Type*} {N n k : ℕ}
    (W : (Fin (n + 2) → Fin N) → Set Ω)
    (E : (Fin k → Fin (n + 2) → Fin N) → Set Ω)
    (hE : ∀ M, Function.Injective (Function.uncurry M) → (⋂ e, W (M e)) ⊆ E M) :
    {Z | ∃ M : Fin k → Fin (n + 2) → Fin N,
      Function.Injective (Function.uncurry M) ∧ ∀ e, Z ∈ W (M e)} ⊆
      {Z | (k.factorial : ℝ≥0∞) ≤ ∑ M, (E M).indicator (fun _ : Ω => (1 : ℝ≥0∞)) Z} := by
  classical
  rintro Z ⟨M, hM, hZ⟩
  let s : Finset (Fin (n + 2) → Fin N) := Finset.univ.image M
  have hs : s.card = k := by
    simp only [s, Finset.card_image_of_injective _ (arr_family_disjoint hM).1,
      Finset.card_univ, Fintype.card_fin]
  apply witness_factorial_count k s hs
  intro f hf hmem
  have hm (e : Fin k) : ∃ i, M i = f e := by
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (hmem e)
    exact ⟨i, hi⟩
  choose idx hidx using hm
  have hidx_inj : Function.Injective idx := by
    intro a b hab
    exact hf ((hidx a).symm.trans ((congrArg M hab).trans (hidx b)))
  have hf_flat : Function.Injective (Function.uncurry f) := by
    rintro ⟨a, r⟩ ⟨b, r'⟩ h
    have hslot : (idx a, r) = (idx b, r') :=
      hM ((congrFun (hidx a) r).trans (h.trans (congrFun (hidx b) r').symm))
    have hr : r = r' := congrArg Prod.snd hslot
    exact Prod.ext (hidx_inj (congrArg Prod.fst hslot)) hr
  apply indicator_of_mem
  apply hE f hf_flat
  exact mem_iInter.mpr fun e => (hidx e) ▸ hZ (idx e)

/-- A bound for each prescribed injective family yields the factorial tail for existence. -/
theorem arr_probe_count {Ω : Type*} [MeasurableSpace Ω] {N n k : ℕ}
    (μ : Measure Ω) (W : (Fin (n + 2) → Fin N) → Set Ω) (p : ℝ≥0∞)
    (hfixed : ∀ M : Fin k → Fin (n + 2) → Fin N,
      Function.Injective (Function.uncurry M) → μ (⋂ e, W (M e)) ≤ p ^ k) :
    μ {Z | ∃ M : Fin k → Fin (n + 2) → Fin N,
      Function.Injective (Function.uncurry M) ∧ ∀ e, Z ∈ W (M e)} ≤
      ((N : ℝ≥0∞) ^ (n + 2) * p) ^ k / (k.factorial : ℝ≥0∞) := by
  classical
  let E := fun M : Fin k → Fin (n + 2) → Fin N =>
    if Function.Injective (Function.uncurry M) then toMeasurable μ (⋂ e, W (M e)) else ∅
  have hE (M) : MeasurableSet (E M) := by
    unfold E
    split_ifs
    · exact measurableSet_toMeasurable _ _
    · exact MeasurableSet.empty
  have hE_le (M) : μ (E M) ≤ p ^ k := by
    unfold E
    split_ifs with h
    · simpa only [measure_toMeasurable] using hfixed M h
    · simp
  have hsub := arr_event_subset W E (fun M h => by
    simpa only [E, ite_eq_left h] using subset_toMeasurable μ (⋂ e, W (M e)))
  let G := fun Z : Ω => ∑ M, (E M).indicator (fun _ : Ω => (1 : ℝ≥0∞)) Z
  have hG : Measurable G :=
    Finset.measurable_sum _ fun M _ => measurable_const.indicator (hE M)
  have hsum : (∫⁻ Z, G Z ∂μ) ≤ ((N : ℝ≥0∞) ^ (n + 2) * p) ^ k := by
    unfold G
    rw [lintegral_finsetSum _ (fun M _ => measurable_const.indicator (hE M))]
    simp_rw [lintegral_indicator_const (hE _), one_mul]
    calc
      _ ≤ ∑ _M : Fin k → Fin (n + 2) → Fin N, p ^ k :=
        Finset.sum_le_sum fun M _ => hE_le M
      _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_pi_const, Fintype.card_fin,
          nsmul_eq_mul, Nat.cast_pow, mul_pow]
  have hfac : (0 : ℝ≥0∞) < k.factorial := by exact_mod_cast Nat.factorial_pos k
  have hfacfin : (k.factorial : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  have hmark := mul_meas_ge_le_lintegral₀ (μ := μ) hG.aemeasurable (k.factorial : ℝ≥0∞)
  calc
    _ ≤ μ {Z | (k.factorial : ℝ≥0∞) ≤ G Z} := measure_mono hsub
    _ ≤ _ := (ENNReal.le_div_iff_mul_le (Or.inl hfac.ne') (Or.inl hfacfin)).mpr
      (by simpa only [mul_comm] using hmark.trans hsum)

/-- Insert the enlarged coarse-tuple mean into the family count. -/
theorem arr_probe_count_of_mean {Ω : Type*} [MeasurableSpace Ω] {N n k : ℕ}
    (μ : Measure Ω) (W : (Fin (n + 2) → Fin N) → Set Ω) (q : ℝ≥0∞) (a m : ℝ)
    (ha : 0 ≤ a) (hm : 0 ≤ m)
    (hmean : (N : ℝ≥0∞) ^ (n + 2) * q ≤ ENNReal.ofReal m)
    (hfixed : ∀ M : Fin k → Fin (n + 2) → Fin N,
      Function.Injective (Function.uncurry M) → μ (⋂ e, W (M e)) ≤ (ENNReal.ofReal a * q) ^ k) :
    μ {Z | ∃ M : Fin k → Fin (n + 2) → Fin N,
      Function.Injective (Function.uncurry M) ∧ ∀ e, Z ∈ W (M e)} ≤
      ENNReal.ofReal ((a * m) ^ k / k.factorial) := by
  refine (arr_probe_count μ W (ENNReal.ofReal a * q) hfixed).trans ?_
  have hp : (N : ℝ≥0∞) ^ (n + 2) * (ENNReal.ofReal a * q) ≤ ENNReal.ofReal (a * m) := by
    rw [ENNReal.ofReal_mul ha, mul_left_comm]
    exact mul_le_mul_right hmean (ENNReal.ofReal a)
  rw [ENNReal.ofReal_div_of_pos (by exact_mod_cast Nat.factorial_pos k),
    ENNReal.ofReal_natCast, ENNReal.ofReal_pow (mul_nonneg ha hm)]
  exact ENNReal.div_le_div_right (pow_le_pow_left hp k) _

end ChaosF.Proofs
