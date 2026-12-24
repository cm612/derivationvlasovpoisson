module
public import RepulsiveChaos.Infra.Product
public import CoulombCutoff.Infra.Probability.Undecouple

/-! A07: conditioning on the source colours and averaging fixed colour tests. -/

@[expose] public section
namespace RepulsiveChaos
open CoulombCutoff MeasureTheory Set Filter Topology
open Classical
open scoped ENNReal

noncomputable def outerColourLaw (N : ℕ) : Measure (Fin N → Bool) :=
  Measure.pi (fun _ : Fin N => ProbabilityTheory.uniformOn (Set.univ : Set Bool))

/-- The colour law is a probability measure. -/
instance outerColourLaw_isProbabilityMeasure (N : ℕ) : IsProbabilityMeasure (outerColourLaw N) := by
  unfold outerColourLaw; infer_instance

/-- Prescribing the colours on a set `T` of labels has probability `2^{-|T|}` (A.S4.21). -/
theorem outerColourLaw_pattern (N : ℕ) (T : Finset (Fin N)) (b : Fin N → Bool) :
    outerColourLaw N {ξ | ∀ l ∈ T, ξ l = b l} = (2⁻¹ : ENNReal) ^ T.card := by
  classical
  have hset : {ξ : Fin N → Bool | ∀ l ∈ T, ξ l = b l} =
      Set.univ.pi (fun l => if l ∈ T then ({b l} : Set Bool) else Set.univ) := by
    ext ξ
    simp only [Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, true_implies]
    refine ⟨fun h l => ?_, fun h l hl => ?_⟩
    · split_ifs with hl
      · exact h l hl
      · exact Set.mem_univ _
    · simpa [hl] using h l
  have hval : ∀ l, ProbabilityTheory.uniformOn (Set.univ : Set Bool)
      (if l ∈ T then ({b l} : Set Bool) else Set.univ) = if l ∈ T then 2⁻¹ else 1 := by
    intro l
    split_ifs
    · rw [ProbabilityTheory.uniformOn_univ]
      simp
    · exact measure_univ
  rw [hset, outerColourLaw, Measure.pi_pi]
  simp_rw [hval]
  rw [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const]

/-- The probability that `j` is coloured `true` and `i, k` are coloured `false`: `1/8` for
distinct labels ("each distinct triple is kept with probability `1/8`"), `0` if `j ∈ {i, k}`,
`1/4` if `i = k ≠ j`. -/
theorem outerColourLaw_real_triple (N : ℕ) (i j k : Fin N) :
    (outerColourLaw N).real {ξ | ξ j = true ∧ ξ i = false ∧ ξ k = false} =
      if j ≠ i ∧ k ≠ i ∧ k ≠ j then 1 / 8 else if j = i ∨ k = j then 0 else 1 / 4 := by
  classical
  by_cases hji : j = i
  · subst hji
    have : {ξ : Fin N → Bool | ξ j = true ∧ ξ j = false ∧ ξ k = false} = ∅ := by
      ext ξ; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨h1, h2, -⟩; rw [h1] at h2; exact Bool.noConfusion h2
    simp [this]
  by_cases hkj : k = j
  · subst hkj
    have : {ξ : Fin N → Bool | ξ k = true ∧ ξ i = false ∧ ξ k = false} = ∅ := by
      ext ξ; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨h1, -, h2⟩; rw [h1] at h2; exact Bool.noConfusion h2
    simp [this]
  by_cases hki : k = i
  · subst hki
    have : {ξ : Fin N → Bool | ξ j = true ∧ ξ k = false ∧ ξ k = false} =
        {ξ | ∀ l ∈ ({j, k} : Finset (Fin N)), ξ l = decide (l = j)} := by
      ext ξ
      simp only [Set.mem_ofPred_eq, Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp,
        forall_eq, decide_true, Ne.symm hji, decide_false, and_self]
    rw [measureReal_def, this, outerColourLaw_pattern, Finset.card_pair hji]
    simp [hji, hkj]
    norm_num
  · have : {ξ : Fin N → Bool | ξ j = true ∧ ξ i = false ∧ ξ k = false} =
        {ξ | ∀ l ∈ ({j, i, k} : Finset (Fin N)), ξ l = decide (l = j)} := by
      ext ξ
      simp [Ne.symm hji, hkj]
    have hcard : ({j, i, k} : Finset (Fin N)).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_pair (Ne.symm hki)]
      simp [hji, Ne.symm hkj]
    rw [measureReal_def, this, outerColourLaw_pattern, hcard]
    simp [hji, hkj, hki]
    norm_num


def outerMix {α : Type*} {N : ℕ} (σ : Fin N → Bool) (X Y : Fin N → α) : Fin N → α :=
  fun i => if σ i then Y i else X i

/-- The law of a fixed-colour mixing of independent product samples.
Uniform fibre bounds transfer to a bound under the single product law. -/
theorem outer_colour_fibre_bound {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] {N : ℕ} (σ : Fin N → Bool)
    (B : Set (Fin N → α)) (hB : MeasurableSet B) (r : ℝ)
    (hfibre : ∀ X : Fin N → α,
      (Measure.pi fun _ : Fin N => μ) {Y | outerMix σ X Y ∈ B} ≤ ENNReal.ofReal r) :
    (Measure.pi fun _ : Fin N => μ) B ≤ ENNReal.ofReal r := by
  let P := Measure.pi fun _ : Fin N => μ
  have hp := colouring_perm_measurePreserving μ σ
  let S : Set ((Fin N → α) × (Fin N → α)) := {p | outerMix σ p.1 p.2 ∈ B}
  have hmp : MeasurePreserving (fun p : (Fin N → α) × (Fin N → α) =>
      outerMix σ p.1 p.2) (P.prod P) P :=
    (measurePreserving_fst (μ:=P) (ν:=P)).comp hp
  have hSm : MeasurableSet S := hB.preimage hmp.measurable
  have he : (P.prod P) S = P B := hmp.measure_preimage hB.nullMeasurableSet
  rw [← he,Measure.prod_apply hSm]
  exact (lintegral_mono hfibre).trans_eq (by simp)

/-- Average a small fixed-colour failure probability over the colour law. -/
theorem outer_colour_bad_measure {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] {N : ℕ} (B : (Fin N → Bool) → Set α)
    (hB : ∀ σ, MeasurableSet (B σ)) {p η : ℝ} (hp : 0 ≤ p) (hη : 0 < η)
    (hbound : ∀ σ, μ (B σ) ≤ ENNReal.ofReal p) :
    ∃ G : Set α, MeasurableSet G ∧ μ Gᶜ ≤ ENNReal.ofReal (p/η) ∧
      ∀ x ∈ G, outerColourLaw N {σ | x ∈ B σ} ≤ ENNReal.ofReal η := by
  let ν := outerColourLaw N
  let E : Set (α × (Fin N → Bool)) := {w | w.1 ∈ B w.2}
  have hEm : MeasurableSet E := by
    have he : E = ⋃ σ, B σ ×ˢ ({σ} : Set (Fin N → Bool)) := by
      ext p
      simp [E,Set.mem_iUnion]
    rw [he]
    exact MeasurableSet.iUnion fun σ => (hB σ).prod (measurableSet_singleton _)
  let W : α → ENNReal := fun x => ν {σ | x ∈ B σ}
  have hW : Measurable W := measurable_measure_prodMk_left hEm
  let G := {x | W x ≤ ENNReal.ofReal η}
  have hG : MeasurableSet G := measurableSet_le hW measurable_const
  have hmean : ∫⁻ x, W x ∂μ ≤ ENNReal.ofReal p := by
    calc
      _ = (μ.prod ν) E := (Measure.prod_apply hEm).symm
      _ = ∫⁻ σ, μ (B σ) ∂ν := by rw [Measure.prod_apply_symm hEm]; rfl
      _ ≤ _ := (lintegral_mono hbound).trans_eq (by simp)
  refine ⟨G,hG,?_,fun x hx => hx⟩
  have htail := meas_ge_le_lintegral_div (μ:=μ) hW.aemeasurable
    (ENNReal.ofReal_pos.mpr hη).ne' ENNReal.ofReal_ne_top
  refine (measure_mono (show Gᶜ ⊆ {x | ENNReal.ofReal η ≤ W x} from
    fun x hx => by
      change ¬ W x ≤ ENNReal.ofReal η at hx
      exact le_of_lt (lt_of_not_ge hx))).trans ?_
  exact htail.trans (by rw [ENNReal.ofReal_div_of_pos hη]; exact ENNReal.div_le_div_right hmean _)

noncomputable def outerColourSum {N : ℕ} (h : Fin N → Fin N → Fin N → ℝ)
    (σ : Fin N → Bool) : ℝ :=
  ∑ i, ∑ j, ∑ k, if σ j = true ∧ σ i = false ∧ σ k = false then h i j k else 0

theorem outer_colour_expectation {N : ℕ} (h : Fin N → Fin N → Fin N → ℝ)
    (hzero : ∀ i j k, i=j ∨ i=k ∨ j=k → h i j k = 0) :
    ∫ σ, outerColourSum h σ ∂outerColourLaw N = (1/8)*(∑ i, ∑ j, ∑ k, h i j k) := by
  have hp (i j k : Fin N) :
      ∫ σ, (if σ j = true ∧ σ i = false ∧ σ k = false then h i j k else 0) ∂outerColourLaw N =
        (1/8)*h i j k := by
    have he : (fun σ : Fin N → Bool => if σ j = true ∧ σ i = false ∧ σ k = false then h i j k else 0) =
        fun σ => (if σ j = true ∧ σ i = false ∧ σ k = false then (1:ℝ) else 0)*h i j k := by
      funext σ; split <;> simp
    rw [he,integral_mul_const]
    have he' : (fun σ : Fin N → Bool => if σ j = true ∧ σ i = false ∧ σ k = false then (1:ℝ) else 0) =
      Set.indicator {σ | σ j = true ∧ σ i = false ∧ σ k = false} 1 := by
      funext σ; simp [Set.indicator_apply]
    rw [he',integral_indicator_one MeasurableSet.of_discrete,outerColourLaw_real_triple]
    by_cases hji : j=i
    · rw [hzero _ _ _ (Or.inl hji.symm)]; simp
    · by_cases hki : k=i
      · rw [hzero _ _ _ (Or.inr (Or.inl hki.symm))]; simp
      · by_cases hkj : k=j
        · rw [hzero _ _ _ (Or.inr (Or.inr hkj.symm))]; simp
        · simp [hji,hki,hkj]
  unfold outerColourSum
  rw [integral_finsetSum _ fun _ _ => Integrable.of_finite,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_finsetSum _ fun _ _ => Integrable.of_finite,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [integral_finsetSum _ fun _ _ => Integrable.of_finite,Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => hp i j k

/-- Convert a colour-wise good bound and an exceptional colour fraction to
a bound on the full triple sum, using any deterministic absolute cap. -/
theorem outer_colour_average_bound {N : ℕ} (h : Fin N → Fin N → Fin N → ℝ)
    (hzero : ∀ i j k, i=j ∨ i=k ∨ j=k → h i j k = 0)
    (Bad : Set (Fin N → Bool)) {b D η : ℝ}
    (hb : 0 ≤ b) (hD : 0 ≤ D) (hη : 0 ≤ η)
    (hfrac : outerColourLaw N Bad ≤ ENNReal.ofReal η)
    (hgood : ∀ σ ∉ Bad, |outerColourSum h σ| ≤ b)
    (hcap : ∀ σ, |outerColourSum h σ| ≤ D) :
    |∑ i, ∑ j, ∑ k, h i j k| ≤ 8*(b+D*η) := by
  let ν := outerColourLaw N
  have hBd : MeasurableSet Bad := MeasurableSet.of_discrete
  have hprob : ν.real Bad ≤ η :=
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top hfrac).trans_eq (ENNReal.toReal_ofReal hη)
  have hpoint (σ : Fin N → Bool) : ‖outerColourSum h σ‖ ≤ b+Bad.indicator (fun _ => D) σ := by
    rw [Real.norm_eq_abs]
    by_cases hs : σ ∈ Bad
    · rw [indicator_of_mem hs]; linarith [hcap σ]
    · rw [indicator_of_notMem hs,add_zero]; exact hgood σ hs
  have hI : (∫ σ, ‖outerColourSum h σ‖ ∂ν) ≤ b+D*η := by
    calc
      _ ≤ ∫ σ, b+Bad.indicator (fun _ => D) σ ∂ν :=
        integral_mono Integrable.of_finite Integrable.of_finite hpoint
      _ = b+D*ν.real Bad := by
        rw [integral_add (integrable_const _) Integrable.of_finite,integral_indicator_const _ hBd,integral_const]
        simp [measureReal_def]
        ring
      _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_left hprob hD)
  have he := outer_colour_expectation h hzero
  have hle : ‖∫ σ, outerColourSum h σ ∂ν‖ ≤ b+D*η := (norm_integral_le_integral_norm _).trans hI
  rw [he,norm_mul,Real.norm_eq_abs,abs_of_nonneg (by norm_num : (0:ℝ)≤1/8),Real.norm_eq_abs] at hle
  linarith


end RepulsiveChaos
