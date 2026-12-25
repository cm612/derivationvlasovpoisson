module
public import RepulsiveChaos.Long.GroupDefs
public import RepulsiveChaos.Long.Pure.Cross

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [RepulsiveChaos.ProfileFamily]
namespace RepulsiveChaos
open MeasureTheory Set Filter Topology
open scoped ENNReal
open Classical

/-- A function on `α × β` with discrete `β` is continuous on `S × univ` as soon as each slice is
continuous on `S` (the slice `z.2 = j` is a neighbourhood of `(t, j)`). -/
theorem continuousOn_slices {α β γ : Type*} [TopologicalSpace α] [TopologicalSpace β]
    [DiscreteTopology β] [TopologicalSpace γ] (S : Set α) (G : α → β → γ)
    (hG : ∀ j, ContinuousOn (fun t => G t j) S) :
    ContinuousOn (fun z : α × β => G z.1 z.2) (S ×ˢ univ) := by
  rintro ⟨t, j⟩ ⟨ht, -⟩
  have hO : IsOpen {z : α × β | z.2 = j} := by
    have e : {z : α × β | z.2 = j} = Prod.snd ⁻¹' {j} := rfl
    rw [e]
    exact (isOpen_discrete ({j} : Set β)).preimage continuous_snd
  have hmem : ∀ᶠ z in 𝓝 ((t, j) : α × β), z.2 = j := hO.mem_nhds rfl
  have hc : ContinuousWithinAt (fun z : α × β => G z.1 j) (S ×ˢ univ) (t, j) := by
    have h1 : ContinuousWithinAt (fun u : α => G u j) S ((t, j).1) := hG j t ht
    exact h1.comp (f := Prod.fst) continuous_fst.continuousWithinAt (fun z hz => hz.1)
  refine hc.congr_of_eventuallyEq ?_ rfl
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds hmem] with z hz
  rw [hz]

/-- The prefix times map into `[0, T]`. -/
theorem prefix_time_mem {p : StressParams} {H s τ : ℝ} (hH : 0 < H) (hs : s ∈ Icc 0 p.T)
    (hτ : τ ∈ Icc 0 (H * s)) : τ / H ∈ Icc 0 p.T := by
  refine ⟨div_nonneg hτ.1 hH.le, ?_⟩
  have h1 : τ / H ≤ s := by
    rw [div_le_iff₀ hH]
    linarith [hτ.2, mul_comm H s]
  exact h1.trans hs.2

/-- Unit length of the scaled direction at a prefix time between distinct labels. -/
theorem scaledN_unit_of_mem {n : ℕ} (p : StressParams) (a : StressPaths n) (ha : StressData p a)
    {H s : ℝ} (hH : 0 < H) (hs : s ∈ Icc 0 p.T) (τ : ℝ) (hτ : τ ∈ Icc 0 (H * s))
    (i j : Fin n) (hij : i ≠ j) : ‖scaledN a H τ i j‖ = 1 := by
  have hpos : 0 < relR a (τ / H) i j :=
    ha.distinct _ (prefix_time_mem hH hs hτ) i j hij
  unfold scaledN relN
  rw [norm_smul, norm_inv, Real.norm_of_nonneg hpos.le]
  have hR : relR a (τ / H) i j = ‖relX a (τ / H) i j‖ := rfl
  rw [← hR]
  exact inv_mul_cancel₀ hpos.ne'

/-- (DL1) The direction map is a.e. measurable for any measure carried by the prefix `[0,Hs] × Fin n`. -/
theorem scaledN_aemeasurable {n : ℕ} (p : StressParams) (a : StressPaths n) (ha : StressData p a) {H s : ℝ}
    (hH : speedScale p H) (hs : s ∈ Icc 0 p.T) (i : Fin n) (μ : Measure (ℝ × Fin n))
    (hμ : μ (Icc 0 (H * s) ×ˢ (univ : Set (Fin n)))ᶜ = 0) :
    AEMeasurable (fun z : ℝ × Fin n => scaledN a H z.1 i z.2) μ := by
  obtain ⟨j₀, -, hH1, -⟩ := hH
  have hH0 : 0 < H := by
    have : (0:ℝ) < 2 ^ j₀ := by positivity
    linarith [show (1:ℝ) ≤ H from hH1]
  have hmaps : MapsTo (fun u : ℝ => u / H) (Icc 0 (H * s)) (Icc 0 p.T) :=
    fun u hu => prefix_time_mem hH0 hs hu
  have hG : ∀ j : Fin n, ContinuousOn (fun u : ℝ => a.x (u / H) j) (Icc 0 (H * s)) :=
    fun j => (ha.continuous_x j).comp (continuous_id.div_const H).continuousOn hmaps
  have hF : ContinuousOn (fun z : ℝ × Fin n => a.x (z.1 / H) z.2)
      (Icc 0 (H * s) ×ˢ univ) :=
    continuousOn_slices _ (fun u j => a.x (u / H) j) hG
  have hFi : ContinuousOn (fun z : ℝ × Fin n => a.x (z.1 / H) i) (Icc 0 (H * s) ×ˢ univ) :=
    (hG i).comp continuousOn_fst (fun z hz => hz.1)
  have hFc : ContinuousOn (fun z : ℝ × Fin n => a.x (z.1 / H) i - a.x (z.1 / H) z.2)
      (Icc 0 (H * s) ×ˢ univ) := hFi.sub hF
  have hSm : MeasurableSet (Icc 0 (H * s) ×ˢ (univ : Set (Fin n))) :=
    measurableSet_Icc.prod MeasurableSet.univ
  have hae : ∀ᵐ z ∂μ, z ∈ Icc 0 (H * s) ×ˢ (univ : Set (Fin n)) := by
    rw [ae_iff]
    exact hμ
  rw [← Measure.restrict_eq_self_of_ae_mem hae]
  have hFm : AEMeasurable (fun z : ℝ × Fin n => a.x (z.1 / H) i - a.x (z.1 / H) z.2)
      (μ.restrict (Icc 0 (H * s) ×ˢ (univ : Set (Fin n)))) := hFc.aemeasurable hSm
  have hfun : (fun z : ℝ × Fin n => scaledN a H z.1 i z.2) =
      fun z => (‖a.x (z.1 / H) i - a.x (z.1 / H) z.2‖)⁻¹ •
        (a.x (z.1 / H) i - a.x (z.1 / H) z.2) := rfl
  rw [hfun]
  exact (hFm.norm.inv).smul hFm


theorem speedScale_pos {p : StressParams} {H : ℝ} (hH : speedScale p H) : 0 < H := by
  obtain ⟨j₀, -, hH1, -⟩ := hH
  linarith

/-- (DL2) Unit length a.e.: on `{z.1 ∈ [0,Hs], z.2 ≠ i}` the relative radius is positive (`StressData.distinct`). -/
theorem scaledN_norm_ae {n : ℕ} (p : StressParams) (a : StressPaths n) (ha : StressData p a) {H s : ℝ}
    (hH : speedScale p H) (hs : s ∈ Icc 0 p.T) (i : Fin n) (μ : Measure (ℝ × Fin n))
    (hμ : μ {z : ℝ × Fin n | z.1 ∈ Icc 0 (H * s) ∧ z.2 ≠ i}ᶜ = 0) :
    ∀ᵐ z ∂μ, ‖scaledN a H z.1 i z.2‖ = 1 := by
  have hH0 := speedScale_pos hH
  rw [ae_iff]
  refine measure_mono_null ?_ hμ
  intro z hz hgood
  exact hz (scaledN_unit_of_mem p a ha hH0 hs z.1 hgood.1 i z.2 (Ne.symm hgood.2))

/-- (DL3) Assembly of `direction_law_facts`: `Measure.map` of a probability measure by an a.e. measurable map is a probability
measure, and the a.e. unit length transfers through `ae_map_iff`. -/
theorem direction_law_facts_assembly {n : ℕ} (p : StressParams) (a : StressPaths n)
    (H s t c : ℝ) (i : Fin n) (ha : StressData p a) (hH : speedScale p H)
    (hs : s ∈ Icc 0 p.T)
    (hprob : IsProbabilityMeasure (normalizedObservation p a H s t c i))
    (hsupp : normalizedObservation p a H s t c i (observationFilter p a H s t c i)ᶜ=0) :
    IsProbabilityMeasure (directionLaw p a H s t c i) ∧
    (∀ᵐ v ∂directionLaw p a H s t c i, ‖v‖=1) := by
  have hfilt : ∀ z ∈ observationFilter p a H s t c i, z.1 ∈ Icc 0 (H * s) ∧ z.2 ≠ i :=
    fun z hz => ⟨hz.1, hz.2.1⟩
  have hgood : normalizedObservation p a H s t c i {z : ℝ × Fin n | z.1 ∈ Icc 0 (H * s) ∧ z.2 ≠ i}ᶜ = 0 :=
    measure_mono_null (by intro z hz hz'; exact hz (hfilt z hz')) hsupp
  have hS : normalizedObservation p a H s t c i (Icc 0 (H * s) ×ˢ (univ : Set (Fin n)))ᶜ = 0 :=
    measure_mono_null (by intro z hz hz'; exact hz ⟨(hfilt z hz').1, mem_univ _⟩) hsupp
  have hmeas := scaledN_aemeasurable p a ha hH hs i _ hS
  have hae := scaledN_norm_ae p a ha hH hs i _ hgood
  have := hprob
  unfold directionLaw
  refine ⟨(Measure.isProbabilityMeasure_map_iff hmeas).2 inferInstance, ?_⟩
  rw [ae_map_iff hmeas (isClosed_eq continuous_norm continuous_const).measurableSet]
  exact hae


/-- (CH4) Reading the family: for `(i,j,e)` with `i<j`, retained, long, clean, the centres of this passage are `q 0, …, q (m-1)`
(`m ≥ 2`, injective) and the laws telescope: `ν 0 = dirac n(e.1)`, `ν m = dirac n(e.2)`, `incomingLaw (q r) = ν r`,
`outgoingLaw (q r) = ν (r+1)`, and `ν r` is the direction law at the time of the predecessor. -/
theorem chain_laws_of_family {n : ℕ} (p : StressParams) (a : StressPaths n) (H s rho c : ℝ) (fam : CentreFamily n)
    (hfam : fam.Valid p a H s rho) (i j : Fin n) (e : ℝ × ℝ) (hij : i < j)
    (he : retainedExcursion a H s rho i j e) (hl : longPassage p a H s i e) (hc : cleanLong p a H s i j e) :
    ∃ m : ℕ, 2 ≤ m ∧ ∃ q : Fin m → Fin fam.count, Function.Injective q ∧
      (∀ x, samePassage (fam.centre x) i j e ↔ ∃ r, q r = x) ∧
      ∃ ν : ℕ → Measure Pos,
        ν 0 = Measure.dirac (scaledN a H e.1 i j) ∧ ν m = Measure.dirac (scaledN a H e.2 i j) ∧
        (∀ r : Fin m, incomingLaw p a H s c (fam.centre (q r)) = ν r ∧
          outgoingLaw p a H s c (fam.centre (q r)) = ν (r + 1)) ∧
        (∀ r : Fin m, 0 < r.val → ν r.val = directionLaw p a H s (fam.centre (q ⟨r.val - 1, by omega⟩)).time c i) := by
  obtain ⟨-, -, hall⟩ := hfam
  obtain ⟨m, hm2, seq, hseqinj, hsame, hfirst, hlast, hlink⟩ := hall i j e hij he hl hc
  have hsp : ∀ r : Fin m, (fam.centre (seq r)).anchor = i ∧ (fam.centre (seq r)).companion = j ∧
      (fam.centre (seq r)).passage = e := fun r => (hsame (seq r)).2 ⟨r, rfl⟩
  have htl : ∀ r r' : Fin m, r'.val = r.val + 1 → (fam.centre (seq r)).time < (fam.centre (seq r')).time ∧
      (fam.centre (seq r')).time ≤ e.2 ∧ (fam.centre (seq r')).previous = some (fam.centre (seq r)).time := by
    intro r r' hr'
    obtain ⟨h1, h2, h3⟩ := hlink r r' hr'
    refine ⟨h1, ?_, h3⟩
    rw [h2]
    exact min_le_left _ _
  let tm : ℕ → ℝ := fun k => if h : k < m then (fam.centre (seq ⟨k, h⟩)).time else e.2
  let ν : ℕ → Measure Pos := fun k => if k = 0 then Measure.dirac (scaledN a H e.1 i j)
    else if k < m then directionLaw p a H s (tm (k - 1)) c i
    else Measure.dirac (scaledN a H e.2 i j)
  refine ⟨m, hm2, seq, hseqinj, hsame, ν, ?_, ?_, ?_, ?_⟩
  · simp [ν]
  · simp [ν, show m ≠ 0 by omega]
  · intro r
    obtain ⟨ha', hc', hp'⟩ := hsp r
    have hinc : incomingLaw p a H s c (fam.centre (seq r)) = ν r.val := by
      rcases Nat.eq_zero_or_pos r.val with h0 | hpos
      · obtain ⟨-, hprev0⟩ := hfirst r h0
        simp only [incomingLaw, hprev0, hp', ha', hc', ν, h0, if_true]
      · have hr0 : r.val - 1 < m := by omega
        have hlk := htl ⟨r.val - 1, hr0⟩ r (by simp only; omega)
        simp only [incomingLaw, hlk.2.2, ha', ν]
        rw [if_neg (by omega), if_pos r.isLt]
        simp only [tm, dif_pos hr0]
    have hout : outgoingLaw p a H s c (fam.centre (seq r)) = ν (r.val + 1) := by
      rcases lt_or_eq_of_le (show r.val + 1 ≤ m from r.isLt) with hlt | heq
      · have hr' : (⟨r.val + 1, hlt⟩ : Fin m).val = r.val + 1 := rfl
        have hlk := htl r ⟨r.val + 1, hlt⟩ hr'
        have hne : ¬ ((fam.centre (seq r)).time = (fam.centre (seq r)).passage.2) := by
          rw [hp']
          exact (hlk.1.trans_le hlk.2.1).ne
        simp only [outgoingLaw, if_neg hne, ha', ν]
        rw [if_neg (by omega), if_pos hlt]
        simp only [tm, Nat.add_sub_cancel, dif_pos r.isLt]
      · have hnot : ¬ (r.val + 1 < m) := by omega
        have hnz : r.val + 1 ≠ 0 := by omega
        have hl' := hlast r heq
        have hne : (fam.centre (seq r)).time = (fam.centre (seq r)).passage.2 := by
          rw [hp', hl']
        unfold outgoingLaw
        rw [if_pos hne]
        simp only [ν, hnz, hnot, hp', ha', hc', ↓reduceIte]
    exact ⟨hinc, hout⟩
  · intro r hr
    have hr0 : r.val - 1 < m := by omega
    simp only [ν, tm, if_neg (show r.val ≠ 0 by omega), if_pos r.isLt, dif_pos hr0]

/-- (CH5) Assembly of `direction_chain_bound`: `CH4`, `direction_law_facts_assembly` for each `ν r`, `CH3`, `Finset.sum_image`
for the injective `q`, and `excursionDirection = crossNorm (n e.1) (n e.2)` against the two Diracs. -/
theorem direction_chain_bound_assembly {n : ℕ} (p : StressParams) (a : StressPaths n)
    (ha : StressData p a) (H s rho c : ℝ) (hH : speedScale p H)
    (hs : s ∈ Icc 0 p.T) (fam : CentreFamily n) (hfam : fam.Valid p a H s rho)
    (hprob : ∀ q, IsProbabilityMeasure (normalizedObservation p a H s
      (fam.centre q).time c (fam.centre q).anchor) ∧
      normalizedObservation p a H s (fam.centre q).time c (fam.centre q).anchor
        (observationFilter p a H s (fam.centre q).time c (fam.centre q).anchor)ᶜ=0)
    (i j : Fin n) (e : ℝ × ℝ) (hij : i < j)
    (he : retainedExcursion a H s rho i j e) (hl : longPassage p a H s i e)
    (hc : cleanLong p a H s i j e) :
    excursionDirection a H i j e ≤
      ∑ q ∈ Finset.univ.filter (fun q => samePassage (fam.centre q) i j e),
        angleCost p a H s c (fam.centre q) := by
  obtain ⟨m, hm2, q, hqinj, hqsame, ν, h0, hm, hlinks, hmid⟩ :=
    chain_laws_of_family p a H s rho c fam hfam i j e hij he hl hc
  have hH0 := speedScale_pos hH
  obtain ⟨hdeep, -, -⟩ := he
  have he1 : e.1 ∈ Icc 0 (H * s) := ⟨hdeep.1, hdeep.2.1.le.trans hdeep.2.2.1⟩
  have he2 : e.2 ∈ Icc 0 (H * s) := ⟨hdeep.1.trans hdeep.2.1.le, hdeep.2.2.1⟩
  have hij' : i ≠ j := ne_of_lt hij
  have hdiracUnit : ∀ x : Pos, ‖x‖ = 1 → ∀ᵐ v ∂(Measure.dirac x), ‖v‖ = 1 := by
    intro x hx
    rw [ae_dirac_iff (isClosed_eq continuous_norm continuous_const).measurableSet]
    exact hx
  have hanc : ∀ r : Fin m, (fam.centre (q r)).anchor = i := fun r => ((hqsame (q r)).2 ⟨r, rfl⟩).1
  have hdirUnit : ∀ k, k ≤ m → IsProbabilityMeasure (ν k) ∧ ∀ᵐ v ∂ν k, ‖v‖ = 1 := by
    intro k hk
    rcases Nat.eq_zero_or_pos k with hk0 | hkpos
    · subst hk0
      rw [h0]
      exact ⟨inferInstance, hdiracUnit _ (scaledN_unit_of_mem p a ha hH0 hs e.1 he1 i j hij')⟩
    rcases lt_or_eq_of_le hk with hklt | hkeq
    · have hkm : k - 1 < m := by omega
      have hmk := hmid ⟨k, hklt⟩ hkpos
      have hP := (hprob (q ⟨k - 1, hkm⟩)).1
      have hS := (hprob (q ⟨k - 1, hkm⟩)).2
      rw [hanc ⟨k - 1, hkm⟩] at hP hS
      have hdl := direction_law_facts_assembly p a H s _ c i ha hH hs hP hS
      have hmk' : ν k = directionLaw p a H s (fam.centre (q ⟨k - 1, hkm⟩)).time c i := hmk
      rw [hmk']
      exact hdl
    · subst hkeq
      rw [hm]
      exact ⟨inferInstance, hdiracUnit _ (scaledN_unit_of_mem p a ha hH0 hs e.2 he2 i j hij')⟩
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  have hchain := crossNorm_measure_chain m' ν (fun r hr => (hdirUnit r (by omega)).1)
    (fun r hr => (hdirUnit r (by omega)).2)
  rw [h0, hm] at hchain
  have hset : Finset.univ.filter (fun x => samePassage (fam.centre x) i j e) =
      Finset.univ.image q := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro h
      exact (hqsame x).1 h
    · rintro ⟨r, hr⟩
      exact (hqsame x).2 ⟨r, hr⟩
  have hLHS : excursionDirection a H i j e =
      ∫ x, ∫ y, crossNorm x y ∂(Measure.dirac (scaledN a H e.2 i j))
        ∂(Measure.dirac (scaledN a H e.1 i j)) := by
    simp [excursionDirection, integral_dirac]
  have hRHS : ∑ x ∈ Finset.univ.filter (fun x => samePassage (fam.centre x) i j e),
      angleCost p a H s c (fam.centre x) =
      ∑ r ∈ Finset.range (m' + 1), ∫ x, ∫ y, crossNorm x y ∂ν (r + 1) ∂ν r := by
    rw [hset, Finset.sum_image (fun x _ y _ hxy => hqinj hxy)]
    rw [← Fin.sum_univ_eq_sum_range (fun r => ∫ x, ∫ y, crossNorm x y ∂ν (r + 1) ∂ν r) (m' + 1)]
    apply Finset.sum_congr rfl
    intro r _
    unfold angleCost
    rw [(hlinks r).2, (hlinks r).1]
  rw [hLHS, hRHS]
  exact hchain

end RepulsiveChaos
