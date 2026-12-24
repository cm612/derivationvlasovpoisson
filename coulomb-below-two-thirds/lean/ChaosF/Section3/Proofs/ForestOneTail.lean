module

public import ChaosF.Level0.Proofs.DisjointWitness
public import ChaosF.Section3.Proofs.GroupOmit

/-! # Tail bound for disjoint tree families (`fo_tail`) -/

@[expose] public section

open MeasureTheory Set Finset Classical
open scoped ENNReal

namespace ChaosF.Proofs


/-- Marginal law of the coordinates along an injective index map. -/
lemma fo_marg {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ] {N k : ℕ}
    (x : Fin k → Fin N) (hx : Function.Injective x) (H : Set (Fin k → α)) (hH : MeasurableSet H) :
    Measure.pi (fun _ : Fin N => μ) ((fun Z : Fin N → α => fun j => Z (x j)) ⁻¹' H) =
      Measure.pi (fun _ : Fin k => μ) H := by
  have hΦ : Measurable (fun Z : Fin N → α => fun j => Z (x j)) :=
    measurable_pi_iff.mpr (fun j => measurable_pi_apply (x j))
  have hmap : (Measure.pi (fun _ : Fin N => μ)).map (fun Z : Fin N → α => fun j => Z (x j)) =
      Measure.pi (fun _ : Fin k => μ) := by
    refine (Measure.pi_eq fun s hs => ?_).symm
    rw [Measure.map_apply hΦ (MeasurableSet.univ_pi hs)]
    have hpre : (fun Z : Fin N → α => fun j => Z (x j)) ⁻¹' (Set.univ.pi s) =
        Set.univ.pi (fun i : Fin N => ⋂ (j : Fin k) (_ : x j = i), s j) := by
      ext Z
      simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_iInter]
      constructor
      · intro h i j hj
        subst hj
        exact h j
      · intro h j
        exact h (x j) j rfl
    have hT : ∀ i ∉ Finset.univ.image x, μ (⋂ (j : Fin k) (_ : x j = i), s j) = 1 := by
      intro i hi
      have : (⋂ (j : Fin k) (_ : x j = i), s j) = Set.univ :=
        Set.eq_univ_of_forall fun z => by
          simp only [Set.mem_iInter]
          intro j hj
          exact absurd (Finset.mem_image.2 ⟨j, Finset.mem_univ _, hj⟩) hi
      rw [this, measure_univ]
    have hI : ∀ j, μ (⋂ (j' : Fin k) (_ : x j' = x j), s j') = μ (s j) := by
      intro j
      congr 1
      ext z
      simp only [Set.mem_iInter]
      constructor
      · intro h
        exact h j rfl
      · intro h j' hj'
        rw [show j' = j from hx hj']
        exact h
    rw [hpre, Measure.pi_pi]
    rw [← Finset.prod_subset (Finset.subset_univ (Finset.univ.image x)) (fun i _ hi => hT i hi),
      Finset.prod_image (fun a _ b _ h => hx h)]
    exact Finset.prod_congr rfl fun j _ => hI j
  rw [← hmap, Measure.map_apply hΦ hH]

/-- The family of tree tuples: the measurable hull of the event `E n` in the coordinates of
an injective tuple `x`. -/
noncomputable def foW {α : Type*} [MeasurableSpace α] (μ : Measure α) (E : (n : ℕ) → Set (Fin (n + 1) → α))
    (N m₀ : ℕ) (x : GoTup N m₀) : Set (Fin N → α) :=
  {Z | Function.Injective x.2 ∧ (fun j => Z (x.2 j)) ∈
    toMeasurable (Measure.pi fun _ : Fin (x.1.val + 1) => μ) (E x.1.val)}

lemma foW_meas {α : Type*} [MeasurableSpace α] (μ : Measure α) (E : (n : ℕ) → Set (Fin (n + 1) → α))
    (N m₀ : ℕ) (a : GoTup N m₀) : MeasurableSet (foW μ E N m₀ a) := by
  by_cases hinj : Function.Injective a.2
  · have h : foW μ E N m₀ a = (fun Z : Fin N → α => fun j => Z (a.2 j)) ⁻¹'
        toMeasurable (Measure.pi fun _ : Fin (a.1.val + 1) => μ) (E a.1.val) := by
      ext Z; simp [foW, hinj]
    rw [h]
    exact (measurableSet_toMeasurable _ _).preimage
      (measurable_pi_iff.mpr fun j => measurable_pi_apply (a.2 j))
  · have h : foW μ E N m₀ a = ∅ := by ext Z; simp [foW, hinj]
    rw [h]; exact MeasurableSet.empty

lemma foW_dep {α : Type*} [MeasurableSpace α] (μ : Measure α) (E : (n : ℕ) → Set (Fin (n + 1) → α))
    (N m₀ : ℕ) (a : GoTup N m₀) (Z Z' : Fin N → α) (h : ∀ i ∈ goSupp a, Z i = Z' i) :
    Z ∈ foW μ E N m₀ a ↔ Z' ∈ foW μ E N m₀ a := by
  have hf : (fun j => Z (a.2 j)) = fun j => Z' (a.2 j) :=
    funext fun j => h (a.2 j) (by simp [goSupp])
  simp only [foW, Set.mem_setOf_eq, hf]

lemma fo_pow_bound (S M : ℝ) (hS : 0 ≤ S) (hSM : S ≤ M) (b : ℕ) (hb : 1 ≤ b) :
    S ^ b / (b.factorial : ℝ) ≤ (Real.exp 1 * M / b) ^ b := by
  have hbpos : (0 : ℝ) < b := by exact_mod_cast hb
  have hf : (0 : ℝ) < b.factorial := by exact_mod_cast Nat.factorial_pos b
  have h1 : (b : ℝ) ^ b ≤ Real.exp b * b.factorial := by
    have := Real.pow_div_factorial_le_exp (x := (b : ℝ)) hbpos.le b
    rwa [div_le_iff₀ hf] at this
  have hexp : Real.exp 1 ^ b = Real.exp (b : ℝ) := by
    rw [← Real.exp_nat_mul]; norm_num
  have hbb : (0 : ℝ) < (b : ℝ) ^ b := pow_pos hbpos b
  rw [div_pow, div_le_div_iff₀ hf hbb, mul_pow]
  calc S ^ b * (b : ℝ) ^ b ≤ M ^ b * (b : ℝ) ^ b :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hS hSM b) hbb.le
    _ ≤ M ^ b * (Real.exp 1 ^ b * b.factorial) := by
        apply mul_le_mul_of_nonneg_left _ (pow_nonneg (le_trans hS hSM) b)
        rw [hexp]; exact h1
    _ = Real.exp 1 ^ b * M ^ b * b.factorial := by ring

lemma fo_term {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    (E : (n : ℕ) → Set (Fin (n + 1) → α)) (N m₀ : ℕ) (a : Fin m₀) (x : Fin (a.val + 1) → Fin N) :
    (Measure.pi (fun _ : Fin N => μ) (foW μ E N m₀ ⟨a, x⟩)).toReal ≤
      (Measure.pi (fun _ : Fin (a.val + 1) => μ) (E a.val)).toReal := by
  by_cases hinj : Function.Injective x
  · have h : foW μ E N m₀ ⟨a, x⟩ = (fun Z : Fin N → α => fun j => Z (x j)) ⁻¹'
        toMeasurable (Measure.pi fun _ : Fin (a.val + 1) => μ) (E a.val) := by
      ext Z; simp [foW, hinj]
    rw [h, fo_marg μ x hinj _ (measurableSet_toMeasurable _ _), measure_toMeasurable]
  · have h : foW μ E N m₀ ⟨a, x⟩ = ∅ := by ext Z; simp [foW, hinj]
    rw [h, measure_empty, ENNReal.toReal_zero]
    exact ENNReal.toReal_nonneg

lemma fo_sum_le {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    (E : (n : ℕ) → Set (Fin (n + 1) → α)) (N m₀ : ℕ) :
    ∑ a : GoTup N m₀, (Measure.pi (fun _ : Fin N => μ) (foW μ E N m₀ a)).toReal ≤
      ∑ n ∈ Finset.range m₀, (N : ℝ) ^ (n + 1) *
        (Measure.pi (fun _ : Fin (n + 1) => μ) (E n)).toReal := by
  rw [Fintype.sum_sigma]
  rw [← Fin.sum_univ_eq_sum_range (fun n => (N : ℝ) ^ (n + 1) *
    (Measure.pi (fun _ : Fin (n + 1) => μ) (E n)).toReal) m₀]
  apply Finset.sum_le_sum
  intro a _
  calc ∑ x : Fin (a.val + 1) → Fin N, (Measure.pi (fun _ : Fin N => μ) (foW μ E N m₀ ⟨a, x⟩)).toReal
      ≤ ∑ _x : Fin (a.val + 1) → Fin N,
          (Measure.pi (fun _ : Fin (a.val + 1) => μ) (E a.val)).toReal :=
        Finset.sum_le_sum fun x _ => fo_term μ E N m₀ a x
    _ = (N : ℝ) ^ (a.val + 1) * (Measure.pi (fun _ : Fin (a.val + 1) => μ) (E a.val)).toReal := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, nsmul_eq_mul]
        simp only [Fintype.card_fin, Nat.cast_pow]

theorem fo_tail {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    {N m₀ : ℕ} (E : (n : ℕ) → Set (Fin (n + 1) → α)) (M : ℝ) (hM0 : 0 ≤ M)
    (hM : ∑ n ∈ Finset.range m₀, (N : ℝ) ^ (n + 1) *
      (Measure.pi (fun _ : Fin (n + 1) => μ) (E n)).toReal ≤ M)
    (b : ℕ) (hb : 1 ≤ b) :
    ∃ G : Set (Fin N → α), MeasurableSet G ∧
      Measure.pi (fun _ : Fin N => μ) Gᶜ ≤ ENNReal.ofReal ((Real.exp 1 * M / b) ^ b) ∧
      ∀ Z ∈ G, ∀ 𝒯 : Finset (Finset (Fin N)),
        (∀ T ∈ 𝒯, ∀ T' ∈ 𝒯, T ≠ T' → Disjoint T T') →
        (∀ T ∈ 𝒯, ∃ x : GoTup N m₀, goSupp x = T ∧ Function.Injective x.2 ∧
          (fun j => Z (x.2 j)) ∈ E x.1.val) → 𝒯.card < b := by
  set D : Set (Fin N → α) := {Z | ∃ s : Finset (GoTup N m₀), s.card = b ∧
    (s : Set (GoTup N m₀)).PairwiseDisjoint goSupp ∧ ∀ a ∈ s, Z ∈ foW μ E N m₀ a} with hD
  have hDm : MeasurableSet D := by
    have hU : D = ⋃ s : Finset (GoTup N m₀), {Z | (s.card = b ∧
        (s : Set (GoTup N m₀)).PairwiseDisjoint goSupp) ∧ ∀ a ∈ s, Z ∈ foW μ E N m₀ a} :=
      Set.ext fun Z => ⟨fun ⟨s, h⟩ => Set.mem_iUnion.2 ⟨s, ⟨h.1, h.2.1⟩, h.2.2⟩,
        fun h => by
          obtain ⟨s, hs⟩ := Set.mem_iUnion.1 h
          exact ⟨s, hs.1.1, hs.1.2, hs.2⟩⟩
    rw [hU]
    refine MeasurableSet.iUnion fun s => ?_
    by_cases hp : s.card = b ∧ (s : Set (GoTup N m₀)).PairwiseDisjoint goSupp
    · have he : {Z : Fin N → α | (s.card = b ∧ (s : Set (GoTup N m₀)).PairwiseDisjoint goSupp) ∧
          ∀ a ∈ s, Z ∈ foW μ E N m₀ a} = ⋂ a ∈ s, foW μ E N m₀ a := by
        ext Z; simp [hp]
      rw [he]
      exact Finset.measurableSet_biInter s (fun a _ => foW_meas μ E N m₀ a)
    · have he : {Z : Fin N → α | (s.card = b ∧ (s : Set (GoTup N m₀)).PairwiseDisjoint goSupp) ∧
          ∀ a ∈ s, Z ∈ foW μ E N m₀ a} = ∅ := by
        ext Z; simp [hp]
      rw [he]; exact MeasurableSet.empty
  have hS : 0 ≤ ∑ a : GoTup N m₀, (Measure.pi (fun _ : Fin N => μ) (foW μ E N m₀ a)).toReal :=
    Finset.sum_nonneg fun a _ => ENNReal.toReal_nonneg
  have hSM := (fo_sum_le μ E N m₀).trans hM
  refine ⟨Dᶜ, hDm.compl, ?_, ?_⟩
  · rw [compl_compl]
    refine (disjoint_witness_tail_proof μ goSupp (foW μ E N m₀) (foW_meas μ E N m₀)
      (foW_dep μ E N m₀) b).trans ?_
    exact ENNReal.ofReal_le_ofReal (fo_pow_bound _ M hS hSM b hb)
  · intro Z hZ 𝒯 hdisj hrep
    rw [Set.mem_compl_iff] at hZ
    by_contra hlt
    push_neg at hlt
    refine hZ ?_
    obtain ⟨t, htsub, htcard⟩ := Finset.exists_subset_card_eq hlt
    have hc : ∀ T ∈ t, ∃ x : GoTup N m₀, goSupp x = T ∧ Function.Injective x.2 ∧
        (fun j => Z (x.2 j)) ∈ E x.1.val := fun T hT => hrep T (htsub hT)
    choose F hFT hFinj hFE using hc
    have hinj : Set.InjOn (fun T : {T // T ∈ t} => F T.1 T.2) ↑(t.attach) := by
      intro T1 _ T2 _ h
      have h' := congrArg goSupp h
      rw [hFT, hFT] at h'
      exact Subtype.ext h'
    refine ⟨t.attach.image (fun T => F T.1 T.2), ?_, ?_, ?_⟩
    · rw [Finset.card_image_of_injOn (fun T1 hT1 T2 hT2 h => hinj hT1 hT2 h), Finset.card_attach,
        htcard]
    · intro a ha a' ha' hne
      obtain ⟨T, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 ha)
      obtain ⟨T', -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 ha')
      have hTT : T.1 ≠ T'.1 := by
        intro h
        exact hne (by rw [Subtype.ext h])
      show Disjoint (goSupp (F T.1 T.2)) (goSupp (F T'.1 T'.2))
      rw [hFT, hFT]
      exact hdisj T.1 (htsub T.2) T'.1 (htsub T'.2) hTT
    · intro a ha
      obtain ⟨T, -, rfl⟩ := Finset.mem_image.1 ha
      exact ⟨hFinj T.1 T.2, subset_toMeasurable _ _ (hFE T.1 T.2)⟩

end ChaosF.Proofs
