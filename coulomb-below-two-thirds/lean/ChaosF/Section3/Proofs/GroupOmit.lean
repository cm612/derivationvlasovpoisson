module

public import ChaosF.Level0.Proofs.DisjointWitness

/-! # Omission of labels covered by batches (abstract form)

A batch of type `σ` is a family of pairwise disjoint injective tuples of labels whose
configuration lies in the event `E σ n` of the tuple length `n + 1`.  Outside a set of small
probability, a maximal family of pairwise disjoint batches yields a set `O` of fewer than
`r b m₀` labels which meets every batch. -/

@[expose] public section

open MeasureTheory Set Classical
open scoped ENNReal

namespace ChaosF.Proofs

/-- The marginal law of a tuple of distinct coordinates of a product measure is the product measure. -/
theorem go_marginal {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    {N k : ℕ} (t : Fin k → Fin N) (ht : Function.Injective t) (F : Set (Fin k → α))
    (hF : MeasurableSet F) :
    Measure.pi (fun _ : Fin N => μ) ((fun Z : Fin N → α => fun j => Z (t j)) ⁻¹' F) =
      Measure.pi (fun _ : Fin k => μ) F := by
  have hmeas : Measurable (fun Z : Fin N → α => fun j => Z (t j)) :=
    measurable_pi_iff.mpr (fun j => measurable_pi_apply _)
  have hmap : Measure.map (fun Z : Fin N → α => fun j => Z (t j)) (Measure.pi (fun _ : Fin N => μ))
      = Measure.pi (fun _ : Fin k => μ) := by
    refine (Measure.pi_eq fun s hs => ?_).symm
    rw [Measure.map_apply hmeas (MeasurableSet.univ_pi hs)]
    let q : Fin N → Set α := fun i => if h : ∃ j, t j = i then s (Classical.choose h) else univ
    have hq : ∀ j, q (t j) = s j := by
      intro j
      have h : ∃ j', t j' = t j := ⟨j, rfl⟩
      have hcj : Classical.choose h = j := ht (Classical.choose_spec h)
      simp only [q, dif_pos h, hcj]
    have hpre : (fun Z : Fin N → α => fun j => Z (t j)) ⁻¹' (univ.pi s) = univ.pi q := by
      ext Z
      simp only [mem_preimage, mem_univ_pi]
      constructor
      · intro hZ i
        by_cases h : ∃ j, t j = i
        · have hc := Classical.choose_spec h
          have hZi : Z i = Z (t (Classical.choose h)) := by rw [hc]
          simp only [q, dif_pos h, hZi]
          exact hZ _
        · simp only [q, dif_neg h]
          exact mem_univ _
      · intro hZ j
        have hqj := hZ (t j)
        rw [← hq j]
        exact hqj
    rw [hpre, Measure.pi_pi]
    have hsub : (Finset.univ : Finset (Fin N)) ⊇ Finset.univ.image t := Finset.subset_univ _
    rw [← Finset.prod_subset hsub (fun i _ hi => by
        have : ¬ ∃ j, t j = i := by
          rintro ⟨j, rfl⟩
          exact hi (Finset.mem_image_of_mem t (Finset.mem_univ j))
        simp only [q, dif_neg this, measure_univ]), Finset.prod_image (fun x _ y _ hxy => ht hxy)]
    simp only [hq]
  have := congrArg (fun ν : Measure (Fin k → α) => ν F) hmap
  rw [Measure.map_apply hmeas hF] at this
  exact this

/-- A tuple of labels of length `n + 1 ≤ m₀`. -/
abbrev GoTup (N m₀ : ℕ) : Type := Σ n : Fin m₀, Fin (n.val + 1) → Fin N

/-- The labels of a tuple. -/
def goSupp {N m₀ : ℕ} (x : GoTup N m₀) : Finset (Fin N) := Finset.univ.image x.2

/-- A batch of type `σ` in `Z`: `b` pairwise disjoint injective tuples whose configurations lie in `E σ n`. -/
def GoBatch {α Ty : Type*} {N m₀ : ℕ} (E : Ty → (n : ℕ) → Set (Fin (n + 1) → α)) (b : ℕ) (Z : Fin N → α)
    (σ : Ty) (B : Finset (GoTup N m₀)) : Prop :=
  B.card = b ∧ (∀ x ∈ B, Function.Injective x.2 ∧ (fun j => Z (x.2 j)) ∈ E σ x.1.val) ∧
    ∀ x ∈ B, ∀ y ∈ B, x ≠ y → Disjoint (goSupp x) (goSupp y)

/-- The measurable hull of the event of a tuple of type `σ`. -/
noncomputable def goF {α : Type*} [MeasurableSpace α] (μ : Measure α) {Ty : Type*} (E : Ty → (n : ℕ) → Set (Fin (n + 1) → α))
    (σ : Ty) (n : ℕ) : Set (Fin (n + 1) → α) :=
  toMeasurable (Measure.pi fun _ : Fin (n + 1) => μ) (E σ n)

/-- The index `(i, x)`: the tuple `x` is a member of the `i`-th batch of the sequence of types. -/
def goW {α : Type*} [MeasurableSpace α] {N m₀ r : ℕ} (μ : Measure α) {Ty : Type*} (E : Ty → (n : ℕ) → Set (Fin (n + 1) → α))
    (σs : Fin r → Ty) (a : Fin r × GoTup N m₀) : Set (Fin N → α) :=
  {Z | Function.Injective a.2.2 ∧ (fun j => Z (a.2.2 j)) ∈ goF μ E (σs a.1) a.2.1.val}

/-- Some `r b` pairwise disjoint tuples of the indices, all in the events of the sequence `σs`. -/
def goBad {α : Type*} [MeasurableSpace α] {N m₀ r : ℕ} (μ : Measure α) {Ty : Type*} (E : Ty → (n : ℕ) → Set (Fin (n + 1) → α))
    (σs : Fin r → Ty) (b : ℕ) : Set (Fin N → α) :=
  {Z | ∃ s : Finset (Fin r × GoTup N m₀), s.card = b ∧ (s : Set (Fin r × GoTup N m₀)).PairwiseDisjoint (fun a => goSupp a.2) ∧
    ∀ a ∈ s, Z ∈ goW μ E σs a}

lemma go_W_meas {α : Type*} [MeasurableSpace α] {N m₀ r : ℕ} (μ : Measure α) [IsProbabilityMeasure μ] {Ty : Type*}
    (E : Ty → (n : ℕ) → Set (Fin (n + 1) → α)) (σs : Fin r → Ty) (a : Fin r × GoTup N m₀) :
    MeasurableSet (goW μ E σs a) := by
  by_cases hinj : Function.Injective a.2.2
  · have hset : goW μ E σs a = (fun Z : Fin N → α => fun j => Z (a.2.2 j)) ⁻¹' goF μ E (σs a.1) a.2.1.val := by
      ext Z
      simp [goW, hinj]
    have hmeas : Measurable (fun Z : Fin N → α => fun j => Z (a.2.2 j)) :=
      measurable_pi_iff.mpr (fun j => measurable_pi_apply _)
    rw [hset]
    exact hmeas (measurableSet_toMeasurable _ _)
  · have hset : goW μ E σs a = ∅ := by
      ext Z
      simp [goW, hinj]
    rw [hset]
    exact MeasurableSet.empty

lemma go_W_dep {α : Type*} [MeasurableSpace α] {N m₀ r : ℕ} (μ : Measure α) {Ty : Type*}
    (E : Ty → (n : ℕ) → Set (Fin (n + 1) → α)) (σs : Fin r → Ty) (a : Fin r × GoTup N m₀) (Z Z' : Fin N → α)
    (h : ∀ i ∈ goSupp a.2, Z i = Z' i) : Z ∈ goW μ E σs a ↔ Z' ∈ goW μ E σs a := by
  have hf : (fun j => Z (a.2.2 j)) = (fun j => Z' (a.2.2 j)) :=
    funext fun j => h _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
  simp only [goW, Set.mem_setOf_eq, hf]

lemma go_W_measure {α : Type*} [MeasurableSpace α] {N m₀ r : ℕ} (μ : Measure α) [IsProbabilityMeasure μ] {Ty : Type*}
    (E : Ty → (n : ℕ) → Set (Fin (n + 1) → α)) (σs : Fin r → Ty) (a : Fin r × GoTup N m₀) :
    Measure.pi (fun _ : Fin N => μ) (goW μ E σs a) ≤ Measure.pi (fun _ : Fin (a.2.1.val + 1) => μ) (E (σs a.1) a.2.1.val) := by
  by_cases hinj : Function.Injective a.2.2
  · have hset : goW μ E σs a = (fun Z : Fin N → α => fun j => Z (a.2.2 j)) ⁻¹' goF μ E (σs a.1) a.2.1.val := by
      ext Z
      simp [goW, hinj]
    rw [hset]
    unfold goF
    rw [go_marginal μ a.2.2 hinj _ (measurableSet_toMeasurable _ _), measure_toMeasurable]
  · have hset : goW μ E σs a = ∅ := by
      ext Z
      simp [goW, hinj]
    rw [hset, measure_empty]
    exact zero_le

lemma go_pow_fact (y : ℝ) (hy : 0 ≤ y) (k : ℕ) (hk : 1 ≤ k) :
    y ^ k / (k.factorial : ℝ) ≤ (Real.exp 1 * y / k) ^ k := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hf : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
  have h1 : (k : ℝ) ^ k / (k.factorial : ℝ) ≤ (Real.exp 1) ^ k := by
    calc (k : ℝ) ^ k / (k.factorial : ℝ) ≤ Real.exp k := Real.pow_div_factorial_le_exp (k : ℝ) (Nat.cast_nonneg k) k
      _ = (Real.exp 1) ^ k := by rw [← Real.exp_natCast_mul, mul_one]
  rw [div_le_iff₀ hf] at h1
  rw [div_pow, mul_pow, div_le_iff₀ hf]
  have hmono := mul_le_mul_of_nonneg_left h1 (pow_nonneg hy k)
  rw [div_mul_eq_mul_div, le_div_iff₀ (pow_pos hk0 k)]
  nlinarith [hmono]

lemma go_supp_card {N m₀ : ℕ} (x : GoTup N m₀) : (goSupp x).card ≤ m₀ := by
  unfold goSupp
  calc (Finset.univ.image x.2).card ≤ (Finset.univ : Finset (Fin (x.1.val + 1))).card := Finset.card_image_le
    _ = x.1.val + 1 := by simp
    _ ≤ m₀ := x.1.isLt

lemma go_const_sum {T : Type*} [Fintype T] (c : ℝ) : ∑ _t : T, c = (Fintype.card T : ℝ) * c := by
  simp

lemma go_sum {α : Type*} [MeasurableSpace α] {N m₀ r : ℕ} (μ : Measure α) [IsProbabilityMeasure μ] {Ty : Type*} [Fintype Ty]
    (E : Ty → (n : ℕ) → Set (Fin (n + 1) → α)) (M : ℝ) (hM : ∀ σ : Ty, ∑ n ∈ Finset.range m₀, (N : ℝ) ^ (n + 1) *
      (Measure.pi (fun _ : Fin (n + 1) => μ) (E σ n)).toReal ≤ M) (σs : Fin r → Ty) :
    ∑ a : Fin r × GoTup N m₀, (Measure.pi (fun _ : Fin N => μ) (goW μ E σs a)).toReal ≤ r * M := by
  have hle : ∀ a : Fin r × GoTup N m₀, (Measure.pi (fun _ : Fin N => μ) (goW μ E σs a)).toReal ≤
      (Measure.pi (fun _ : Fin (a.2.1.val + 1) => μ) (E (σs a.1) a.2.1.val)).toReal := fun a =>
    ENNReal.toReal_mono (measure_ne_top _ _) (go_W_measure μ E σs a)
  calc ∑ a : Fin r × GoTup N m₀, (Measure.pi (fun _ : Fin N => μ) (goW μ E σs a)).toReal
      ≤ ∑ a : Fin r × GoTup N m₀, (Measure.pi (fun _ : Fin (a.2.1.val + 1) => μ) (E (σs a.1) a.2.1.val)).toReal :=
        Finset.sum_le_sum fun a _ => hle a
    _ = ∑ i : Fin r, ∑ n : Fin m₀, (N : ℝ) ^ (n.val + 1) *
          (Measure.pi (fun _ : Fin (n.val + 1) => μ) (E (σs i) n.val)).toReal := by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Fintype.sum_sigma]
        refine Finset.sum_congr rfl fun n _ => ?_
        dsimp only
        show ∑ _y : (Fin (n.val + 1) → Fin N), (Measure.pi (fun _ : Fin (n.val + 1) => μ) (E (σs i) n.val)).toReal =
          (N : ℝ) ^ (n.val + 1) * (Measure.pi (fun _ : Fin (n.val + 1) => μ) (E (σs i) n.val)).toReal
        rw [go_const_sum, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Nat.cast_pow]
    _ ≤ ∑ i : Fin r, M := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [Fin.sum_univ_eq_sum_range (fun n => (N : ℝ) ^ (n + 1) *
          (Measure.pi (fun _ : Fin (n + 1) => μ) (E (σs i) n)).toReal) m₀]
        exact hM (σs i)
    _ = r * M := by simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

lemma go_no_family {α : Type*} [MeasurableSpace α] {N m₀ r : ℕ} (μ : Measure α) {Ty : Type*}
    (E : Ty → (n : ℕ) → Set (Fin (n + 1) → α)) (b : ℕ) (Z : Fin N → α)
    (hZ : ∀ σs : Fin r → Ty, Z ∉ goBad (N := N) (m₀ := m₀) μ E σs (r * b)) :
    ∀ F : Finset (Ty × Finset (GoTup N m₀)), (∀ p ∈ F, GoBatch E b Z p.1 p.2) →
      (∀ p ∈ F, ∀ q ∈ F, p ≠ q → ∀ x ∈ p.2, ∀ y ∈ q.2, Disjoint (goSupp x) (goSupp y)) → F.card < r := by
  classical
  intro F hF hdis
  by_contra hlt
  push_neg at hlt
  obtain ⟨F', hsub, hcard⟩ := Finset.exists_subset_card_eq hlt
  let e0 : F' ≃ Fin r := Fintype.equivFinOfCardEq (by simp [hcard])
  let P : Fin r → Ty × Finset (GoTup N m₀) := fun i => (e0.symm i).1
  have hP : ∀ i, P i ∈ F := fun i => hsub (e0.symm i).2
  have hPinj : Function.Injective P := fun i j h => e0.symm.injective (Subtype.ext h)
  let s : Finset (Fin r × GoTup N m₀) := Finset.univ.biUnion (fun i => (P i).2.image (fun x => (i, x)))
  apply hZ (fun i => (P i).1)
  refine ⟨s, ?_, ?_, ?_⟩
  · have hdisj : ∀ i ∈ (Finset.univ : Finset (Fin r)), ∀ j ∈ (Finset.univ : Finset (Fin r)), i ≠ j →
        Disjoint ((P i).2.image (fun x => (i, x))) ((P j).2.image (fun x => (j, x))) := by
      intro i _ j _ hij
      refine Finset.disjoint_left.2 fun a ha hb => ?_
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.1 ha
      obtain ⟨y, _, hy⟩ := Finset.mem_image.1 hb
      exact hij (congrArg Prod.fst hy).symm
    rw [Finset.card_biUnion hdisj]
    have hc : ∀ i : Fin r, ((P i).2.image (fun x => (i, x))).card = b := fun i => by
      rw [Finset.card_image_of_injective _ (fun x y h => (Prod.ext_iff.mp h).2), (hF _ (hP i)).1]
    simp [hc, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
  · intro a ha a' ha' hne
    simp only [s, Finset.coe_biUnion, Set.mem_iUnion, Finset.mem_coe] at ha ha'
    obtain ⟨i, _, hi⟩ := ha
    obtain ⟨j, _, hj⟩ := ha'
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hi)
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hj)
    show Disjoint (goSupp x) (goSupp y)
    by_cases hij : i = j
    · subst hij
      have hxy : x ≠ y := fun h => hne (by rw [h])
      exact (hF _ (hP i)).2.2 x hx y hy hxy
    · exact hdis (P i) (hP i) (P j) (hP j) (fun h => hij (hPinj h)) x hx y hy
  · intro a ha
    simp only [s, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image] at ha
    obtain ⟨i, x, hx, rfl⟩ := ha
    obtain ⟨hinj, hmem⟩ := (hF _ (hP i)).2.1 x hx
    exact ⟨hinj, subset_toMeasurable _ _ hmem⟩

/-- A maximal family of pairwise disjoint batches yields the omitted set `O`. -/
lemma go_det {α : Type*} [MeasurableSpace α] {N m₀ r : ℕ} (μ : Measure α) {Ty : Type*} [Fintype Ty]
    (E : Ty → (n : ℕ) → Set (Fin (n + 1) → α)) (b : ℕ) (hb : 1 ≤ b) (hm₀ : 1 ≤ m₀) (hr : 1 ≤ r) (Z : Fin N → α)
    (hZ : ∀ σs : Fin r → Ty, Z ∉ goBad (N := N) (m₀ := m₀) μ E σs (r * b)) :
    ∃ O : Finset (Fin N), O.card < r * b * m₀ ∧ ∀ σ : Ty, ∀ B : Finset (GoTup N m₀), GoBatch E b Z σ B → ∃ x ∈ B, ∃ j, x.2 j ∈ O := by
  classical
  let PF : Finset (Finset (Ty × Finset (GoTup N m₀))) := Finset.univ.filter fun F =>
    (∀ p ∈ F, GoBatch E b Z p.1 p.2) ∧
      (∀ p ∈ F, ∀ q ∈ F, p ≠ q → ∀ x ∈ p.2, ∀ y ∈ q.2, Disjoint (goSupp x) (goSupp y))
  obtain ⟨F0, hF0mem, hmax⟩ := Finset.exists_max_image PF Finset.card ⟨∅, by simp [PF]⟩
  obtain ⟨hF0b, hF0d⟩ := (Finset.mem_filter.1 hF0mem).2
  have hlt : F0.card < r := go_no_family (m₀ := m₀) μ E b Z hZ F0 hF0b hF0d
  let O : Finset (Fin N) := F0.biUnion (fun p => p.2.biUnion goSupp)
  have hbm : 0 < b * m₀ := Nat.mul_pos hb hm₀
  have hOcard : O.card < r * b * m₀ := by
    have h1 : O.card ≤ ∑ p ∈ F0, (p.2.biUnion goSupp).card := Finset.card_biUnion_le
    have h2 : ∀ p ∈ F0, (p.2.biUnion goSupp).card ≤ b * m₀ := by
      intro p hp
      have h3 : (p.2.biUnion goSupp).card ≤ ∑ x ∈ p.2, (goSupp x).card := Finset.card_biUnion_le
      have h4 : ∑ x ∈ p.2, (goSupp x).card ≤ ∑ _x ∈ p.2, m₀ :=
        Finset.sum_le_sum fun x _ => go_supp_card x
      have h5 : ∑ _x ∈ p.2, m₀ = b * m₀ := by
        rw [Finset.sum_const, smul_eq_mul, (hF0b p hp).1]
      omega
    have h6 : ∑ p ∈ F0, (p.2.biUnion goSupp).card ≤ ∑ _p ∈ F0, b * m₀ := Finset.sum_le_sum h2
    have h7 : ∑ _p ∈ F0, b * m₀ = F0.card * (b * m₀) := by rw [Finset.sum_const, smul_eq_mul]
    have h8 : F0.card * (b * m₀) < r * (b * m₀) := Nat.mul_lt_mul_of_pos_right hlt hbm
    calc O.card ≤ _ := h1
      _ ≤ _ := h6
      _ = F0.card * (b * m₀) := h7
      _ < r * (b * m₀) := h8
      _ = r * b * m₀ := by ring
  refine ⟨O, hOcard, ?_⟩
  intro σ B hB
  by_contra hno
  push_neg at hno
  have hO : ∀ q ∈ F0, ∀ y ∈ q.2, goSupp y ⊆ O := fun q hq y hy a ha =>
    Finset.mem_biUnion.2 ⟨q, hq, Finset.mem_biUnion.2 ⟨y, hy, ha⟩⟩
  have hdisO : ∀ x ∈ B, Disjoint (goSupp x) O := fun x hx => Finset.disjoint_left.2 fun a ha haO => by
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.1 ha
    exact hno x hx j haO
  have hnot : (σ, B) ∉ F0 := by
    intro hmem
    have hne : B.Nonempty := by
      rw [← Finset.card_pos, hB.1]
      exact hb
    obtain ⟨x, hx⟩ := hne
    apply hno x hx 0
    exact Finset.mem_biUnion.2 ⟨(σ, B), hmem, Finset.mem_biUnion.2 ⟨x, hx, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩⟩
  have hmemP : insert (σ, B) F0 ∈ PF := by
    simp only [PF, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun p hp => ?_, fun p hp q hq hpq x hx y hy => ?_⟩
    · rcases Finset.mem_insert.1 hp with rfl | hp
      · exact hB
      · exact hF0b p hp
    · rcases Finset.mem_insert.1 hp with rfl | hp <;> rcases Finset.mem_insert.1 hq with rfl | hq
      · exact absurd rfl hpq
      · exact (hdisO x hx).mono_right (hO q hq y hy)
      · exact ((hdisO y hy).mono_right (hO p hp x hx)).symm
      · exact hF0d p hp q hq hpq x hx y hy
  have := hmax _ hmemP
  rw [Finset.card_insert_of_notMem hnot] at this
  omega

/-- **The omission lemma.**  The bad sets of the sequences of batch types have small probability, and outside them
the batches are blocked by a set of fewer than `r b m₀` labels. -/
theorem group_omit_proof {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    {Ty : Type*} [Fintype Ty] {N m₀ : ℕ} (hm₀ : 1 ≤ m₀) (E : Ty → (n : ℕ) → Set (Fin (n + 1) → α))
    (M : ℝ) (hM0 : 0 ≤ M)
    (hM : ∀ σ : Ty, ∑ n ∈ Finset.range m₀, (N : ℝ) ^ (n + 1) * (Measure.pi (fun _ : Fin (n + 1) => μ) (E σ n)).toReal ≤ M)
    (b r : ℕ) (hb : 1 ≤ b) (hr : 1 ≤ r) :
    ∃ G : Set (Fin N → α), MeasurableSet G ∧
      Measure.pi (fun _ : Fin N => μ) Gᶜ ≤ ENNReal.ofReal ((Fintype.card Ty : ℝ) ^ r * (Real.exp 1 * M / b) ^ (r * b)) ∧
      ∀ Z ∈ G, ∃ O : Finset (Fin N), O.card < r * b * m₀ ∧
        ∀ σ : Ty, ∀ B : Finset (GoTup N m₀), GoBatch E b Z σ B → ∃ x ∈ B, ∃ j, x.2 j ∈ O := by
  classical
  -- measurability of the bad sets
  have hbad_meas : ∀ σs : Fin r → Ty, MeasurableSet (goBad (N := N) (m₀ := m₀) μ E σs (r * b)) := by
    intro σs
    have heq : goBad (N := N) (m₀ := m₀) μ E σs (r * b) = ⋃ s ∈ (Finset.univ.filter fun s : Finset (Fin r × GoTup N m₀) =>
        s.card = r * b ∧ (s : Set (Fin r × GoTup N m₀)).PairwiseDisjoint (fun a => goSupp a.2)),
        ⋂ a ∈ s, goW μ E σs a := by
      ext Z
      simp only [goBad, Set.mem_setOf_eq, Set.mem_iUnion, Set.mem_iInter, Finset.mem_filter, Finset.mem_univ,
        true_and, exists_prop, and_assoc]
    rw [heq]
    exact Finset.measurableSet_biUnion _ fun s _ => Finset.measurableSet_biInter _ fun a _ => go_W_meas μ E σs a
  refine ⟨(⋃ σs : Fin r → Ty, goBad (N := N) (m₀ := m₀) μ E σs (r * b))ᶜ, (MeasurableSet.iUnion hbad_meas).compl, ?_, ?_⟩
  · rw [compl_compl]
    refine (measure_iUnion_fintype_le _ _).trans ?_
    -- each bad set has probability at most `(e M / b)^{r b}`
    have hper : ∀ σs : Fin r → Ty, Measure.pi (fun _ : Fin N => μ) (goBad (N := N) (m₀ := m₀) μ E σs (r * b)) ≤
        ENNReal.ofReal ((Real.exp 1 * M / b) ^ (r * b)) := by
      intro σs
      refine le_trans (disjoint_witness_tail_proof (μ := μ) (N := N) (fun a => goSupp a.2) (goW μ E σs)
        (fun a => go_W_meas μ E σs a) (fun a Z Z' h => go_W_dep μ E σs a Z Z' h) (r * b)) ?_
      apply ENNReal.ofReal_le_ofReal
      set S := ∑ a : Fin r × GoTup N m₀, (Measure.pi (fun _ : Fin N => μ) (goW μ E σs a)).toReal with hS
      have hS0 : 0 ≤ S := Finset.sum_nonneg fun a _ => ENNReal.toReal_nonneg
      have hSM : S ≤ r * M := go_sum μ E M (m₀ := m₀) hM σs
      have hk : 1 ≤ r * b := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega))
      have h1 : S ^ (r * b) / ((r * b).factorial : ℝ) ≤ (r * M) ^ (r * b) / ((r * b).factorial : ℝ) := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        exact pow_le_pow_left₀ hS0 hSM _
      have h2 := go_pow_fact ((r : ℝ) * M) (by positivity) (r * b) hk
      refine h1.trans (le_trans h2 (le_of_eq ?_))
      have hr0 : (r : ℝ) ≠ 0 := by exact_mod_cast (by omega : r ≠ 0)
      have hb0 : (b : ℝ) ≠ 0 := by exact_mod_cast (by omega : b ≠ 0)
      have key : Real.exp 1 * ((r : ℝ) * M) / ((r : ℝ) * (b : ℝ)) = Real.exp 1 * M / (b : ℝ) := by
        rw [show Real.exp 1 * ((r : ℝ) * M) = (r : ℝ) * (Real.exp 1 * M) by ring, mul_div_mul_left _ _ hr0]
      congr 1
      push_cast
      exact key
    calc ∑ σs : Fin r → Ty, Measure.pi (fun _ : Fin N => μ) (goBad (N := N) (m₀ := m₀) μ E σs (r * b))
        ≤ ∑ _σs : Fin r → Ty, ENNReal.ofReal ((Real.exp 1 * M / b) ^ (r * b)) := Finset.sum_le_sum fun σs _ => hper σs
      _ = ENNReal.ofReal ((Fintype.card Ty : ℝ) ^ r * (Real.exp 1 * M / b) ^ (r * b)) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow,
          ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  · intro Z hZ
    have hZ' : ∀ σs : Fin r → Ty, Z ∉ goBad (N := N) (m₀ := m₀) μ E σs (r * b) := fun σs hm =>
      hZ (Set.mem_iUnion.2 ⟨σs, hm⟩)
    exact go_det μ E b hb hm₀ hr Z hZ'

end ChaosF.Proofs
