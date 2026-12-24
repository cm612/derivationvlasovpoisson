module

public import ChaosF.Section3.Proofs.ForestChain

/-! # Finite counting of disjoint forests (`fc_count`) -/

@[expose] public section

open MeasureTheory Set Finset Classical
open scoped ENNReal

namespace ChaosF.Proofs

variable {α W : Type*} [MeasurableSpace α] [MeasurableSpace W]

/-- A tree of at most `m₀` labels: its size `s + 1` with `s < m₀`, and its labelling. -/
abbrev FcTup (N m₀ : ℕ) := Σ s : Fin m₀, Fin (s.1 + 1) → Fin N

/-- The label at position `a` of tree `i`, clamped to the size of the tree. -/
def fcPtr {N m₀ n : ℕ} (τ : Fin n → FcTup N m₀) (i : Fin n) (a : Fin m₀) : Fin N :=
  (τ i).2 ⟨min a.1 (τ i).1.1, Nat.lt_succ_of_le (min_le_right _ _)⟩

/-- Parent pointers: a constant `w a`, a root `x j`, or a label `(i', a)` of an earlier tree. -/
abbrev FcPtr (A r n m₀ : ℕ) := Fin A ⊕ Fin r ⊕ (Fin n × Fin m₀)

/-- The velocity read off by one pointer. -/
def fcVal {N m₀ n A r : ℕ} {W α : Type*} (w : Fin A → W) (vel : α → W) (x : Fin r → Fin N)
    (τ : Fin n → FcTup N m₀) (q : FcPtr A r n m₀) (Z : Fin N → α) : W :=
  match q with
  | Sum.inl a => w a
  | Sum.inr (Sum.inl j) => vel (Z (x j))
  | Sum.inr (Sum.inr p) => vel (Z (fcPtr τ p.1 p.2))

/-- The index is admissible: injective roots and tuples, disjoint supports, pointers to
trees of at most the size, and an acyclic order (some injective rank drops along pointers). -/
def FcValid {N m₀ n A r : ℕ} (x : Fin r → Fin N) (τ : Fin n → FcTup N m₀)
    (f : Fin n → FcPtr A r n m₀) : Prop :=
  Function.Injective x ∧ (∀ i, Function.Injective (τ i).2) ∧
  (∀ i j, i ≠ j → Disjoint (Set.range (τ i).2) (Set.range (τ j).2)) ∧
  (∀ i, Disjoint (Set.range x) (Set.range (τ i).2)) ∧
  (∀ i i' a, f i = Sum.inr (Sum.inr (i', a)) → a.1 ≤ (τ i').1.1) ∧
  ∃ rk : Fin n → ℕ, Function.Injective rk ∧
    ∀ i i' a, f i = Sum.inr (Sum.inr (i', a)) → rk i' < rk i

/-- The event of an index: admissible, and each tree `Z ∘ τ i` has its visit with the velocity
of its pointer. -/
def fcEv {N m₀ n A r : ℕ} {W α : Type*} (E : ∀ s : ℕ, Set (W × (Fin (s + 1) → α)))
    (w : Fin A → W) (vel : α → W) (x : Fin r → Fin N) (τ : Fin n → FcTup N m₀)
    (f : Fin n → FcPtr A r n m₀) : Set (Fin N → α) :=
  {Z | FcValid x τ f ∧ ∀ i, (fcVal w vel x τ (f i) Z, fun b => Z ((τ i).2 b)) ∈ E (τ i).1.1}

/-- The tree `i` as a set of pairs (configuration, labelling). -/
def fcTree {N m₀ n A r : ℕ} {W α : Type*} (E : ∀ s : ℕ, Set (W × (Fin (s + 1) → α)))
    (w : Fin A → W) (vel : α → W) (x : Fin r → Fin N) (τ : Fin n → FcTup N m₀)
    (f : Fin n → FcPtr A r n m₀) (i : Fin n) :
    Set ((Fin N → α) × (Fin ((τ i).1.1 + 1) → α)) :=
  {q | (fcVal w vel x τ (f i) q.1, q.2) ∈ E (τ i).1.1}

lemma fcPtr_mem {N m₀ n : ℕ} (τ : Fin n → FcTup N m₀) (i : Fin n) (a : Fin m₀) :
    fcPtr τ i a ∈ Set.range (τ i).2 :=
  ⟨_, rfl⟩

lemma fcPtr_eq_of {N m₀ n : ℕ} (τ : Fin n → FcTup N m₀) (i : Fin n) (a : Fin m₀)
    (b : Fin ((τ i).1.1 + 1)) (hb : b.1 = a.1) : fcPtr τ i a = (τ i).2 b := by
  unfold fcPtr
  refine congrArg (τ i).2 (Fin.ext ?_)
  have := b.2
  show min a.1 (τ i).1.1 = b.1
  omega

lemma fcVal_meas {N m₀ n A r : ℕ} (w : Fin A → W)
    (vel : α → W) (hvel : Measurable vel) (x : Fin r → Fin N) (τ : Fin n → FcTup N m₀)
    (q : FcPtr A r n m₀) : Measurable fun Z : Fin N → α => fcVal w vel x τ q Z := by
  cases q with
  | inl a => exact measurable_const
  | inr q =>
    cases q with
    | inl j => exact hvel.comp (measurable_pi_apply _)
    | inr p => exact hvel.comp (measurable_pi_apply _)

lemma fcEv_meas {N m₀ n A r : ℕ} (E : ∀ s : ℕ, Set (W × (Fin (s + 1) → α)))
    (hE : ∀ s, MeasurableSet (E s)) (w : Fin A → W) (vel : α → W) (hvel : Measurable vel)
    (x : Fin r → Fin N) (τ : Fin n → FcTup N m₀) (f : Fin n → FcPtr A r n m₀) :
    MeasurableSet (fcEv E w vel x τ f) := by
  have hT : ∀ i, MeasurableSet (fcTree E w vel x τ f i) := fun i =>
    (hE _).preimage ((((fcVal_meas w vel hvel x τ (f i)).comp measurable_fst)).prodMk measurable_snd)
  have hset : {Z : Fin N → α | ∀ i, (fcVal w vel x τ (f i) Z, fun b => Z ((τ i).2 b)) ∈ E (τ i).1.1} =
      ⋂ i, (fun Z : Fin N → α => (Z, fun b => Z ((τ i).2 b))) ⁻¹' fcTree E w vel x τ f i := by
    ext Z; simp [fcTree]
  have hM : MeasurableSet {Z : Fin N → α | ∀ i, (fcVal w vel x τ (f i) Z, fun b => Z ((τ i).2 b)) ∈ E (τ i).1.1} := by
    rw [hset]
    exact MeasurableSet.iInter fun i => (hT i).preimage
      ((measurable_id).prodMk (measurable_pi_iff.mpr fun b => measurable_pi_apply ((τ i).2 b)))
  by_cases hv : FcValid x τ f
  · have : fcEv E w vel x τ f = {Z : Fin N → α | ∀ i, (fcVal w vel x τ (f i) Z, fun b => Z ((τ i).2 b)) ∈ E (τ i).1.1} := by
      ext Z; simp [fcEv, hv]
    rw [this]; exact hM
  · have : fcEv E w vel x τ f = ∅ := by
      ext Z; simp [fcEv, hv]
    rw [this]; exact MeasurableSet.empty

lemma fcTree_meas {N m₀ n A r : ℕ} (E : ∀ s : ℕ, Set (W × (Fin (s + 1) → α)))
    (hE : ∀ s, MeasurableSet (E s)) (w : Fin A → W) (vel : α → W) (hvel : Measurable vel)
    (x : Fin r → Fin N) (τ : Fin n → FcTup N m₀) (f : Fin n → FcPtr A r n m₀) (i : Fin n) :
    MeasurableSet (fcTree E w vel x τ f i) :=
  (hE _).preimage (((fcVal_meas w vel hvel x τ (f i)).comp measurable_fst).prodMk measurable_snd)

lemma fc_bound {N m₀ n A r : ℕ} (μ : Measure α) [IsProbabilityMeasure μ]
    (E : ∀ s : ℕ, Set (W × (Fin (s + 1) → α))) (hE : ∀ s, MeasurableSet (E s))
    (w : Fin A → W) (vel : α → W) (hvel : Measurable vel) (b : ℕ → ℝ≥0∞)
    (hb : ∀ s < m₀, ∀ v : W, Measure.pi (fun _ : Fin (s + 1) => μ) {y | (v, y) ∈ E s} ≤ b s)
    (x : Fin r → Fin N) (τ : Fin n → FcTup N m₀) (f : Fin n → FcPtr A r n m₀) :
    Measure.pi (fun _ : Fin N => μ) (fcEv E w vel x τ f) ≤ ∏ i, b (τ i).1.1 := by
  by_cases hv : FcValid x τ f
  · have hset : fcEv E w vel x τ f = {Z : Fin N → α |
        ∀ i, (Z, fun b => Z ((τ i).2 b)) ∈ fcTree E w vel x τ f i} := by
      ext Z
      exact ⟨fun h i => h.2 i, fun h => ⟨hv, fun i => h i⟩⟩
    obtain ⟨hxinj, htinj, hτdisj, hxdisj, hptr, rk, hrkI, hrkf⟩ := hv
    have hdep : ∀ i, ∀ Z Z' : Fin N → α,
        (∀ a, (∀ j, rk i ≤ rk j → a ∉ Set.range (τ j).2) → Z a = Z' a) →
        ∀ y, ((Z, y) ∈ fcTree E w vel x τ f i ↔ (Z', y) ∈ fcTree E w vel x τ f i) := by
      intro i Z Z' h y
      have key : fcVal w vel x τ (f i) Z = fcVal w vel x τ (f i) Z' := by
        cases hfi : f i with
        | inl a => rfl
        | inr q =>
          cases q with
          | inl j =>
            simp only [fcVal]
            congr 1
            exact h (x j) fun j' _ => Set.disjoint_left.mp (hxdisj j') (mem_range_self j)
          | inr p =>
            obtain ⟨i', a⟩ := p
            simp only [fcVal]
            congr 1
            refine h _ fun j' hj' => ?_
            have hne : i' ≠ j' := by
              intro heq
              subst heq
              have := hrkf i i' a hfi
              have := hj'
              omega
            exact Set.disjoint_left.mp (hτdisj i' j' hne) (fcPtr_mem τ i' a)
      simp only [fcTree, Set.mem_setOf_eq, key]
    rw [hset]
    exact fc_chain μ (fun i => (τ i).1.1 + 1) (fun i => (τ i).2) (fun i => htinj i)
      (fun i j hij => hτdisj i j hij) rk hrkI (fcTree E w vel x τ f)
      (fun i => fcTree_meas E hE w vel hvel x τ f i) hdep (fun i => b (τ i).1.1)
      (fun i Z => hb (τ i).1.1 (τ i).1.isLt (fcVal w vel x τ (f i) Z))
  · have : fcEv E w vel x τ f = ∅ := by
      ext Z; simp [fcEv, hv]
    rw [this, measure_empty]
    exact zero_le

/-- Relabelling of the pointers along a permutation of the trees. -/
def fcRelabel {A r n m₀ : ℕ} (π : Equiv.Perm (Fin n)) : FcPtr A r n m₀ → FcPtr A r n m₀
  | Sum.inl a => Sum.inl a
  | Sum.inr (Sum.inl j) => Sum.inr (Sum.inl j)
  | Sum.inr (Sum.inr (k, a)) => Sum.inr (Sum.inr (π.symm k, a))

lemma fcPtr_relabel {N m₀ n : ℕ} (τ : Fin n → FcTup N m₀) (π : Equiv.Perm (Fin n))
    (i : Fin n) (a : Fin m₀) : fcPtr (fun j => τ (π j)) i a = fcPtr τ (π i) a := rfl

lemma fcVal_relabel {N m₀ n A r : ℕ} (w : Fin A → W) (vel : α → W) (x : Fin r → Fin N)
    (τ : Fin n → FcTup N m₀) (π : Equiv.Perm (Fin n)) (q : FcPtr A r n m₀) (Z : Fin N → α) :
    fcVal w vel x (fun j => τ (π j)) (fcRelabel π q) Z = fcVal w vel x τ q Z := by
  cases q with
  | inl a => rfl
  | inr q =>
    cases q with
    | inl j => rfl
    | inr p =>
      obtain ⟨k, a⟩ := p
      simp only [fcRelabel, fcVal, fcPtr_relabel, Equiv.apply_symm_apply]

lemma fc_sum_tree {N m₀ : ℕ} (b : ℕ → ℝ≥0∞) (Q : ℝ≥0∞)
    (hQ : ∑ s ∈ range m₀, (N : ℝ≥0∞) ^ (s + 1) * b s ≤ Q) (n : ℕ) :
    ∑ τ : Fin n → FcTup N m₀, ∏ i, b (τ i).1.1 ≤ Q ^ n := by
  have h1 : ∑ τ : Fin n → FcTup N m₀, ∏ i, b (τ i).1.1 =
      ∏ _i : Fin n, ∑ σ : FcTup N m₀, b σ.1.1 := by
    rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  have h2 : ∑ σ : FcTup N m₀, b σ.1.1 ≤ Q := by
    rw [Fintype.sum_sigma]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_pow]
    rw [← Fin.sum_univ_eq_sum_range (fun s => (N : ℝ≥0∞) ^ (s + 1) * b s) m₀] at hQ
    exact le_trans (le_of_eq (Finset.sum_congr rfl fun s _ => by push_cast; ring)) hQ
  rw [h1]
  calc ∏ _i : Fin n, ∑ σ : FcTup N m₀, b σ.1.1 ≤ ∏ _i : Fin n, Q :=
        by gcongr with i
    _ = Q ^ n := by simp

lemma fc_sum {N m₀ n A r : ℕ} (b : ℕ → ℝ≥0∞) (Q : ℝ≥0∞)
    (hQ : ∑ s ∈ range m₀, (N : ℝ≥0∞) ^ (s + 1) * b s ≤ Q) :
    ∑ I : (Fin r → Fin N) × (Fin n → FcTup N m₀) × (Fin n → FcPtr A r n m₀),
      ∏ i, b (I.2.1 i).1.1 ≤ (N : ℝ≥0∞) ^ r * ((A + r + n * m₀ : ℕ) : ℝ≥0∞) ^ n * Q ^ n := by
  have hf : ∀ τ : Fin n → FcTup N m₀, ∑ f : Fin n → FcPtr A r n m₀, ∏ i, b (τ i).1.1 =
      ((A + r + n * m₀ : ℕ) : ℝ≥0∞) ^ n * ∏ i, b (τ i).1.1 := by
    intro τ
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    congr 1
    simp only [Fintype.card_fun, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Nat.cast_pow]
    rw [Nat.add_assoc]
  calc ∑ I : (Fin r → Fin N) × (Fin n → FcTup N m₀) × (Fin n → FcPtr A r n m₀),
        ∏ i, b (I.2.1 i).1.1
      = ∑ _x : Fin r → Fin N, ∑ τ : Fin n → FcTup N m₀, ∑ _f : Fin n → FcPtr A r n m₀,
          ∏ i, b (τ i).1.1 := by
        simp only [Fintype.sum_prod_type]
    _ = ∑ _x : Fin r → Fin N, ∑ τ : Fin n → FcTup N m₀,
          ((A + r + n * m₀ : ℕ) : ℝ≥0∞) ^ n * ∏ i, b (τ i).1.1 := by
        simp only [hf]
    _ = (N : ℝ≥0∞) ^ r * ((A + r + n * m₀ : ℕ) : ℝ≥0∞) ^ n *
          ∑ τ : Fin n → FcTup N m₀, ∏ i, b (τ i).1.1 := by
        simp only [← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
          Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow]
        ring
    _ ≤ (N : ℝ≥0∞) ^ r * ((A + r + n * m₀ : ℕ) : ℝ≥0∞) ^ n * Q ^ n :=
        by gcongr; exact fc_sum_tree b Q hQ n

/-- A configuration in `X` lies in at least `n!` of the events (one for each relabelling). -/
lemma fc_mult {N m₀ n A r : ℕ} (w : Fin A → W) (vel : α → W)
    (E : ∀ s : ℕ, Set (W × (Fin (s + 1) → α))) (Z : Fin N → α)
    (R : Finset (Fin N)) (hR : R.card = r) (T : Fin n → Finset (Fin N))
    (hRT : ∀ i, Disjoint R (T i)) (hTT : ∀ i j, i ≠ j → Disjoint (T i) (T j))
    (hT : ∀ i, ∃ s < m₀, ∃ t : Fin (s + 1) → Fin N, Function.Injective t ∧
      Set.range t = ↑(T i) ∧ ∃ v : W, (v, fun a => Z (t a)) ∈ E s ∧
        ((∃ a, v = w a) ∨ (∃ j ∈ R, v = vel (Z j)) ∨ ∃ i' < i, ∃ j ∈ T i', v = vel (Z j))) :
    (n.factorial : ℝ≥0∞) ≤ ∑ I : (Fin r → Fin N) × (Fin n → FcTup N m₀) × (Fin n → FcPtr A r n m₀),
      (fcEv E w vel I.1 I.2.1 I.2.2).indicator 1 Z := by
  classical
  choose s hs t ht hrg v hvE hcond using hT
  set τ : Fin n → FcTup N m₀ := fun i => ⟨⟨s i, hs i⟩, t i⟩ with hτ
  set x : Fin r → Fin N := ⇑(R.orderEmbOfFin hR) with hx
  have hxr : Set.range x = ↑R := Finset.range_orderEmbOfFin R hR
  have hxinj : Function.Injective x := (R.orderEmbOfFin hR).injective
  have hptr : ∀ i, ∃ q : FcPtr A r n m₀, fcVal w vel x τ q Z = v i ∧
      ∀ i' a, q = Sum.inr (Sum.inr (i', a)) → a.1 ≤ (τ i').1.1 ∧ (i' : ℕ) < i := by
    intro i
    rcases hcond i with ⟨a, ha⟩ | ⟨j, hj, hvj⟩ | ⟨i', hi', j, hj, hvj⟩
    · refine ⟨Sum.inl a, by simp [fcVal, ha], fun i' a' h => ?_⟩
      cases h
    · obtain ⟨j', hj'⟩ : j ∈ Set.range x := by rw [hxr]; exact hj
      refine ⟨Sum.inr (Sum.inl j'), ?_, fun i' a' h => ?_⟩
      · show vel (Z (x j')) = v i
        rw [hj', hvj]
      · cases h
    · obtain ⟨b, hb⟩ : j ∈ Set.range (t i') := by rw [hrg i']; exact hj
      have hbm : b.1 < m₀ := lt_of_le_of_lt (Nat.le_of_lt_succ b.2) (hs i')
      refine ⟨Sum.inr (Sum.inr (i', ⟨b.1, hbm⟩)), ?_, fun i'' a'' h => ?_⟩
      · show vel (Z (fcPtr τ i' ⟨b.1, hbm⟩)) = v i
        rw [fcPtr_eq_of τ i' ⟨b.1, hbm⟩ b rfl]
        show vel (Z (t i' b)) = v i
        rw [hb, hvj]
      · simp only [Sum.inr.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨Nat.le_of_lt_succ b.2, hi'⟩
  choose q hq hqv using hptr
  have hbase : ∀ π : Equiv.Perm (Fin n), Z ∈ fcEv E w vel x (fun j => τ (π j))
      (fun j => fcRelabel π (q (π j))) := by
    intro π
    refine ⟨⟨hxinj, fun j => ht (π j), fun j j' hjj' => ?_, fun j => ?_, fun j i' a h => ?_,
      ⟨fun j => ((π j : Fin n) : ℕ), fun j j' h => π.injective (Fin.ext h), fun j i' a h => ?_⟩⟩,
      fun j => ?_⟩
    · show Disjoint (Set.range (t (π j))) (Set.range (t (π j')))
      rw [hrg, hrg]
      exact Finset.disjoint_coe.mpr (hTT _ _ fun h => hjj' (π.injective h))
    · show Disjoint (Set.range x) (Set.range (t (π j)))
      rw [hxr, hrg]
      exact Finset.disjoint_coe.mpr (hRT _)
    · dsimp only at h
      rcases hqj : q (π j) with c | (c | ⟨k, a'⟩)
      · rw [hqj] at h; simp [fcRelabel] at h
      · rw [hqj] at h; simp [fcRelabel] at h
      · rw [hqj] at h
        simp only [fcRelabel, Sum.inr.injEq, Prod.mk.injEq] at h
        obtain ⟨hi', ha'⟩ := h
        subst hi' ha'
        show a'.1 ≤ (τ (π (π.symm k))).1.1
        rw [Equiv.apply_symm_apply]
        exact (hqv (π j) k a' hqj).1
    · dsimp only at h
      rcases hqj : q (π j) with c | (c | ⟨k, a'⟩)
      · rw [hqj] at h; simp [fcRelabel] at h
      · rw [hqj] at h; simp [fcRelabel] at h
      · rw [hqj] at h
        simp only [fcRelabel, Sum.inr.injEq, Prod.mk.injEq] at h
        obtain ⟨hi', ha'⟩ := h
        subst hi'
        show ((π (π.symm k) : Fin n) : ℕ) < ((π j : Fin n) : ℕ)
        rw [Equiv.apply_symm_apply]
        exact (hqv (π j) k a' hqj).2
    · show (fcVal w vel x (fun j => τ (π j)) (fcRelabel π (q (π j))) Z,
        fun b => Z (t (π j) b)) ∈ E (s (π j))
      rw [fcVal_relabel, hq (π j)]
      exact hvE (π j)
  set S := Finset.univ.filter fun I : (Fin r → Fin N) × (Fin n → FcTup N m₀) × (Fin n → FcPtr A r n m₀) =>
    Z ∈ fcEv E w vel I.1 I.2.1 I.2.2 with hS
  have hcard : Fintype.card (Equiv.Perm (Fin n)) ≤ S.card := by
    rw [← Finset.card_univ]
    refine Finset.card_le_card_of_injOn
      (fun π => (x, fun j => τ (π j), fun j => fcRelabel π (q (π j)))) (fun π _ => ?_) ?_
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbase π⟩
    · intro π _ π' _ h
      simp only [Prod.mk.injEq] at h
      apply Equiv.ext
      intro i
      by_contra hne
      have e1 : τ (π i) = τ (π' i) := congrFun h.2.1 i
      have hr : Set.range (t (π i)) = Set.range (t (π' i)) := congrArg (fun σ : FcTup N m₀ => Set.range σ.2) e1
      have hz1 : t (π i) 0 ∈ (T (π i) : Set (Fin N)) := by rw [← hrg]; exact ⟨0, rfl⟩
      have hz2 : t (π i) 0 ∈ (T (π' i) : Set (Fin N)) := by
        rw [← hrg, ← hr]; exact ⟨0, rfl⟩
      exact Finset.disjoint_left.mp (hTT _ _ hne) (Finset.mem_coe.mp hz1) (Finset.mem_coe.mp hz2)
  have hsum : ∑ I : (Fin r → Fin N) × (Fin n → FcTup N m₀) × (Fin n → FcPtr A r n m₀),
      (fcEv E w vel I.1 I.2.1 I.2.2).indicator 1 Z = (S.card : ℝ≥0∞) := by
    simp [Set.indicator_apply, Finset.sum_boole, hS]
  rw [hsum]
  have hc : n.factorial ≤ S.card := by
    have := hcard
    rwa [Fintype.card_perm, Fintype.card_fin] at this
  exact_mod_cast hc

/-- The counting bound (`forest_counts`, Section 3): `n!` times the outer measure of the
configurations carrying `n` disjoint forests is at most `N^r (A + r + n m₀)^n Q^n`. -/
theorem fc_count {α W : Type*} [MeasurableSpace α] [MeasurableSpace W] (μ : Measure α)
    [IsProbabilityMeasure μ] (N m₀ A r n : ℕ) (vel : α → W) (hvel : Measurable vel)
    (w : Fin A → W) (E : ∀ s : ℕ, Set (W × (Fin (s + 1) → α))) (hE : ∀ s, MeasurableSet (E s))
    (b : ℕ → ℝ≥0∞)
    (hb : ∀ s < m₀, ∀ v : W, Measure.pi (fun _ : Fin (s + 1) => μ) {y | (v, y) ∈ E s} ≤ b s)
    (Q : ℝ≥0∞) (hQ : ∑ s ∈ range m₀, (N : ℝ≥0∞) ^ (s + 1) * b s ≤ Q) :
    (n.factorial : ℝ≥0∞) * Measure.pi (fun _ : Fin N => μ)
      {Z | ∃ R : Finset (Fin N), R.card = r ∧ ∃ T : Fin n → Finset (Fin N),
        (∀ i, Disjoint R (T i)) ∧ (∀ i j, i ≠ j → Disjoint (T i) (T j)) ∧
        ∀ i, ∃ s < m₀, ∃ t : Fin (s + 1) → Fin N, Function.Injective t ∧
          Set.range t = ↑(T i) ∧ ∃ v : W, (v, fun a => Z (t a)) ∈ E s ∧
            ((∃ a, v = w a) ∨ (∃ j ∈ R, v = vel (Z j)) ∨
              ∃ i' < i, ∃ j ∈ T i', v = vel (Z j))} ≤
      (N : ℝ≥0∞) ^ r * ((A + r + n * m₀ : ℕ) : ℝ≥0∞) ^ n * Q ^ n := by
  classical
  set F : (Fin N → α) → ℝ≥0∞ := fun Z => ∑ I : (Fin r → Fin N) × (Fin n → FcTup N m₀) ×
    (Fin n → FcPtr A r n m₀), (fcEv E w vel I.1 I.2.1 I.2.2).indicator 1 Z with hF
  have hmeas : ∀ I : (Fin r → Fin N) × (Fin n → FcTup N m₀) × (Fin n → FcPtr A r n m₀),
      MeasurableSet (fcEv E w vel I.1 I.2.1 I.2.2) :=
    fun I => fcEv_meas E hE w vel hvel I.1 I.2.1 I.2.2
  have hFm : Measurable F := by
    refine Finset.measurable_sum _ fun I _ => ?_
    exact (measurable_const (a := (1 : ℝ≥0∞))).indicator (hmeas I)
  have hsub : {Z : Fin N → α | ∃ R : Finset (Fin N), R.card = r ∧ ∃ T : Fin n → Finset (Fin N),
        (∀ i, Disjoint R (T i)) ∧ (∀ i j, i ≠ j → Disjoint (T i) (T j)) ∧
        ∀ i, ∃ s < m₀, ∃ t : Fin (s + 1) → Fin N, Function.Injective t ∧
          Set.range t = ↑(T i) ∧ ∃ v : W, (v, fun a => Z (t a)) ∈ E s ∧
            ((∃ a, v = w a) ∨ (∃ j ∈ R, v = vel (Z j)) ∨
              ∃ i' < i, ∃ j ∈ T i', v = vel (Z j))} ⊆
      {Z | (n.factorial : ℝ≥0∞) ≤ F Z} := by
    rintro Z ⟨R, hR, T, hRT, hTT, hT⟩
    exact fc_mult w vel E Z R hR T hRT hTT hT
  calc (n.factorial : ℝ≥0∞) * Measure.pi (fun _ : Fin N => μ) _
      ≤ (n.factorial : ℝ≥0∞) * Measure.pi (fun _ : Fin N => μ) {Z | (n.factorial : ℝ≥0∞) ≤ F Z} := by
        gcongr
    _ ≤ ∫⁻ Z, F Z ∂(Measure.pi (fun _ : Fin N => μ)) :=
        mul_meas_ge_le_lintegral₀ hFm.aemeasurable _
    _ = ∑ I : (Fin r → Fin N) × (Fin n → FcTup N m₀) × (Fin n → FcPtr A r n m₀),
          Measure.pi (fun _ : Fin N => μ) (fcEv E w vel I.1 I.2.1 I.2.2) := by
        exact (lintegral_finsetSum (f := fun I (Z : Fin N → α) =>
            (fcEv E w vel I.1 I.2.1 I.2.2).indicator (1 : (Fin N → α) → ℝ≥0∞) Z) Finset.univ
          fun I _ => (measurable_const (a := (1 : ℝ≥0∞))).indicator (hmeas I)).trans
          (Finset.sum_congr rfl fun I _ => lintegral_indicator_one (hmeas I))
    _ ≤ ∑ I : (Fin r → Fin N) × (Fin n → FcTup N m₀) × (Fin n → FcPtr A r n m₀),
          ∏ i, b (I.2.1 i).1.1 :=
        Finset.sum_le_sum fun I _ => fc_bound μ E hE w vel hvel b hb I.1 I.2.1 I.2.2
    _ ≤ (N : ℝ≥0∞) ^ r * ((A + r + n * m₀ : ℕ) : ℝ≥0∞) ^ n * Q ^ n := fc_sum b Q hQ

end ChaosF.Proofs
