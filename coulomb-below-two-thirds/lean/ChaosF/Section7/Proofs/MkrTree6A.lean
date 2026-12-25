module

public import ChaosF.Section7.Proofs.MkrTree6C

/-! # Mkr tree6, tuple and tree part (J4-II)

The six-vertex tree of `mkr_tree6`: labels `0, 1` a pair `p` (kernel `kv`), label `2` a witness
of `p` (kernel `ke`), label `3` a `kB`-neighbour of an endpoint of `p`, label `4` the partner of
label `3` in its pair `q` (kernel `kv`), label `5` a witness of `q` (kernel `ke`). The tree
shape is fixed by three Bools; the fourth choice, which endpoint of `q` is label `3`, only
changes the tuple. The weights are the adaptive ones of `signed_tuple_tests`. -/

@[expose] public section
namespace ChaosF.S7
open MeasureTheory Set Finset ChaosF.Proofs
open scoped ENNReal

variable {α : Type*} {N : ℕ}

/-- The kernel family along the edges of the six-vertex tree. -/
noncomputable def mkr6K (kv ke kB : α → α → ℝ) : Fin 5 → α → α → ℝ := ![kv, ke, kB, kv, ke]

/-- The parent map: `a` chooses the `ke`-parent of label `2`, `j` the `kB`-parent of label `3`,
`e` the `ke`-parent of label `5`. -/
def mkr6par (a j e : Bool) : Fin 5 → Fin 6 :=
  ![0, (if a then 1 else 0), (if j then 1 else 0), 3, (if e then 4 else 3)]

/-- The pair property of the marker matching, as used by the tree bound. -/
def mkr6Pair (kv ke : α → α → ℝ) (Z : Fin N → α) (c : Fin N → Fin N)
    (wit : Fin N × Fin N → Fin N) (p : Fin N × Fin N) : Prop :=
  p.1 ≠ p.2 ∧ wit p ≠ p.1 ∧ wit p ≠ p.2 ∧ c p.2 = c p.1 ∧ c (wit p) = c p.1 ∧
    kv (Z p.1) (Z p.2) = 1 ∧ (ke (Z p.1) (Z (wit p)) = 1 ∨ ke (Z p.2) (Z (wit p)) = 1)

theorem mkr6par_lt (a j e : Bool) (i : Fin 5) : (mkr6par a j e i).val < i.val + 1 := by
  cases a <;> cases j <;> cases e <;> revert i <;> decide

theorem mkr6_meas (kv ke kB : α → α → ℝ) [MeasurableSpace α]
    (hkv : Measurable (Function.uncurry kv)) (hke : Measurable (Function.uncurry ke))
    (hkB : Measurable (Function.uncurry kB)) (i : Fin 5) :
    Measurable (Function.uncurry (mkr6K kv ke kB i)) := by
  fin_cases i <;> simp [mkr6K, hkv, hke, hkB]

theorem mkr6_val (kv ke kB : α → α → ℝ) (a j e : Bool) (Z : Fin N → α) (t : Fin 6 → Fin N)
    (ht : Function.Injective t) :
    coarseTupleValue (signedTreeTest (mkr6par a j e) (mkr6K kv ke kB) univ) t Z =
      kv (Z (t 0)) (Z (t 1)) * ke (Z (t (mkr6par a j e 1))) (Z (t 2)) *
      kB (Z (t (mkr6par a j e 2))) (Z (t 3)) * kv (Z (t 3)) (Z (t 4)) *
      ke (Z (t (mkr6par a j e 4))) (Z (t 5)) := by
  unfold coarseTupleValue
  rw [if_pos ht]
  unfold signedTreeTest
  simp only [Set.mem_univ, if_true]
  rw [Fin.prod_univ_five]
  cases a <;> cases j <;> cases e <;> simp [mkr6K, mkr6par]

theorem mkr6_tup_inj (c : Fin N → Fin N) (wit : Fin N × Fin N → Fin N) (bl : Bool)
    (p q : Fin N × Fin N) (hp : c p.2 = c p.1 ∧ c (wit p) = c p.1)
    (hq : c q.2 = c q.1 ∧ c (wit q) = c q.1) (hpne : p.1 ≠ p.2) (hw1 : wit p ≠ p.1)
    (hw2 : wit p ≠ p.2) (hqne : q.1 ≠ q.2) (hqw1 : wit q ≠ q.1) (hqw2 : wit q ≠ q.2)
    (hc : c q.1 ≠ c p.1) : Function.Injective (mkr6tup wit bl p q) := by
  intro i k hik
  have hcl : c (mkr6tup wit bl p q i) = c (mkr6tup wit bl p q k) := by rw [hik]
  cases bl <;> fin_cases i <;> fin_cases k <;> simp_all [mkr6tup, mkr6pick]

theorem mkr6_pair_inj (wit : Fin N × Fin N → Fin N) (bl : Bool) (p q p' q' : Fin N × Fin N)
    (h : mkr6tup wit bl p q = mkr6tup wit bl p' q') : p = p' ∧ q = q' := by
  have h0 : p.1 = p'.1 := congrFun h 0
  have h1 : p.2 = p'.2 := congrFun h 1
  have h3 : mkr6pick bl q = mkr6pick bl q' := congrFun h 3
  have h4 : mkr6pick (!bl) q = mkr6pick (!bl) q' := congrFun h 4
  refine ⟨Prod.ext h0 h1, ?_⟩
  cases bl
  · exact Prod.ext (by simpa [mkr6pick] using h3) (by simpa [mkr6pick] using h4)
  · exact Prod.ext (by simpa [mkr6pick] using h4) (by simpa [mkr6pick] using h3)

theorem mkr6_term (kv ke kB : α → α → ℝ) (hkvs : ∀ x y, kv x y = kv y x) (a j e bl : Bool)
    (Z : Fin N → α) (c : Fin N → Fin N) (wit : Fin N × Fin N → Fin N)
    (b : Fin N → Fin N → ℝ) (hb : ∀ x y, 0 ≤ b x y ∧ b x y ≤ kB (Z x) (Z y))
    (p q : Fin N × Fin N) (hp : mkr6Pair kv ke Z c wit p) (hq : mkr6Pair kv ke Z c wit q)
    (hc : c q.1 ≠ c p.1) :
    b (mkr6pick j p) (mkr6pick bl q) / kB (Z (mkr6pick j p)) (Z (mkr6pick bl q)) *
      coarseTupleValue (signedTreeTest (mkr6par a j e) (mkr6K kv ke kB) univ)
        (mkr6tup wit bl p q) Z =
    b (mkr6pick j p) (mkr6pick bl q) *
      (ke (Z (mkr6pick a p)) (Z (wit p)) * ke (Z (mkr6pick (if e then !bl else bl) q)) (Z (wit q))) := by
  have hinj := mkr6_tup_inj c wit bl p q ⟨hp.2.2.2.1, hp.2.2.2.2.1⟩ ⟨hq.2.2.2.1, hq.2.2.2.2.1⟩
    hp.1 hp.2.1 hp.2.2.1 hq.1 hq.2.1 hq.2.2.1 hc
  rw [mkr6_val kv ke kB a j e Z _ hinj]
  have f1 : mkr6tup wit bl p q (mkr6par a j e 1) = mkr6pick a p := by cases a <;> rfl
  have f2 : mkr6tup wit bl p q (mkr6par a j e 2) = mkr6pick j p := by cases j <;> rfl
  have f4 : mkr6tup wit bl p q (mkr6par a j e 4) = mkr6pick (if e then !bl else bl) q := by
    cases e <;> rfl
  have e0 : mkr6tup wit bl p q 0 = p.1 := rfl
  have e1 : mkr6tup wit bl p q 1 = p.2 := rfl
  have e2 : mkr6tup wit bl p q 2 = wit p := rfl
  have e3 : mkr6tup wit bl p q 3 = mkr6pick bl q := rfl
  have e4 : mkr6tup wit bl p q 4 = mkr6pick (!bl) q := rfl
  have e5 : mkr6tup wit bl p q 5 = wit q := rfl
  rw [f1, f2, f4, e0, e1, e2, e3, e4, e5]
  have hkp : kv (Z p.1) (Z p.2) = 1 := hp.2.2.2.2.2.1
  have hkq : kv (Z (mkr6pick bl q)) (Z (mkr6pick (!bl) q)) = 1 := by
    cases bl
    · exact hq.2.2.2.2.2.1
    · have h := hq.2.2.2.2.2.1
      rw [hkvs] at h
      exact h
  rw [hkp, hkq]
  rcases eq_or_ne (kB (Z (mkr6pick j p)) (Z (mkr6pick bl q))) 0 with hk | hk
  · have hb0 : b (mkr6pick j p) (mkr6pick bl q) = 0 := by
      have h := hb (mkr6pick j p) (mkr6pick bl q)
      rw [hk] at h
      linarith [h.1, h.2]
    rw [hb0]
    simp
  · field_simp

def mkr6W (wit : Fin N × Fin N → Fin N) (bl : Bool) (P : Finset (Fin N × Fin N))
    (c : Fin N → Fin N) (β : Fin N × Fin N → Fin N × Fin N → ℝ) (t : Fin 6 → Fin N) : ℝ :=
  ∑ p ∈ P, ∑ q ∈ P, if (c q.1 ≠ c p.1 ∧ mkr6tup wit bl p q = t) then β p q else 0

theorem mkr6W_mem (wit : Fin N × Fin N → Fin N) (bl : Bool) (P : Finset (Fin N × Fin N))
    (c : Fin N → Fin N) (β : Fin N × Fin N → Fin N × Fin N → ℝ)
    (hβ : ∀ p q, 0 ≤ β p q ∧ β p q ≤ 1) (t : Fin 6 → Fin N) :
    0 ≤ mkr6W wit bl P c β t ∧ mkr6W wit bl P c β t ≤ 1 := by
  classical
  unfold mkr6W
  constructor
  · apply Finset.sum_nonneg
    intro p _
    apply Finset.sum_nonneg
    intro q _
    split_ifs
    · exact (hβ p q).1
    · exact le_rfl
  · by_cases h : ∃ p ∈ P, ∃ q ∈ P, c q.1 ≠ c p.1 ∧ mkr6tup wit bl p q = t
    · obtain ⟨p0, hp0, q0, hq0, hc0, ht0⟩ := h
      rw [Finset.sum_eq_single p0]
      · rw [Finset.sum_eq_single q0]
        · rw [if_pos ⟨hc0, ht0⟩]
          exact (hβ p0 q0).2
        · intro q _ hq
          exact if_neg (fun hh => hq (mkr6_pair_inj wit bl p0 q p0 q0 (hh.2.trans ht0.symm)).2)
        · intro h'
          exact absurd hq0 h'
      · intro p _ hp
        apply Finset.sum_eq_zero
        intro q _
        exact if_neg (fun hh => hp (mkr6_pair_inj wit bl p q p0 q0 (hh.2.trans ht0.symm)).1)
      · intro h'
        exact absurd hp0 h'
    · have hz : ∀ p ∈ P, ∀ q ∈ P,
          (if (c q.1 ≠ c p.1 ∧ mkr6tup wit bl p q = t) then β p q else 0) = 0 :=
        fun p hp q hq => if_neg (fun hh => h ⟨p, hp, q, hq, hh⟩)
      rw [Finset.sum_eq_zero (fun p hp => Finset.sum_eq_zero (fun q hq => hz p hp q hq))]
      norm_num

theorem mkr6W_sum (wit : Fin N × Fin N → Fin N) (bl : Bool) (P : Finset (Fin N × Fin N))
    (c : Fin N → Fin N) (β : Fin N × Fin N → Fin N × Fin N → ℝ) (T : (Fin 6 → Fin N) → ℝ) :
    ∑ t, mkr6W wit bl P c β t * T t =
      ∑ p ∈ P, ∑ q ∈ P, if c q.1 ≠ c p.1 then β p q * T (mkr6tup wit bl p q) else 0 := by
  classical
  unfold mkr6W
  simp only [Finset.sum_mul]
  conv_lhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p _
  conv_lhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro q _
  by_cases h : c q.1 ≠ c p.1
  · simp [h]
  · simp [h]

theorem mkr6W_incid (wit : Fin N × Fin N → Fin N) (bl : Bool) (P : Finset (Fin N × Fin N))
    (c : Fin N → Fin N) (β : Fin N × Fin N → Fin N × Fin N → ℝ) (T : (Fin 6 → Fin N) → ℝ)
    (i : Fin N) :
    ∑ t ∈ Finset.univ.filter (fun t => i ∈ Finset.univ.image t), mkr6W wit bl P c β t * T t =
      ∑ p ∈ P, ∑ q ∈ P, (if (c q.1 ≠ c p.1 ∧ i ∈ Finset.univ.image (mkr6tup wit bl p q))
        then β p q * T (mkr6tup wit bl p q) else 0) := by
  classical
  rw [Finset.sum_filter]
  have hpt : ∀ t : Fin 6 → Fin N, (if i ∈ Finset.univ.image t then mkr6W wit bl P c β t * T t else 0)
      = ∑ p ∈ P, ∑ q ∈ P, (if i ∈ Finset.univ.image t then
          (if (c q.1 ≠ c p.1 ∧ mkr6tup wit bl p q = t) then β p q else 0) * T t else 0) := by
    intro t
    by_cases hi : i ∈ Finset.univ.image t
    · unfold mkr6W
      simp only [hi, if_true, Finset.sum_mul]
    · simp [hi]
  have key : ∀ p ∈ P, ∀ q ∈ P, (∑ t : Fin 6 → Fin N, (if i ∈ Finset.univ.image t then
          (if (c q.1 ≠ c p.1 ∧ mkr6tup wit bl p q = t) then β p q else 0) * T t else 0))
      = (if (c q.1 ≠ c p.1 ∧ i ∈ Finset.univ.image (mkr6tup wit bl p q))
        then β p q * T (mkr6tup wit bl p q) else 0) := by
    intro p _ q _
    by_cases h : c q.1 ≠ c p.1
    · rw [Finset.sum_eq_single (mkr6tup wit bl p q)]
      · simp [h]
      · intro t _ ht
        simp [h, Ne.symm ht]
      · intro h'
        exact absurd (Finset.mem_univ _) h'
    · simp [h]
  calc ∑ t, (if i ∈ Finset.univ.image t then mkr6W wit bl P c β t * T t else 0)
      = ∑ t : Fin 6 → Fin N, ∑ p ∈ P, ∑ q ∈ P, (if i ∈ Finset.univ.image t then
          (if (c q.1 ≠ c p.1 ∧ mkr6tup wit bl p q = t) then β p q else 0) * T t else 0) :=
        Finset.sum_congr rfl (fun t _ => hpt t)
    _ = ∑ p ∈ P, ∑ t : Fin 6 → Fin N, ∑ q ∈ P, (if i ∈ Finset.univ.image t then
          (if (c q.1 ≠ c p.1 ∧ mkr6tup wit bl p q = t) then β p q else 0) * T t else 0) := by
        exact Finset.sum_comm
    _ = ∑ p ∈ P, ∑ q ∈ P, ∑ t : Fin 6 → Fin N, (if i ∈ Finset.univ.image t then
          (if (c q.1 ≠ c p.1 ∧ mkr6tup wit bl p q = t) then β p q else 0) * T t else 0) := by
        apply Finset.sum_congr rfl
        intro p _
        exact Finset.sum_comm
    _ = _ := Finset.sum_congr rfl (fun p hp => Finset.sum_congr rfl (fun q hq => key p hp q hq))

theorem mkr6_tree [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    (kv ke kB : α → α → ℝ)
    (hkv : Measurable (Function.uncurry kv)) (hke : Measurable (Function.uncurry ke))
    (hkB : Measurable (Function.uncurry kB))
    (hkv01 : ∀ x y, 0 ≤ kv x y ∧ kv x y ≤ 1) (hke01 : ∀ x y, 0 ≤ ke x y ∧ ke x y ≤ 1)
    (hkB01 : ∀ x y, 0 ≤ kB x y ∧ kB x y ≤ 1)
    (hkvs : ∀ x y, kv x y = kv y x)
    (Mv Me MB : ℝ) (hMv : 0 ≤ Mv) (hMe : 0 ≤ Me) (hMB : 0 ≤ MB)
    (hmv : ∀ x, ∫⁻ y, ENNReal.ofReal (kv x y) ∂μ ≤ ENNReal.ofReal Mv)
    (hme : ∀ x, ∫⁻ y, ENNReal.ofReal (ke x y) ∂μ ≤ ENNReal.ofReal Me)
    (hmB : ∀ x, ∫⁻ y, ENNReal.ofReal (kB x y) ∂μ ≤ ENNReal.ofReal MB)
    (N n : ℕ) (hn : 1 ≤ n) (a j e : Bool) :
    ∃ G : Set (Fin N → α), MeasurableSet G ∧
      (Measure.pi fun _ : Fin N => μ) Gᶜ ≤ ENNReal.ofReal (Real.exp (-(n:ℝ))) ∧
      ∀ Z ∈ G, ∀ (P : Finset (Fin N × Fin N)) (c : Fin N → Fin N)
        (wit : Fin N × Fin N → Fin N) (b : Fin N → Fin N → ℝ) (Λ : ℝ), 1 ≤ Λ →
        (∀ p ∈ P, mkr6Pair kv ke Z c wit p) → (∀ p ∈ P, (mkr6Class c p.1).card ≤ Λ) →
        (∀ x y, 0 ≤ b x y ∧ b x y ≤ kB (Z x) (Z y)) →
        (∀ i ∈ mkr6End P, ∑ l ∈ Finset.univ.filter (fun l => c l ≠ c i), b i l ≤ Λ) →
        (∀ l, ∑ i ∈ (mkr6End P).filter (fun i => c i ≠ c l), b i l ≤ Λ) →
        ∀ bl : Bool, ∑ p ∈ P, ∑ q ∈ P, (if c q.1 ≠ c p.1 then b (mkr6pick j p) (mkr6pick bl q) *
          (ke (Z (mkr6pick a p)) (Z (wit p)) * ke (Z (mkr6pick (if e then !bl else bl) q)) (Z (wit q)))
          else 0) ≤ 2 * Real.exp 1 * ((N:ℝ)^6 * (Mv*Me*MB*Mv*Me)) + 24 * n * Λ^4 := by
  classical
  obtain ⟨G, hGm, hGp, hGgood⟩ := signed_tuple_tests μ (mkr6par a j e) (mkr6par_lt a j e)
    (mkr6K kv ke kB) (mkr6_meas kv ke kB hkv hke hkB) (fun _ => (1:ℝ)) ![Mv, Me, MB, Mv, Me]
    (fun _ => zero_le_one) (by intro i; fin_cases i; exacts [hMv, hMe, hMB, hMv, hMe])
    (by intro i x y; fin_cases i; exacts [hkv01 x y, hke01 x y, hkB01 x y, hkv01 x y, hke01 x y])
    (by intro i x; fin_cases i; exacts [hmv x, hme x, hmB x, hmv x, hme x])
    ({()} : Finset Unit) (fun _ => univ) (fun _ => MeasurableSet.univ) N n hn
  refine ⟨G, hGm, ?_, ?_⟩
  · simpa using hGp
  · intro Z hZ P c wit b Λ hΛ hP hcls hb hc1 hc2 bl
    have hΛ0 : 0 ≤ Λ := by linarith
    have hPc : ∀ p ∈ P, c p.2 = c p.1 ∧ c (wit p) = c p.1 :=
      fun p hp => ⟨(hP p hp).2.2.2.1, (hP p hp).2.2.2.2.1⟩
    have hb' : ∀ x y, 0 ≤ b x y := fun x y => (hb x y).1
    have hβ : ∀ p q, 0 ≤ b (mkr6pick j p) (mkr6pick bl q) / kB (Z (mkr6pick j p)) (Z (mkr6pick bl q)) ∧
        b (mkr6pick j p) (mkr6pick bl q) / kB (Z (mkr6pick j p)) (Z (mkr6pick bl q)) ≤ 1 := by
      intro p q
      obtain ⟨h1, h2⟩ := hb (mkr6pick j p) (mkr6pick bl q)
      rcases eq_or_lt_of_le (h1.trans h2) with hk | hk
      · have hb0 : b (mkr6pick j p) (mkr6pick bl q) = 0 := by
          rw [← hk] at h2; linarith
        rw [hb0, zero_div]
        exact ⟨le_rfl, zero_le_one⟩
      · exact ⟨div_nonneg h1 hk.le, (div_le_one hk).2 h2⟩
    set βf : Fin N × Fin N → Fin N × Fin N → ℝ := fun p q =>
      b (mkr6pick j p) (mkr6pick bl q) / kB (Z (mkr6pick j p)) (Z (mkr6pick bl q)) with hβf
    set T : (Fin 6 → Fin N) → ℝ := fun t =>
      coarseTupleValue (signedTreeTest (mkr6par a j e) (mkr6K kv ke kB) univ) t Z with hT
    have hinc : ∀ i : Fin N, ∑ t ∈ Finset.univ.filter (fun t => i ∈ Finset.univ.image t),
        mkr6W wit bl P c βf t * T t ≤ 2 * Λ ^ 4 := by
      intro i
      refine le_trans (le_of_eq (mkr6W_incid wit bl P c βf T i)) ?_
      refine le_trans (Finset.sum_le_sum fun p hp => Finset.sum_le_sum fun q hq => ?_)
        (mkr6_incid c wit P Λ hΛ0 b hb' hPc hcls hc1 hc2 j bl i)
      by_cases hA : c q.1 ≠ c p.1 ∧ i ∈ Finset.univ.image (mkr6tup wit bl p q)
      · rw [if_pos hA, if_pos hA]
        have hte := mkr6_term kv ke kB hkvs a j e bl Z c wit b hb p q (hP p hp) (hP q hq) hA.1
        simp only [hβf, hT]
        rw [hte]
        have hb0 := hb' (mkr6pick j p) (mkr6pick bl q)
        have k1 := hke01 (Z (mkr6pick a p)) (Z (wit p))
        have k2 := hke01 (Z (mkr6pick (if e then !bl else bl) q)) (Z (wit q))
        nlinarith [mul_nonneg hb0 (sub_nonneg.2 k1.2), mul_nonneg (mul_nonneg hb0 k1.1) (sub_nonneg.2 k2.2)]
      · rw [if_neg hA, if_neg hA]
    have hGood := hGgood Z hZ () (Finset.mem_singleton_self ())
      (fun t => mkr6W wit bl P c βf t) (fun t => mkr6W_mem wit bl P c βf hβ t)
      (2 * Λ ^ 4) (by positivity) hinc
    have hsum := mkr6W_sum wit bl P c βf T
    have hrhs : ∑ p ∈ P, ∑ q ∈ P, (if c q.1 ≠ c p.1 then βf p q * T (mkr6tup wit bl p q) else 0)
        = ∑ p ∈ P, ∑ q ∈ P, (if c q.1 ≠ c p.1 then b (mkr6pick j p) (mkr6pick bl q) *
          (ke (Z (mkr6pick a p)) (Z (wit p)) * ke (Z (mkr6pick (if e then !bl else bl) q)) (Z (wit q)))
          else 0) := by
      apply Finset.sum_congr rfl
      intro p hp
      apply Finset.sum_congr rfl
      intro q hq
      by_cases hc : c q.1 ≠ c p.1
      · rw [if_pos hc, if_pos hc]
        simp only [hβf, hT]
        exact mkr6_term kv ke kB hkvs a j e bl Z c wit b hb p q (hP p hp) (hP q hq) hc
      · rw [if_neg hc, if_neg hc]
    have hsum' : ∑ p ∈ P, ∑ q ∈ P, (if c q.1 ≠ c p.1 then b (mkr6pick j p) (mkr6pick bl q) *
          (ke (Z (mkr6pick a p)) (Z (wit p)) * ke (Z (mkr6pick (if e then !bl else bl) q)) (Z (wit q)))
          else 0) = ∑ t, mkr6W wit bl P c βf t * T t := by
      rw [hsum, hrhs]
    rw [hsum']
    refine le_trans hGood (le_of_eq ?_)
    norm_num [Fin.prod_univ_five, measure_univ]
    ring

end ChaosF.S7
