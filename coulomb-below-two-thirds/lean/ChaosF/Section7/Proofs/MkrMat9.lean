module

public import ChaosF.Section7.Proofs.SignedTupleTests

/-! # Marker matchings, the abstract three-label bound (J4-V)

Two kernels `kv`, `ke` on a probability space with bounded means. For a set `P` of pairs with
witnesses `wit`, a class map `c` and a class size bound `Λ`, the pairs whose witness is
`ke`-adjacent to one endpoint (side `a`) form a set of size at most `2e N³ Mv Me + 6 n Λ³`
off a set of probability `e^{-n}`, by `signed_tuple_tests` on a two-edge tree with weights
`1` on the realized triples. Both sides together give `mkr_tree3`. -/

@[expose] public section
namespace ChaosF.S7
open MeasureTheory Set ChaosF.Proofs
open scoped ENNReal

variable {α : Type*} {N : ℕ}

/-- The pair property of the three-label count. -/
def prc_mkr3Pair (kv ke : α → α → ℝ) (Z : Fin N → α) (c : Fin N → Fin N)
    (wit : Fin N × Fin N → Fin N) (p : Fin N × Fin N) : Prop :=
  p.1 ≠ p.2 ∧ wit p ≠ p.1 ∧ wit p ≠ p.2 ∧ c p.2 = c p.1 ∧ c (wit p) = c p.1 ∧
    kv (Z p.1) (Z p.2) = 1 ∧ (ke (Z p.1) (Z (wit p)) = 1 ∨ ke (Z p.2) (Z (wit p)) = 1)

/-- The endpoint of a pair joined to the witness on side `a`. -/
def prc_mkr3sel (a : Bool) (p : Fin N × Fin N) : Fin N := if a then p.2 else p.1

/-- The parent map of the two-edge tree: label 1 hangs below `0`, label 2 below `a`. -/
def prc_mkr3par (a : Bool) : Fin 2 → Fin 3 := ![0, if a then 1 else 0]

theorem prc_mkr3par_lt (a : Bool) (i : Fin 2) : ((prc_mkr3par a) i).val < i.val + 1 := by
  cases a <;> revert i <;> decide

/-- The kernel family of the two-edge tree. -/
def prc_mkr3K (kv ke : α → α → ℝ) : Fin 2 → α → α → ℝ := ![kv, ke]

/-- The triple `(p.1, p.2, wit p)`. -/
def prc_mkr3g (wit : Fin N × Fin N → Fin N) (p : Fin N × Fin N) : Fin 3 → Fin N :=
  ![p.1, p.2, wit p]

theorem prc_mkr3g_inj (wit : Fin N × Fin N → Fin N) : Function.Injective (prc_mkr3g wit) :=
  fun _ _ h => Prod.ext (congrFun h 0) (congrFun h 1)

theorem prc_mkr3g_tup_inj (wit : Fin N × Fin N → Fin N) (p : Fin N × Fin N)
    (h1 : p.1 ≠ p.2) (h2 : wit p ≠ p.1) (h3 : wit p ≠ p.2) :
    Function.Injective (prc_mkr3g wit p) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [prc_mkr3g]

theorem prc_mkr3_val (kv ke : α → α → ℝ) (a : Bool) (Z : Fin N → α) (t : Fin 3 → Fin N)
    (ht : Function.Injective t) :
    coarseTupleValue (signedTreeTest (prc_mkr3par a) (prc_mkr3K kv ke) Set.univ) t Z =
      kv (Z (t 0)) (Z (t 1)) * ke (Z (t (prc_mkr3par a 1))) (Z (t 2)) := by
  unfold coarseTupleValue
  rw [if_pos ht]
  unfold signedTreeTest
  simp only [Set.mem_univ, if_true]
  rw [Fin.prod_univ_two]
  simp only [prc_mkr3K, Matrix.cons_val_zero, Matrix.cons_val_one,
    Fin.succ_zero_eq_one, Fin.succ_one_eq_two, prc_mkr3par]

theorem prc_mkr3_cap (kv ke : α → α → ℝ) (hkv01 : ∀ x y, 0 ≤ kv x y ∧ kv x y ≤ 1)
    (hke01 : ∀ x y, 0 ≤ ke x y ∧ ke x y ≤ 1) (a : Bool) (Z : Fin N → α) (t : Fin 3 → Fin N) :
    0 ≤ coarseTupleValue (signedTreeTest (prc_mkr3par a) (prc_mkr3K kv ke) Set.univ) t Z ∧
      coarseTupleValue (signedTreeTest (prc_mkr3par a) (prc_mkr3K kv ke) Set.univ) t Z ≤ 1 := by
  unfold coarseTupleValue
  split_ifs
  · have h := signed_tree_test_cap (prc_mkr3par a) (prc_mkr3K kv ke) (fun _ => (1 : ℝ))
      (fun _ => zero_le_one) ?_ Set.univ (fun i => Z (t i))
    · simpa using h
    · intro i x y
      fin_cases i <;> simp [prc_mkr3K, hkv01, hke01]
  · norm_num

/-- One side of the three-label bound: the pairs whose witness is `ke`-adjacent to the endpoint
`prc_mkr3sel a p`, off a set of probability `e^{-n}`. -/
theorem prc_mkr3_side [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    (kv ke : α → α → ℝ) (hkv : Measurable (Function.uncurry kv))
    (hke : Measurable (Function.uncurry ke))
    (hkv01 : ∀ x y, 0 ≤ kv x y ∧ kv x y ≤ 1) (hke01 : ∀ x y, 0 ≤ ke x y ∧ ke x y ≤ 1)
    (Mv Me : ℝ) (hMv : 0 ≤ Mv) (hMe : 0 ≤ Me)
    (hmv : ∀ x, ∫⁻ y, ENNReal.ofReal (kv x y) ∂μ ≤ ENNReal.ofReal Mv)
    (hme : ∀ x, ∫⁻ y, ENNReal.ofReal (ke x y) ∂μ ≤ ENNReal.ofReal Me)
    (N n : ℕ) (hn : 1 ≤ n) (a : Bool) :
    ∃ G : Set (Fin N → α), MeasurableSet G ∧
      (Measure.pi fun _ : Fin N => μ) Gᶜ ≤ ENNReal.ofReal (Real.exp (-(n:ℝ))) ∧
      ∀ Z ∈ G, ∀ (P : Finset (Fin N × Fin N)) (c : Fin N → Fin N)
        (wit : Fin N × Fin N → Fin N) (Λ : ℝ), 1 ≤ Λ →
        (∀ p ∈ P, prc_mkr3Pair kv ke Z c wit p) →
        (∀ p ∈ P, ((Finset.univ.filter (fun l => c l = c p.1)).card : ℝ) ≤ Λ) →
        ((P.filter (fun p => ke (Z (prc_mkr3sel a p)) (Z (wit p)) = 1)).card : ℝ) ≤
          2 * Real.exp 1 * ((N:ℝ) ^ 3 * (Mv * Me)) + 6 * n * Λ ^ 3 := by
  have hf : ∀ i, Measurable (Function.uncurry (prc_mkr3K kv ke i)) := by
    intro i
    fin_cases i
    · exact hkv
    · exact hke
  obtain ⟨G, hGm, hGν, hG⟩ := signed_tuple_tests μ (prc_mkr3par a) (prc_mkr3par_lt a)
    (prc_mkr3K kv ke) hf (fun _ => (1:ℝ)) ![Mv, Me] (fun _ => zero_le_one)
    (fun i => by fin_cases i <;> simp [hMv, hMe])
    (fun i x y => by fin_cases i <;> simp [prc_mkr3K, hkv01, hke01])
    (fun i x => by
      fin_cases i
      · simpa [prc_mkr3K] using hmv x
      · simpa [prc_mkr3K] using hme x)
    ({()} : Finset Unit) (fun _ => Set.univ) (fun _ => MeasurableSet.univ) N n hn
  refine ⟨G, hGm, ?_, ?_⟩
  · simpa using hGν
  intro Z hZ P c wit Λ hΛ hP hcls
  set T : Finset (Fin 3 → Fin N) :=
    (P.filter (fun p => ke (Z (prc_mkr3sel a p)) (Z (wit p)) = 1)).image (prc_mkr3g wit) with hT
  set w : (Fin 3 → Fin N) → ℝ := fun t => if t ∈ T then 1 else 0 with hw_def
  set V : (Fin 3 → Fin N) → ℝ := fun t =>
    coarseTupleValue (signedTreeTest (prc_mkr3par a) (prc_mkr3K kv ke) Set.univ) t Z with hV_def
  have hw1 : ∀ t ∈ T, w t = 1 := fun t h => if_pos h
  have hw0 : ∀ t, t ∉ T → w t = 0 := fun t h => if_neg h
  have hw : ∀ t, 0 ≤ w t ∧ w t ≤ 1 := by
    intro t
    by_cases h : t ∈ T
    · rw [hw1 t h]; norm_num
    · rw [hw0 t h]; norm_num
  have hV_nonneg : ∀ t, 0 ≤ V t ∧ V t ≤ 1 := fun t => prc_mkr3_cap kv ke hkv01 hke01 a Z t
  have hall : ∀ p ∈ P, ∀ k, c (prc_mkr3g wit p k) = c p.1 := by
    intro p hp k
    obtain ⟨-, -, -, hc2, hc3, -, -⟩ := hP p hp
    fin_cases k
    · rfl
    · exact hc2
    · exact hc3
  have hTV : ∀ t ∈ T, V t = 1 := by
    intro t ht
    rw [hT, Finset.mem_image] at ht
    obtain ⟨p, hp, rfl⟩ := ht
    obtain ⟨hpP, hP2⟩ := Finset.mem_filter.mp hp
    obtain ⟨h1, h2, h3, -, -, hkv1, -⟩ := hP p hpP
    have hinj := prc_mkr3g_tup_inj wit p h1 h2 h3
    show coarseTupleValue (signedTreeTest (prc_mkr3par a) (prc_mkr3K kv ke) Set.univ)
      (prc_mkr3g wit p) Z = 1
    rw [prc_mkr3_val kv ke a Z _ hinj]
    have e0 : prc_mkr3g wit p 0 = p.1 := rfl
    have e1 : prc_mkr3g wit p 1 = p.2 := rfl
    have e2 : prc_mkr3g wit p 2 = wit p := rfl
    have e3 : prc_mkr3g wit p (prc_mkr3par a 1) = prc_mkr3sel a p := by cases a <;> rfl
    rw [e0, e1, e2, e3, hkv1, hP2]
    norm_num
  have hT_card : (T.card : ℝ) = ((P.filter (fun p => ke (Z (prc_mkr3sel a p)) (Z (wit p)) = 1)).card : ℝ) := by
    rw [hT, Finset.card_image_of_injective _ (prc_mkr3g_inj wit)]
  have hlow : (T.card : ℝ) ≤ ∑ t, w t * V t := by
    have h1 : ∑ t ∈ T, w t * V t = (T.card : ℝ) := by
      have : ∀ t ∈ T, w t * V t = 1 := fun t ht => by rw [hw1 t ht, hTV t ht, mul_one]
      rw [Finset.sum_congr rfl this]
      simp
    rw [← h1]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ T)
      (fun t _ _ => mul_nonneg (hw t).1 (hV_nonneg t).1)
  have hinc : ∀ i : Fin N, ∑ t ∈ Finset.univ.filter (fun t => i ∈ Finset.univ.image t),
      w t * V t ≤ Λ ^ 3 := by
    intro i
    by_cases hi : ∃ p ∈ P, c p.1 = c i
    · obtain ⟨p0, hp0, hc0⟩ := hi
      set S : Finset (Fin N) := Finset.univ.filter (fun l => c l = c i) with hS
      have hScard : (S.card : ℝ) ≤ Λ := by
        have hSeq : S = Finset.univ.filter (fun l => c l = c p0.1) := by
          rw [hS]
          exact Finset.filter_congr (fun l _ => by rw [hc0])
        rw [hSeq]
        exact hcls p0 hp0
      have hmem : ∀ t ∈ Finset.univ.filter (fun t => i ∈ Finset.univ.image t),
          w t * V t ≠ 0 → t ∈ Fintype.piFinset (fun _ : Fin 3 => S) := by
        intro t ht hx
        have htT : t ∈ T := by
          by_contra h
          exact hx (by rw [hw0 t h, zero_mul])
        rw [hT, Finset.mem_image] at htT
        obtain ⟨p, hp, rfl⟩ := htT
        have hpP := (Finset.mem_filter.mp hp).1
        obtain ⟨k0, -, hk0⟩ := Finset.mem_image.mp (Finset.mem_filter.mp ht).2
        have hci : c i = c p.1 := by rw [← hk0, hall p hpP k0]
        rw [Fintype.mem_piFinset]
        intro k
        simp only [hS, Finset.mem_filter, Finset.mem_univ, true_and]
        rw [hall p hpP k, hci]
      have hsum : ∑ t ∈ Finset.univ.filter (fun t => i ∈ Finset.univ.image t), w t * V t =
          ∑ t ∈ (Finset.univ.filter (fun t => i ∈ Finset.univ.image t)).filter
            (fun t => t ∈ Fintype.piFinset (fun _ : Fin 3 => S)), w t * V t :=
        (Finset.sum_filter_of_ne (fun t ht hx => hmem t ht hx)).symm
      have hsub : (Finset.univ.filter (fun t => i ∈ Finset.univ.image t)).filter
          (fun t => t ∈ Fintype.piFinset (fun _ : Fin 3 => S)) ⊆
          Fintype.piFinset (fun _ : Fin 3 => S) := fun t ht => (Finset.mem_filter.mp ht).2
      calc ∑ t ∈ Finset.univ.filter (fun t => i ∈ Finset.univ.image t), w t * V t
          = ∑ t ∈ (Finset.univ.filter (fun t => i ∈ Finset.univ.image t)).filter
            (fun t => t ∈ Fintype.piFinset (fun _ : Fin 3 => S)), w t * V t := hsum
        _ ≤ ∑ t ∈ (Finset.univ.filter (fun t => i ∈ Finset.univ.image t)).filter
            (fun t => t ∈ Fintype.piFinset (fun _ : Fin 3 => S)), (1:ℝ) :=
          Finset.sum_le_sum fun t _ => mul_le_one₀ (hw t).2 (hV_nonneg t).1 (hV_nonneg t).2
        _ = (((Finset.univ.filter (fun t => i ∈ Finset.univ.image t)).filter
            (fun t => t ∈ Fintype.piFinset (fun _ : Fin 3 => S))).card : ℝ) := by simp
        _ ≤ ((Fintype.piFinset (fun _ : Fin 3 => S)).card : ℝ) := by
          exact_mod_cast Finset.card_le_card hsub
        _ = (S.card : ℝ) ^ 3 := by
          rw [Fintype.card_piFinset]
          simp
        _ ≤ Λ ^ 3 := pow_le_pow_left₀ (Nat.cast_nonneg _) hScard 3
    · have hz : ∑ t ∈ Finset.univ.filter (fun t => i ∈ Finset.univ.image t), w t * V t = 0 := by
        apply Finset.sum_eq_zero
        intro t ht
        by_contra hx
        have htT : t ∈ T := by
          by_contra h
          exact hx (by rw [hw0 t h, zero_mul])
        rw [hT, Finset.mem_image] at htT
        obtain ⟨p, hp, rfl⟩ := htT
        have hpP := (Finset.mem_filter.mp hp).1
        obtain ⟨k0, -, hk0⟩ := Finset.mem_image.mp (Finset.mem_filter.mp ht).2
        exact hi ⟨p, hpP, by rw [← hk0, hall p hpP k0]⟩
      rw [hz]
      exact pow_nonneg (by linarith) 3
  have key : ∑ t, w t * V t ≤ 2 * Real.exp 1 * ((N:ℝ) ^ (2 + 1) *
      ((μ Set.univ).toReal * ∏ i : Fin 2, ![Mv, Me] i)) +
      2 * (n:ℝ) * (((2:ℕ):ℝ) + 1) * Λ ^ 3 :=
    hG Z hZ () (Finset.mem_singleton_self _) w hw (Λ ^ 3) (pow_nonneg (by linarith) 3) hinc
  norm_num [Fin.prod_univ_two] at key
  linarith [hlow, hT_card]

/-- **The abstract three-label bound** (J4-V). Off a set of probability `2 e^{-n}`, every finite
pair set `P` with witnesses `wit`, a class map `c` and class sizes at most `Λ ≥ 1` has at most
`4 e N³ Mv Me + 12 n Λ³` pairs. -/
theorem mkr_tree3 [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    (kv ke : α → α → ℝ) (hkv : Measurable (Function.uncurry kv))
    (hke : Measurable (Function.uncurry ke))
    (hkv01 : ∀ x y, 0 ≤ kv x y ∧ kv x y ≤ 1) (hke01 : ∀ x y, 0 ≤ ke x y ∧ ke x y ≤ 1)
    (Mv Me : ℝ) (hMv : 0 ≤ Mv) (hMe : 0 ≤ Me)
    (hmv : ∀ x, ∫⁻ y, ENNReal.ofReal (kv x y) ∂μ ≤ ENNReal.ofReal Mv)
    (hme : ∀ x, ∫⁻ y, ENNReal.ofReal (ke x y) ∂μ ≤ ENNReal.ofReal Me)
    (N n : ℕ) (hn : 1 ≤ n) :
    ∃ G : Set (Fin N → α), MeasurableSet G ∧
      (Measure.pi fun _ : Fin N => μ) Gᶜ ≤ 2 * ENNReal.ofReal (Real.exp (-(n:ℝ))) ∧
      ∀ Z ∈ G, ∀ (P : Finset (Fin N × Fin N)) (c : Fin N → Fin N)
        (wit : Fin N × Fin N → Fin N) (Λ : ℝ), 1 ≤ Λ →
        (∀ p ∈ P, prc_mkr3Pair kv ke Z c wit p) →
        (∀ p ∈ P, ((Finset.univ.filter (fun l => c l = c p.1)).card : ℝ) ≤ Λ) →
        (P.card : ℝ) ≤ 4 * Real.exp 1 * ((N:ℝ) ^ 3 * (Mv * Me)) + 12 * n * Λ ^ 3 := by
  obtain ⟨G0, hG0m, hG0ν, hG0⟩ := prc_mkr3_side μ kv ke hkv hke hkv01 hke01 Mv Me hMv hMe
    hmv hme N n hn false
  obtain ⟨G1, hG1m, hG1ν, hG1⟩ := prc_mkr3_side μ kv ke hkv hke hkv01 hke01 Mv Me hMv hMe
    hmv hme N n hn true
  refine ⟨G0 ∩ G1, hG0m.inter hG1m, ?_, ?_⟩
  · rw [compl_inter]
    calc _ ≤ (Measure.pi fun _ : Fin N => μ) G0ᶜ + (Measure.pi fun _ : Fin N => μ) G1ᶜ :=
          measure_union_le _ _
      _ ≤ _ := by rw [two_mul]; exact add_le_add hG0ν hG1ν
  · intro Z hZ P c wit Λ hΛ hP hcls
    have h0 := hG0 Z hZ.1 P c wit Λ hΛ hP hcls
    have h1 := hG1 Z hZ.2 P c wit Λ hΛ hP hcls
    have hsub : P ⊆ P.filter (fun p => ke (Z (prc_mkr3sel false p)) (Z (wit p)) = 1) ∪
        P.filter (fun p => ke (Z (prc_mkr3sel true p)) (Z (wit p)) = 1) := by
      intro p hp
      obtain ⟨-, -, -, -, -, -, hor⟩ := hP p hp
      rcases hor with h | h
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp, h⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hp, h⟩)
    have hc1 : (P.card : ℝ) ≤ ((P.filter (fun p => ke (Z (prc_mkr3sel false p)) (Z (wit p)) = 1) ∪
        P.filter (fun p => ke (Z (prc_mkr3sel true p)) (Z (wit p)) = 1)).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hsub
    have hc2 : ((P.filter (fun p => ke (Z (prc_mkr3sel false p)) (Z (wit p)) = 1) ∪
        P.filter (fun p => ke (Z (prc_mkr3sel true p)) (Z (wit p)) = 1)).card : ℝ) ≤
        ((P.filter (fun p => ke (Z (prc_mkr3sel false p)) (Z (wit p)) = 1)).card : ℝ) +
        ((P.filter (fun p => ke (Z (prc_mkr3sel true p)) (Z (wit p)) = 1)).card : ℝ) := by
      exact_mod_cast Finset.card_union_le _ _
    have hsum : 2 * Real.exp 1 * ((N:ℝ) ^ 3 * (Mv * Me)) + 6 * n * Λ ^ 3 +
        (2 * Real.exp 1 * ((N:ℝ) ^ 3 * (Mv * Me)) + 6 * n * Λ ^ 3) =
        4 * Real.exp 1 * ((N:ℝ) ^ 3 * (Mv * Me)) + 12 * n * Λ ^ 3 := by ring
    linarith [hc1, hc2, h0, h1, hsum]

end ChaosF.S7
