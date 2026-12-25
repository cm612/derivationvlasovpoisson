module

public import ChaosF.Section7.Proofs.SignedTupleTests

/-! # Mkr tree6, combinatorial part (J4-II)

Finite counting used by `mkr_tree6`: the six-label tuples built from two pairs `p`, `q` of a
finset `P`, the fibre bounds from the class bound, and the incidence bound `2 Λ^4`. -/

@[expose] public section
namespace ChaosF.S7
open MeasureTheory Set Finset
open scoped ENNReal

variable {α : Type*} {N : ℕ}

/-- The endpoint of a pair selected by a Bool (`false` the first, `true` the second). -/
def mkr6pick (k : Bool) (p : Fin N × Fin N) : Fin N := if k then p.2 else p.1

/-- The labels occurring in some pair of `P`. -/
def mkr6End (P : Finset (Fin N × Fin N)) : Finset (Fin N) :=
  P.image Prod.fst ∪ P.image Prod.snd

/-- The coarse class of a label. -/
def mkr6Class (c : Fin N → Fin N) (y : Fin N) : Finset (Fin N) :=
  Finset.univ.filter (fun l => c l = c y)

/-- The six labels `p.1, p.2, wit p, l, l', wit q` of a pair of pairs, `l` being `q` at `bl`. -/
def mkr6tup (wit : Fin N × Fin N → Fin N) (bl : Bool) (p q : Fin N × Fin N) : Fin 6 → Fin N :=
  ![p.1, p.2, wit p, mkr6pick bl q, mkr6pick (!bl) q, wit q]

theorem mkr6_pick_class (c : Fin N → Fin N) (p : Fin N × Fin N) (hp : c p.2 = c p.1) (k : Bool) :
    c (mkr6pick k p) = c p.1 := by
  cases k <;> simp [mkr6pick, hp]

theorem mkr6_img_class (c : Fin N → Fin N) (wit : Fin N × Fin N → Fin N) (bl : Bool)
    (p q : Fin N × Fin N) (hp : c p.2 = c p.1 ∧ c (wit p) = c p.1)
    (hq : c q.2 = c q.1 ∧ c (wit q) = c q.1) (i : Fin N)
    (hi : i ∈ Finset.univ.image (mkr6tup wit bl p q)) : c p.1 = c i ∨ c q.1 = c i := by
  obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hi
  fin_cases k
  · exact Or.inl rfl
  · exact Or.inl hp.1.symm
  · exact Or.inl hp.2.symm
  · exact Or.inr (mkr6_pick_class c q hq.1 bl).symm
  · exact Or.inr (mkr6_pick_class c q hq.1 (!bl)).symm
  · exact Or.inr hq.2.symm

theorem mkr6_fiber_sum {β γ : Type*} [DecidableEq γ] (s : Finset β) (f : β → γ) (t : Finset γ)
    (g : γ → ℝ) (hg : ∀ y, 0 ≤ g y) (Λ : ℝ) (hmap : ∀ x ∈ s, f x ∈ t)
    (hfib : ∀ y ∈ t, (s.filter (fun x => f x = y)).card ≤ Λ) :
    ∑ x ∈ s, g (f x) ≤ Λ * ∑ y ∈ t, g y := by
  have h := Finset.sum_fiberwise_of_maps_to hmap (fun x => g (f x))
  beta_reduce at h
  rw [← h, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro y hy
  have hc : ∀ x ∈ s.filter (fun x => f x = y), g (f x) = g y :=
    fun x hx => by rw [(Finset.mem_filter.mp hx).2]
  rw [Finset.sum_congr rfl hc, Finset.sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (hfib y hy) (hg y)

theorem mkr6_pick_fiber (c : Fin N → Fin N) (P : Finset (Fin N × Fin N)) (Λ : ℝ) (hΛ : 0 ≤ Λ)
    (hP : ∀ p ∈ P, c p.2 = c p.1) (hcls : ∀ p ∈ P, (mkr6Class c p.1).card ≤ Λ)
    (k : Bool) (y : Fin N) : (P.filter (fun p => mkr6pick k p = y)).card ≤ Λ := by
  classical
  by_cases hne : ∃ p0 ∈ P, mkr6pick k p0 = y
  · obtain ⟨p0, hp0, hy⟩ := hne
    have h3 := mkr6_pick_class c p0 (hP p0 hp0) k
    have hcard : (P.filter (fun p => mkr6pick k p = y)).card ≤ (mkr6Class c p0.1).card := by
      apply Finset.card_le_card_of_injOn (fun p => mkr6pick (!k) p)
      · intro p hp
        have hp2 := Finset.mem_filter.mp (Finset.mem_coe.mp hp)
        rw [Finset.mem_coe, mkr6Class, Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        have h1 := mkr6_pick_class c p (hP p hp2.1) (!k)
        have h2 := mkr6_pick_class c p (hP p hp2.1) k
        show c (mkr6pick (!k) p) = c p0.1
        rw [h1, ← h2, hp2.2, ← hy]
        exact h3
      · intro p hp p' hp' heq
        have hp2 := Finset.mem_filter.mp (Finset.mem_coe.mp hp)
        have hp2' := Finset.mem_filter.mp (Finset.mem_coe.mp hp')
        have e1 : mkr6pick k p = mkr6pick k p' := by rw [hp2.2, hp2'.2]
        have heq' : mkr6pick (!k) p = mkr6pick (!k) p' := heq
        rcases p with ⟨a, b⟩
        rcases p' with ⟨a', b'⟩
        cases k <;> simp_all [mkr6pick]
    exact le_trans (by exact_mod_cast hcard) (hcls p0 hp0)
  · have : P.filter (fun p => mkr6pick k p = y) = ∅ :=
      Finset.filter_eq_empty_iff.mpr (fun p hp h => hne ⟨p, hp, h⟩)
    rw [this, Finset.card_empty]
    exact_mod_cast hΛ

theorem mkr6_class_count (c : Fin N → Fin N) (P : Finset (Fin N × Fin N)) (Λ : ℝ) (hΛ : 0 ≤ Λ)
    (hP : ∀ p ∈ P, c p.2 = c p.1) (hcls : ∀ p ∈ P, (mkr6Class c p.1).card ≤ Λ) (i : Fin N) :
    (P.filter (fun p => c p.1 = c i)).card ≤ Λ ^ 2 := by
  classical
  by_cases hne : ∃ p0 ∈ P, c p0.1 = c i
  · obtain ⟨p0, hp0, hc0⟩ := hne
    have hcl : ((mkr6Class c i).card : ℝ) ≤ Λ := by
      have : mkr6Class c i = mkr6Class c p0.1 := by unfold mkr6Class; rw [hc0]
      rw [this]; exact hcls p0 hp0
    have hmaps : ∀ p ∈ P.filter (fun p => c p.1 = c i), p.1 ∈ mkr6Class c i := by
      intro p hp
      simp only [Finset.mem_filter] at hp
      simp [mkr6Class, hp.2]
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    push_cast
    calc ∑ y ∈ mkr6Class c i, (((P.filter (fun p => c p.1 = c i)).filter (fun p => p.1 = y)).card : ℝ)
        ≤ ∑ _y ∈ mkr6Class c i, Λ := by
          apply Finset.sum_le_sum
          intro y _
          have h := mkr6_pick_fiber c P Λ hΛ hP hcls false y
          have hsub : ((P.filter (fun p => c p.1 = c i)).filter (fun p => p.1 = y)).card
              ≤ (P.filter (fun p => mkr6pick false p = y)).card := by
            apply Finset.card_le_card
            intro p hp
            have hp2 := Finset.mem_filter.mp hp
            exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hp2.1).1, by simpa [mkr6pick] using hp2.2⟩
          exact le_trans (by exact_mod_cast hsub) h
      _ = ((mkr6Class c i).card : ℝ) * Λ := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ Λ * Λ := mul_le_mul_of_nonneg_right hcl hΛ
      _ = Λ ^ 2 := by ring
  · have : P.filter (fun p => c p.1 = c i) = ∅ :=
      Finset.filter_eq_empty_iff.mpr (fun p hp h => hne ⟨p, hp, h⟩)
    rw [this, Finset.card_empty, Nat.cast_zero]
    positivity

theorem mkr6_inner_p (c : Fin N → Fin N) (P : Finset (Fin N × Fin N)) (Λ : ℝ) (hΛ : 0 ≤ Λ)
    (b : Fin N → Fin N → ℝ) (hb : ∀ x y, 0 ≤ b x y)
    (hP : ∀ p ∈ P, c p.2 = c p.1) (hcls : ∀ p ∈ P, (mkr6Class c p.1).card ≤ Λ)
    (hc1 : ∀ i ∈ mkr6End P, ∑ l ∈ Finset.univ.filter (fun l => c l ≠ c i), b i l ≤ Λ)
    (j bl : Bool) (p : Fin N × Fin N) (hp : p ∈ P) :
    ∑ q ∈ P.filter (fun q => c q.1 ≠ c p.1), b (mkr6pick j p) (mkr6pick bl q) ≤ Λ ^ 2 := by
  classical
  have hx : mkr6pick j p ∈ mkr6End P := by
    unfold mkr6End
    cases j
    · exact Finset.mem_union_left _ (Finset.mem_image_of_mem Prod.fst hp)
    · exact Finset.mem_union_right _ (Finset.mem_image_of_mem Prod.snd hp)
  have hpj : c (mkr6pick j p) = c p.1 := mkr6_pick_class c p (hP p hp) j
  have hcj : ∀ q ∈ P, c (mkr6pick bl q) = c q.1 := fun q hq => mkr6_pick_class c q (hP q hq) bl
  calc ∑ q ∈ P.filter (fun q => c q.1 ≠ c p.1), b (mkr6pick j p) (mkr6pick bl q)
      ≤ Λ * ∑ y ∈ Finset.univ.filter (fun l => c l ≠ c (mkr6pick j p)), b (mkr6pick j p) y := by
        refine mkr6_fiber_sum (P.filter (fun q => c q.1 ≠ c p.1)) (mkr6pick bl)
          (Finset.univ.filter (fun l => c l ≠ c (mkr6pick j p))) (fun y => b (mkr6pick j p) y)
          (fun y => hb _ _) Λ ?_ ?_
        · intro q hq
          have hq2 := Finset.mem_filter.mp hq
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, ?_⟩
          rw [hcj q hq2.1, hpj]
          exact hq2.2
        · intro y _
          have hh : ((P.filter (fun q => c q.1 ≠ c p.1)).filter (fun q => mkr6pick bl q = y)).card
              ≤ (P.filter (fun q => mkr6pick bl q = y)).card := by
            apply Finset.card_le_card
            intro q hq
            have hq2 := Finset.mem_filter.mp hq
            exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hq2.1).1, hq2.2⟩
          exact le_trans (by exact_mod_cast hh) (mkr6_pick_fiber c P Λ hΛ hP hcls bl y)
    _ ≤ Λ * Λ := mul_le_mul_of_nonneg_left (hc1 _ hx) hΛ
    _ = Λ ^ 2 := by ring

theorem mkr6_inner_q (c : Fin N → Fin N) (P : Finset (Fin N × Fin N)) (Λ : ℝ) (hΛ : 0 ≤ Λ)
    (b : Fin N → Fin N → ℝ) (hb : ∀ x y, 0 ≤ b x y)
    (hP : ∀ p ∈ P, c p.2 = c p.1) (hcls : ∀ p ∈ P, (mkr6Class c p.1).card ≤ Λ)
    (hc2 : ∀ l, ∑ i ∈ (mkr6End P).filter (fun i => c i ≠ c l), b i l ≤ Λ)
    (j bl : Bool) (q : Fin N × Fin N) (hq : q ∈ P) :
    ∑ p ∈ P.filter (fun p => c q.1 ≠ c p.1), b (mkr6pick j p) (mkr6pick bl q) ≤ Λ ^ 2 := by
  classical
  have hl : c (mkr6pick bl q) = c q.1 := mkr6_pick_class c q (hP q hq) bl
  calc ∑ p ∈ P.filter (fun p => c q.1 ≠ c p.1), b (mkr6pick j p) (mkr6pick bl q)
      ≤ Λ * ∑ y ∈ (mkr6End P).filter (fun i => c i ≠ c (mkr6pick bl q)), b y (mkr6pick bl q) := by
        refine mkr6_fiber_sum (P.filter (fun p => c q.1 ≠ c p.1)) (mkr6pick j)
          ((mkr6End P).filter (fun i => c i ≠ c (mkr6pick bl q)))
          (fun y => b y (mkr6pick bl q)) (fun y => hb _ _) Λ ?_ ?_
        · intro p hp
          have hp2 := Finset.mem_filter.mp hp
          rw [Finset.mem_filter]
          refine ⟨?_, ?_⟩
          · unfold mkr6End
            cases j
            · exact Finset.mem_union_left _ (Finset.mem_image_of_mem Prod.fst hp2.1)
            · exact Finset.mem_union_right _ (Finset.mem_image_of_mem Prod.snd hp2.1)
          · rw [mkr6_pick_class c p (hP p hp2.1) j, hl]
            exact Ne.symm hp2.2
        · intro y _
          have hh : ((P.filter (fun p => c q.1 ≠ c p.1)).filter (fun p => mkr6pick j p = y)).card
              ≤ (P.filter (fun p => mkr6pick j p = y)).card := by
            apply Finset.card_le_card
            intro p hp
            have hp2 := Finset.mem_filter.mp hp
            exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hp2.1).1, hp2.2⟩
          exact le_trans (by exact_mod_cast hh) (mkr6_pick_fiber c P Λ hΛ hP hcls j y)
    _ ≤ Λ * Λ := mul_le_mul_of_nonneg_left (hc2 _) hΛ
    _ = Λ ^ 2 := by ring

theorem mkr6_incid (c : Fin N → Fin N) (wit : Fin N × Fin N → Fin N)
    (P : Finset (Fin N × Fin N)) (Λ : ℝ) (hΛ : 0 ≤ Λ)
    (b : Fin N → Fin N → ℝ) (hb : ∀ x y, 0 ≤ b x y)
    (hP : ∀ p ∈ P, c p.2 = c p.1 ∧ c (wit p) = c p.1)
    (hcls : ∀ p ∈ P, (mkr6Class c p.1).card ≤ Λ)
    (hc1 : ∀ i ∈ mkr6End P, ∑ l ∈ Finset.univ.filter (fun l => c l ≠ c i), b i l ≤ Λ)
    (hc2 : ∀ l, ∑ i ∈ (mkr6End P).filter (fun i => c i ≠ c l), b i l ≤ Λ)
    (j bl : Bool) (i : Fin N) :
    ∑ p ∈ P, ∑ q ∈ P, (if c q.1 ≠ c p.1 ∧ i ∈ Finset.univ.image (mkr6tup wit bl p q)
      then b (mkr6pick j p) (mkr6pick bl q) else 0) ≤ 2 * Λ ^ 4 := by
  classical
  have hP1 : ∀ p ∈ P, c p.2 = c p.1 := fun p hp => (hP p hp).1
  have key : ∀ p ∈ P, ∀ q ∈ P,
      (if c q.1 ≠ c p.1 ∧ i ∈ Finset.univ.image (mkr6tup wit bl p q)
        then b (mkr6pick j p) (mkr6pick bl q) else 0) ≤
      (if c p.1 = c i then (if c q.1 ≠ c p.1 then b (mkr6pick j p) (mkr6pick bl q) else 0) else 0) +
      (if c q.1 = c i then (if c q.1 ≠ c p.1 then b (mkr6pick j p) (mkr6pick bl q) else 0) else 0) := by
    intro p hp q hq
    have hb' := hb (mkr6pick j p) (mkr6pick bl q)
    by_cases hA : c q.1 ≠ c p.1 ∧ i ∈ Finset.univ.image (mkr6tup wit bl p q)
    · rw [if_pos hA]
      rcases mkr6_img_class c wit bl p q (hP p hp) (hP q hq) i hA.2 with h | h
      · have h2 : ¬ (c q.1 = c i) := fun h' => hA.1 (h'.trans h.symm)
        rw [if_pos h, if_pos hA.1, if_neg h2]
        linarith
      · have h2 : ¬ (c p.1 = c i) := fun h' => hA.1 (h.trans h'.symm)
        rw [if_pos h, if_pos hA.1, if_neg h2]
        linarith
    · rw [if_neg hA]
      apply add_nonneg <;> split_ifs <;> linarith
  have h1 : ∑ p ∈ P, ∑ q ∈ P, (if c p.1 = c i then (if c q.1 ≠ c p.1 then b (mkr6pick j p) (mkr6pick bl q) else 0) else 0)
      ≤ ∑ p ∈ P, (if c p.1 = c i then Λ ^ 2 else 0) := by
    apply Finset.sum_le_sum
    intro p hp
    by_cases hpi : c p.1 = c i
    · rw [if_pos hpi]
      calc ∑ q ∈ P, (if c p.1 = c i then (if c q.1 ≠ c p.1 then b (mkr6pick j p) (mkr6pick bl q) else 0) else 0)
          = ∑ q ∈ P.filter (fun q => c q.1 ≠ c p.1), b (mkr6pick j p) (mkr6pick bl q) := by
            rw [Finset.sum_filter]
            exact Finset.sum_congr rfl (fun q _ => by rw [if_pos hpi])
        _ ≤ Λ ^ 2 := mkr6_inner_p c P Λ hΛ b hb hP1 hcls hc1 j bl p hp
    · simp [hpi]
  have h2 : ∑ p ∈ P, ∑ q ∈ P, (if c q.1 = c i then (if c q.1 ≠ c p.1 then b (mkr6pick j p) (mkr6pick bl q) else 0) else 0)
      ≤ ∑ q ∈ P, (if c q.1 = c i then Λ ^ 2 else 0) := by
    rw [Finset.sum_comm]
    apply Finset.sum_le_sum
    intro q hq
    by_cases hqi : c q.1 = c i
    · rw [if_pos hqi]
      calc ∑ p ∈ P, (if c q.1 = c i then (if c q.1 ≠ c p.1 then b (mkr6pick j p) (mkr6pick bl q) else 0) else 0)
          = ∑ p ∈ P.filter (fun p => c q.1 ≠ c p.1), b (mkr6pick j p) (mkr6pick bl q) := by
            rw [Finset.sum_filter]
            exact Finset.sum_congr rfl (fun p _ => by rw [if_pos hqi])
        _ ≤ Λ ^ 2 := mkr6_inner_q c P Λ hΛ b hb hP1 hcls hc2 j bl q hq
    · simp [hqi]
  have hc := mkr6_class_count c P Λ hΛ hP1 hcls i
  have e1 : ∑ p ∈ P, (if c p.1 = c i then Λ ^ 2 else 0)
      = ((P.filter (fun p => c p.1 = c i)).card : ℝ) * Λ ^ 2 := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have e2 : ∑ q ∈ P, (if c q.1 = c i then Λ ^ 2 else 0)
      = ((P.filter (fun q => c q.1 = c i)).card : ℝ) * Λ ^ 2 := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hc' : ((P.filter (fun p => c p.1 = c i)).card : ℝ) ≤ Λ ^ 2 := by exact_mod_cast hc
  calc ∑ p ∈ P, ∑ q ∈ P, (if c q.1 ≠ c p.1 ∧ i ∈ Finset.univ.image (mkr6tup wit bl p q)
        then b (mkr6pick j p) (mkr6pick bl q) else 0)
      ≤ ∑ p ∈ P, ∑ q ∈ P, ((if c p.1 = c i then (if c q.1 ≠ c p.1 then b (mkr6pick j p) (mkr6pick bl q) else 0) else 0) +
        (if c q.1 = c i then (if c q.1 ≠ c p.1 then b (mkr6pick j p) (mkr6pick bl q) else 0) else 0)) :=
        Finset.sum_le_sum fun p hp => Finset.sum_le_sum fun q hq => key p hp q hq
    _ = ∑ p ∈ P, ∑ q ∈ P, (if c p.1 = c i then (if c q.1 ≠ c p.1 then b (mkr6pick j p) (mkr6pick bl q) else 0) else 0) +
        ∑ p ∈ P, ∑ q ∈ P, (if c q.1 = c i then (if c q.1 ≠ c p.1 then b (mkr6pick j p) (mkr6pick bl q) else 0) else 0) := by
        simp only [Finset.sum_add_distrib]
    _ ≤ ((P.filter (fun p => c p.1 = c i)).card : ℝ) * Λ ^ 2 + ((P.filter (fun q => c q.1 = c i)).card : ℝ) * Λ ^ 2 := by
        rw [← e1]
        exact add_le_add h1 (e2 ▸ h2)
    _ ≤ Λ ^ 2 * Λ ^ 2 + Λ ^ 2 * Λ ^ 2 := by
        apply add_le_add <;> exact mul_le_mul_of_nonneg_right hc' (sq_nonneg Λ)
    _ = 2 * Λ ^ 4 := by ring

end ChaosF.S7
