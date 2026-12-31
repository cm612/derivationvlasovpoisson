module

public import RieszChaos.ProofsB.SignCore.Sgq4A

/-! # Q4 (last lemma). The final bound (prefix `sgq4_`). -/

@[expose] public section
namespace RieszChaos.ProofsB
open Set

variable {ι κ P : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {M : ℕ} {U : P → Set (ι × κ → ℝ)} {W : P → Finset ι → (ι × κ → ℝ) → ℝ} {β : P → ℝ}
  {A : P → (ι × κ → ℝ) → Matrix (ι × κ) (ι × κ) ℝ} {l : P → (ι × κ → ℝ) → ℝ}
variable {Δ : ι → P → (ι × κ → ℝ) → ℝ}

/-- The factor of a part `E` with the weight `w = W p E x` and the scale `b = β p`. -/
def sgq4Fw (E : Finset ι) (b w : ℝ) : ℝ :=
  if E.Nonempty then (if E.card = 1 then b else w) else 1

theorem sgq4Fw_card1 {E : Finset ι} (h : E.card = 1) (b w : ℝ) : sgq4Fw E b w = b := by
  have hne : E.Nonempty := Finset.card_pos.1 (by omega)
  unfold sgq4Fw
  rw [if_pos hne, if_pos h]

theorem sgq4Fw_card2 {E : Finset ι} (h : 2 ≤ E.card) (b w : ℝ) : sgq4Fw E b w = w := by
  have hne : E.Nonempty := Finset.card_pos.1 (by omega)
  have h1 : E.card ≠ 1 := by omega
  unfold sgq4Fw
  rw [if_pos hne, if_neg h1]

theorem sgq4Fw_empty (b w : ℝ) : sgq4Fw (∅ : Finset ι) b w = 1 := by
  unfold sgq4Fw
  rw [if_neg Finset.not_nonempty_empty]

theorem sgq4Fw_nonneg {E : Finset ι} {b w : ℝ} (hb : 0 ≤ b) (hw : 0 ≤ w) :
    0 ≤ sgq4Fw E b w := by
  unfold sgq4Fw
  split_ifs
  · exact hb
  · exact hw
  · exact zero_le_one

/-- The bound of a class, in the form used below. -/
theorem sgq4c_cl_bound {b : P → ℝ} {m : ℕ} {E : Finset ι} {g : P → (ι × κ → ℝ) → ℝ}
    (h : SgqCl U W b m E g) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p, ∀ x ∈ U p, |g p x| ≤ C * b p * W p E x := by
  cases m with
  | zero => exact h.2
  | succ m => exact h.1.2

/-- Each factor of a term, with all the blocks processed, is bounded. -/
theorem sgq4c_fac_bound (w : SgqWeight U W) (hβ : ∀ p, 0 ≤ β p ∧ β p ≤ 1) {m : ℕ}
    {E : Finset ι} {g : P → (ι × κ → ℝ) → ℝ}
    (h : Sgq4Fac U W β Δ Finset.univ m E g) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p, ∀ x ∈ U p, |g p x| ≤ C * sgq4Fw E (β p) (W p E x) := by
  unfold Sgq4Fac at h
  rcases h with ⟨rfl, rfl⟩ | ⟨e, rfl, he, rfl⟩ | ⟨e, rfl, -, hc⟩ | ⟨hcard, hc⟩
  · refine ⟨1, zero_le_one, fun p x _ => ?_⟩
    rw [sgq4Fw_empty]
    simp
  · exact absurd (Finset.mem_univ e) he
  · obtain ⟨C, hC, hb⟩ := sgq4c_cl_bound hc
    refine ⟨C, hC, fun p x hx => ?_⟩
    have h1 := hb p x hx
    rw [w.one p e x hx, mul_one] at h1
    rw [sgq4Fw_card1 (Finset.card_singleton e)]
    exact h1
  · obtain ⟨C, hC, hb⟩ := sgq4c_cl_bound hc
    refine ⟨C, hC, fun p x hx => ?_⟩
    have h1 := hb p x hx
    simp only [mul_one] at h1
    rw [sgq4Fw_card2 hcard]
    exact h1

/-- The relation between parts and labels. -/
theorem sgq4_part_inj (c : ι → ι) {r r' : ι}
    (hr : r ∈ Finset.univ.filter fun r => (sgq4Part c r).Nonempty)
    (hr' : r' ∈ Finset.univ.filter fun r => (sgq4Part c r).Nonempty)
    (h : sgq4Part c r = sgq4Part c r') : r = r' := by
  obtain ⟨e, he⟩ := (Finset.mem_filter.1 hr).2
  have h1 : c e = r := (Finset.mem_filter.1 he).2
  have h2 : e ∈ sgq4Part c r' := by
    rw [← h]
    exact he
  have h3 : c e = r' := (Finset.mem_filter.1 h2).2
  exact h1.symm.trans h3

/-- The nonempty labels and the parts they give. -/
def sgq4Parts (c : ι → ι) : Finset (Finset ι) :=
  (Finset.univ.filter fun r => (sgq4Part c r).Nonempty).image (sgq4Part c)

theorem sgq4_parts_disj (c : ι → ι) : (sgq4Parts c : Set (Finset ι)).PairwiseDisjoint id := by
  intro E hE E' hE' hne
  unfold sgq4Parts at hE hE'
  obtain ⟨r, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hE)
  obtain ⟨r', -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hE')
  have hr : r ≠ r' := by
    rintro rfl
    exact hne rfl
  show Disjoint (sgq4Part c r) (sgq4Part c r')
  rw [Finset.disjoint_left]
  intro e h1 h2
  simp only [sgq4Part, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
  exact hr (h1.symm.trans h2)

theorem sgq4_parts_sup (c : ι → ι) : (sgq4Parts c).sup id = Finset.univ := by
  unfold sgq4Parts
  ext e
  simp only [Finset.mem_univ, iff_true]
  rw [Finset.mem_sup]
  exact ⟨sgq4Part c (c e),
    Finset.mem_image.2 ⟨c e, Finset.mem_filter.2 ⟨Finset.mem_univ _, ⟨e, by simp [sgq4Part]⟩⟩, rfl⟩,
    by simp [sgq4Part]⟩

theorem sgq4_parts_bot (c : ι → ι) : ⊥ ∉ sgq4Parts c := by
  unfold sgq4Parts
  intro h
  obtain ⟨r, hr, hrb⟩ := Finset.mem_image.1 h
  have hne := (Finset.mem_filter.1 hr).2
  rw [hrb] at hne
  simp at hne

/-- The labelling `c` as a partition of the blocks. -/
def sgq4Q (c : ι → ι) : Finpartition (Finset.univ : Finset ι) where
  parts := sgq4Parts c
  supIndep := Finset.supIndep_iff_pairwiseDisjoint.2 (sgq4_parts_disj c)
  sup_parts := sgq4_parts_sup c
  bot_notMem := sgq4_parts_bot c

theorem sgq4_prod_eq (c : ι → ι) (b : ℝ) (w : Finset ι → ℝ) :
    ∏ r, sgq4Fw (sgq4Part c r) b (w (sgq4Part c r)) =
      ∏ E ∈ (sgq4Q c).parts, (if E.card = 1 then b else w E) := by
  show _ = ∏ E ∈ sgq4Parts c, _
  unfold sgq4Parts
  rw [Finset.prod_image (fun r hr r' hr' h => sgq4_part_inj c hr hr' h), Finset.prod_filter]
  apply Finset.prod_congr rfl
  intro r _
  rfl

theorem sgq4_prod_le (w : SgqWeight U W) (hβ : ∀ p, 0 ≤ β p ∧ β p ≤ 1) (c : ι → ι)
    (p : P) (x : ι × κ → ℝ) :
    ∏ r, sgq4Fw (sgq4Part c r) (β p) (W p (sgq4Part c r) x) ≤
      sgqPrice (fun E => W p E x) (β p) := by
  rw [sgq4_prod_eq c (β p) (fun E => W p E x)]
  unfold sgqPrice
  exact Finset.single_le_sum
    (f := fun Q : Finpartition (Finset.univ : Finset ι) =>
      ∏ E ∈ Q.parts, if E.card = 1 then β p else W p E x)
    (fun Q _ => Finset.prod_nonneg fun E _ => by
      split_ifs
      exacts [(hβ p).1, w.nonneg p E x]) (Finset.mem_univ (sgq4Q c))

/-- (g) The final bound, when all the blocks are processed. -/
theorem sgq4_final (w : SgqWeight U W) (hβ : ∀ p, 0 ≤ β p ∧ β p ≤ 1) {m : ℕ}
    {φ : P → (ι × κ → ℝ) → ℝ} (hφ : SgqSt U W β Δ Finset.univ m φ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p, ∀ x ∈ U p, |φ p x| ≤ C * sgqPrice (fun E => W p E x) (β p) := by
  induction hφ with
  | zero =>
    exact ⟨0, le_rfl, fun p x _ => by simp⟩
  | term c g h =>
    have hb : ∀ r, ∃ C : ℝ, 0 ≤ C ∧ ∀ p, ∀ x ∈ U p,
        |g r p x| ≤ C * sgq4Fw (sgq4Part c r) (β p) (W p (sgq4Part c r) x) :=
      fun r => sgq4c_fac_bound w hβ (h r)
    choose C hC0 hCb using hb
    refine ⟨∏ r, C r, Finset.prod_nonneg (fun r _ => hC0 r), fun p x hx => ?_⟩
    dsimp only
    rw [Finset.abs_prod]
    have h1 : ∏ r, |g r p x| ≤
        ∏ r, C r * sgq4Fw (sgq4Part c r) (β p) (W p (sgq4Part c r) x) :=
      Finset.prod_le_prod₀ (fun r _ => abs_nonneg _) (fun r _ => hCb r p x hx)
    rw [Finset.prod_mul_distrib] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left (sgq4_prod_le w hβ c p x)
      (Finset.prod_nonneg (fun r _ => hC0 r)))
  | add h1 h2 ih1 ih2 =>
    obtain ⟨C1, hC1, b1⟩ := ih1
    obtain ⟨C2, hC2, b2⟩ := ih2
    refine ⟨C1 + C2, by linarith, fun p x hx => ?_⟩
    dsimp only
    have hS : 0 ≤ sgqPrice (fun E => W p E x) (β p) := by
      unfold sgqPrice
      exact Finset.sum_nonneg fun Q _ => Finset.prod_nonneg fun E _ => by
        split_ifs
        exacts [(hβ p).1, w.nonneg p E x]
    calc |_ + _| ≤ |_| + |_| := abs_add_le _ _
      _ ≤ C1 * sgqPrice (fun E => W p E x) (β p) + C2 * sgqPrice (fun E => W p E x) (β p) :=
          add_le_add (b1 p x hx) (b2 p x hx)
      _ = (C1 + C2) * sgqPrice (fun E => W p E x) (β p) := by ring
  | neg h ih =>
    obtain ⟨C, hC, b⟩ := ih
    refine ⟨C, hC, fun p x hx => ?_⟩
    dsimp only
    rw [abs_neg]
    exact b p x hx
  | congr h hψ ih =>
    obtain ⟨C, hC, b⟩ := ih
    refine ⟨C, hC, fun p x hx => ?_⟩
    rw [hψ p x hx]
    exact b p x hx

end RieszChaos.ProofsB
