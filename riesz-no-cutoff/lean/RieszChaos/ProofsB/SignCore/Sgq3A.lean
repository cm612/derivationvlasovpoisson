module

public import RieszChaos.ProofsB.SignCore.Sgq1

/-! # Q3 building blocks (prefix `sgq3a_`): the predicate `SgqGood` and the one-block
Schur identity. -/

@[expose] public section
namespace RieszChaos.ProofsB
open Set

variable {ι κ P : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {U : P → Set (ι × κ → ℝ)} {W : P → Finset ι → (ι × κ → ℝ) → ℝ} {β : P → ℝ}

/-- `g` is good at the block `f`: it is an order-zero class with the weight `β` on `{f}`,
plus, for each other block `k`, a class on `{f, k}` with the weight `1`, summed over `k`. -/
def SgqGood (β : P → ℝ) (U : P → Set (ι × κ → ℝ)) (W : P → Finset ι → (ι × κ → ℝ) → ℝ)
    (f : ι) (m : ℕ) (g : P → (ι × κ → ℝ) → ℝ) : Prop :=
  ∃ (c₀ : P → (ι × κ → ℝ) → ℝ) (c₁ : ι → P → (ι × κ → ℝ) → ℝ),
    SgqCl U W β m {f} c₀ ∧ (∀ k, k ≠ f → SgqCl U W (fun _ => 1) m {f, k} (c₁ k)) ∧
    ∀ p, ∀ x ∈ U p, g p x = c₀ p x + ∑ k ∈ Finset.univ.erase f, c₁ k p x

/-- Zero classes. -/
theorem sgq3a_zero (hU : ∀ p, IsOpen (U p)) {b : P → ℝ} {m : ℕ} {E : Finset ι} :
    SgqCl U W b m E (fun _ _ => (0 : ℝ)) := by
  induction m generalizing E with
  | zero => exact ⟨fun p => contDiffOn_const, 0, le_rfl, fun p x hx => by simp⟩
  | succ m ih =>
    refine ⟨⟨fun p => contDiffOn_const, 0, le_rfl, fun p x hx => by simp⟩, fun c => ?_⟩
    exact sgq0_congr hU (fun p x hx => by simp [sgqPd]) ih

/-- A class with weight at most `β` on a set containing `f` gives goodness. -/
theorem sgq3a_good_of_two (w : SgqWeight U W) {f : ι} {b : P → ℝ} {m : ℕ} {E : Finset ι}
    {g : P → (ι × κ → ℝ) → ℝ} (hfE : f ∈ E) (hb0 : ∀ p, 0 ≤ b p) (hb : ∀ p, b p ≤ β p)
    (h : SgqCl U W b m E g) : SgqGood β U W f m g := by
  have h1 : SgqCl U W b m {f} g :=
    sgq0_superset w hb0 (Finset.singleton_nonempty f) (Finset.singleton_subset_iff.2 hfE) h
  have h2 : SgqCl U W β m {f} g := sgq0_scale w hb h1
  exact ⟨g, fun _ _ => 0, h2, fun k _ => sgq3a_zero w.isOpen, fun p x _ => by simp⟩

/-- A class with weight at most `1` containing `f` and some other block `k` gives
goodness. -/
theorem sgq3a_good_of_one (w : SgqWeight U W) {f k : ι} {b : P → ℝ} {m : ℕ} {E : Finset ι}
    {g : P → (ι × κ → ℝ) → ℝ} (hfE : f ∈ E) (hkE : k ∈ E) (hkf : k ≠ f)
    (hb0 : ∀ p, 0 ≤ b p) (hb : ∀ p, b p ≤ 1) (h : SgqCl U W b m E g) :
    SgqGood β U W f m g := by
  have h1 : SgqCl U W b m {f, k} g :=
    sgq0_superset w hb0 ⟨f, by simp⟩ (Finset.insert_subset_iff.2
      ⟨hfE, Finset.singleton_subset_iff.2 hkE⟩) h
  have h2 : SgqCl U W (fun _ => 1) m {f, k} g := sgq0_scale w hb h1
  refine ⟨fun _ _ => 0, fun j p x => if j = k then g p x else 0, sgq3a_zero w.isOpen,
    fun j _ => ?_, fun p x _ => ?_⟩
  · by_cases hjk : j = k
    · subst hjk
      simp only [if_true]
      exact h2
    · simp only [hjk, if_false]
      exact sgq3a_zero w.isOpen
  · simp [Finset.sum_ite_eq', Finset.mem_erase, hkf]

theorem sgq3a_good_add (w : SgqWeight U W) {f : ι} {m : ℕ} {g h : P → (ι × κ → ℝ) → ℝ}
    (hg : SgqGood β U W f m g) (hh : SgqGood β U W f m h) :
    SgqGood β U W f m (fun p x => g p x + h p x) := by
  obtain ⟨c₀, c₁, h0, h1, he⟩ := hg
  obtain ⟨d₀, d₁, k0, k1, ke⟩ := hh
  refine ⟨fun p x => c₀ p x + d₀ p x, fun j p x => c₁ j p x + d₁ j p x,
    sgq0_add w.isOpen h0 k0, fun j hj => sgq0_add w.isOpen (h1 j hj) (k1 j hj),
    fun p x hx => ?_⟩
  beta_reduce
  rw [he p x hx, ke p x hx, Finset.sum_add_distrib]
  ring

theorem sgq3a_good_const (w : SgqWeight U W) {f : ι} {m : ℕ} (r : ℝ)
    {g : P → (ι × κ → ℝ) → ℝ} (hg : SgqGood β U W f m g) :
    SgqGood β U W f m (fun p x => r * g p x) := by
  obtain ⟨c₀, c₁, h0, h1, he⟩ := hg
  refine ⟨fun p x => r * c₀ p x, fun j p x => r * c₁ j p x,
    sgq0_const_mul w.isOpen r h0, fun j hj => sgq0_const_mul w.isOpen r (h1 j hj),
    fun p x hx => ?_⟩
  beta_reduce
  rw [he p x hx, mul_add, Finset.mul_sum]

theorem sgq3a_good_zero (w : SgqWeight U W) {f : ι} {m : ℕ} :
    SgqGood β U W f m (fun _ _ => (0 : ℝ)) :=
  ⟨fun _ _ => 0, fun _ _ => 0, sgq3a_zero w.isOpen, fun k _ => sgq3a_zero w.isOpen,
    fun p x _ => by simp⟩

theorem sgq3a_good_sum (w : SgqWeight U W) {γ : Type*} [DecidableEq γ] {f : ι} {m : ℕ}
    {s : Finset γ} {g : γ → P → (ι × κ → ℝ) → ℝ}
    (hs : ∀ y ∈ s, SgqGood β U W f m (g y)) :
    SgqGood β U W f m (fun p x => ∑ y ∈ s, g y p x) := by
  induction s using Finset.induction_on with
  | empty => simpa using sgq3a_good_zero w (f := f) (m := m)
  | @insert a s ha ih =>
    have e : (fun p x => ∑ y ∈ insert a s, g y p x)
        = fun p x => g a p x + ∑ y ∈ s, g y p x := by
      funext p x
      rw [Finset.sum_insert ha]
    rw [e]
    exact sgq3a_good_add w (hs a (Finset.mem_insert_self a s))
      (ih (fun y hy => hs y (Finset.mem_insert_of_mem hy)))

theorem sgq3a_good_congr {f : ι} {m : ℕ} {g g' : P → (ι × κ → ℝ) → ℝ}
    (hg : SgqGood β U W f m g) (hgg : ∀ p, ∀ x ∈ U p, g p x = g' p x) :
    SgqGood β U W f m g' := by
  obtain ⟨c₀, c₁, h0, h1, he⟩ := hg
  exact ⟨c₀, c₁, h0, h1, fun p x hx => (hgg p x hx).symm.trans (he p x hx)⟩

/-- A class times a good function is good. -/
theorem sgq3a_good_mul_cls (w : SgqWeight U W) {f : ι} {m : ℕ} {h g : P → (ι × κ → ℝ) → ℝ}
    {b : P → ℝ} {S : Finset ι} (hfS : f ∈ S) (hb0 : ∀ p, 0 ≤ b p) (hb : ∀ p, b p ≤ 1)
    (hβ0 : ∀ p, 0 ≤ β p) (hβ1 : ∀ p, β p ≤ 1)
    (hh : SgqCl U W b m S h) (hg : SgqGood β U W f m g) :
    SgqGood β U W f m (fun p x => h p x * g p x) := by
  obtain ⟨c₀, c₁, h0, h1, he⟩ := hg
  have P0 : SgqCl U W (fun p => b p * β p) m (S ∪ {f}) (fun p x => h p x * c₀ p x) :=
    sgq_mul w hb0 hβ0 (E₁ := S) (E₂ := {f}) ⟨f, by simp [hfS]⟩ hh h0
  have G0 : SgqGood β U W f m (fun p x => h p x * c₀ p x) :=
    sgq3a_good_of_two w (Finset.mem_union_right _ (Finset.mem_singleton_self f))
      (fun p => mul_nonneg (hb0 p) (hβ0 p))
      (fun p => mul_le_of_le_one_left (hβ0 p) (hb p)) P0
  have G1 : SgqGood β U W f m (fun p x => ∑ k ∈ Finset.univ.erase f, h p x * c₁ k p x) := by
    refine sgq3a_good_sum w (g := fun k p x => h p x * c₁ k p x) (fun k hk => ?_)
    have hkf : k ≠ f := Finset.ne_of_mem_erase hk
    have P1 : SgqCl U W (fun p => b p * 1) m (S ∪ {f, k})
        (fun p x => h p x * c₁ k p x) :=
      sgq_mul w hb0 (fun _ => zero_le_one) (E₁ := S) (E₂ := {f, k}) ⟨f, by simp [hfS]⟩
        hh (h1 k hkf)
    exact sgq3a_good_of_one w (Finset.mem_union_right _ (by simp))
      (Finset.mem_union_right _ (by simp)) hkf (fun p => mul_nonneg (hb0 p) zero_le_one)
      (fun p => by simpa using hb p) P1
  have G2 := sgq3a_good_add w G0 G1
  refine sgq3a_good_congr G2 (fun p x hx => ?_)
  beta_reduce
  rw [he p x hx, mul_add, Finset.mul_sum]

/-- A product of two good functions is good. -/
theorem sgq3a_good_mul_good (w : SgqWeight U W) {f : ι} {m : ℕ} {g h : P → (ι × κ → ℝ) → ℝ}
    (hβ0 : ∀ p, 0 ≤ β p) (hβ1 : ∀ p, β p ≤ 1)
    (hg : SgqGood β U W f m g) (hh : SgqGood β U W f m h) :
    SgqGood β U W f m (fun p x => g p x * h p x) := by
  obtain ⟨d₀, d₁, k0, k1, ke⟩ := hh
  have A0 : SgqGood β U W f m (fun p x => d₀ p x * g p x) :=
    sgq3a_good_mul_cls w (S := {f}) (b := β) (Finset.mem_singleton_self f)
      hβ0 hβ1 hβ0 hβ1 k0 hg
  have A1 : SgqGood β U W f m (fun p x => ∑ k ∈ Finset.univ.erase f, d₁ k p x * g p x) := by
    refine sgq3a_good_sum w (g := fun k p x => d₁ k p x * g p x) (fun k hk => ?_)
    have hkf : k ≠ f := Finset.ne_of_mem_erase hk
    exact sgq3a_good_mul_cls w (S := {f, k}) (b := fun _ => 1)
      (Finset.mem_insert_self f {k}) (fun _ => zero_le_one) (fun _ => le_rfl) hβ0 hβ1
      (k1 k hkf) hg
  have G2 := sgq3a_good_add w A0 A1
  refine sgq3a_good_congr G2 (fun p x hx => ?_)
  beta_reduce
  rw [ke p x hx, mul_comm (g p x), add_mul, Finset.sum_mul]

end RieszChaos.ProofsB
