module

public import RieszChaos.ProofsB.SignCore.Sgq4B2

@[expose] public section
namespace RieszChaos.ProofsB
open Set

variable {ι κ P : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {M : ℕ} {U : P → Set (ι × κ → ℝ)} {W : P → Finset ι → (ι × κ → ℝ) → ℝ} {β : P → ℝ}
  {A : P → (ι × κ → ℝ) → Matrix (ι × κ) (ι × κ) ℝ} {l : P → (ι × κ → ℝ) → ℝ}
variable {Δ : ι → P → (ι × κ → ℝ) → ℝ}

/-- Finite sums of functions of `SgqSt`. -/
theorem sgq4_sum {ι' : Type*} [DecidableEq ι'] {S : Finset ι} {m : ℕ} (s : Finset ι')
    {f : ι' → P → (ι × κ → ℝ) → ℝ} :
    (∀ i ∈ s, SgqSt U W β Δ S m (f i)) →
      SgqSt U W β Δ S m (fun p x => ∑ i ∈ s, f i p x) := by
  induction s using Finset.induction_on with
  | empty =>
    intro _
    simp only [Finset.sum_empty]
    exact SgqSt.zero
  | @insert a s ha ih =>
    intro h
    simp only [Finset.sum_insert ha]
    exact SgqSt.add (h a (Finset.mem_insert_self a s))
      (ih (fun i hi => h i (Finset.mem_insert_of_mem hi)))

/-- The zero-order term with the own block `e` and the factor of its part. -/
theorem sgq4_T2 (w : SgqWeight U W) (hβ : ∀ p, 0 ≤ β p ∧ β p ≤ 1)
    (hΔ : SgqFactor M U W β Δ) {S : Finset ι} {m : ℕ} (hm : m + 2 ≤ M) {e : ι × κ}
    (he : e.1 ∉ S) {c : ι → ι} {g : ι → P → (ι × κ → ℝ) → ℝ}
    (h : ∀ r, Sgq4Fac U W β Δ S (m + 1) (sgq4Part c r) (g r))
    {c₀ : P → (ι × κ → ℝ) → ℝ} (hc₀ : SgqCl U W β m {e.1} c₀) :
    SgqSt U W β Δ (insert e.1 S) m (fun p x => c₀ p x * ∏ r, g r p x) := by
  have hR : c e.1 ∈ ({c e.1} : Finset ι) := Finset.mem_singleton_self _
  have hne : (sgq4Part c (c e.1)).Nonempty := ⟨e.1, by simp [sgq4Part]⟩
  have hfac : SgqCl U W (fun _ => 1) m (sgq4Part c (c e.1)) (g (c e.1)) :=
    sgq0_mono_m (sgq4_fac_cls w hβ hΔ (m := m + 1) (by omega) (h _) hne)
  have hpr := sgq_mul w (b₁ := β) (b₂ := fun _ => 1) (fun p => (hβ p).1)
    (fun _ => zero_le_one) (E₁ := {e.1}) (E₂ := sgq4Part c (c e.1))
    ⟨e.1, by simp [sgq4Part]⟩ hc₀ hfac
  have hG : Sgq4Fac U W β Δ (insert e.1 S) m (({c e.1} : Finset ι).biUnion (sgq4Part c))
      (fun p x => c₀ p x * g (c e.1) p x) := by
    rw [Finset.singleton_biUnion]
    by_cases hc : (sgq4Part c (c e.1)).card = 1
    · obtain ⟨a, ha⟩ := Finset.card_eq_one.1 hc
      have hpart : sgq4Part c (c e.1) = {e.1} := by
        rw [ha]
        have : e.1 ∈ ({a} : Finset ι) := by
          rw [← ha]
          exact Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩
        rw [Finset.mem_singleton] at this
        rw [this]
      refine Or.inr (Or.inr (Or.inl ⟨e.1, hpart, Finset.mem_insert_self _ _, ?_⟩))
      rw [hpart, Finset.union_self] at hpr
      exact sgq0_scale w (fun p => by simp) hpr
    · have h2 : 2 ≤ (sgq4Part c (c e.1)).card := by
        have := Finset.card_pos.2 hne
        omega
      refine Or.inr (Or.inr (Or.inr ⟨h2, ?_⟩))
      exact sgq0_superset w (fun _ => zero_le_one) hne Finset.subset_union_right
        (sgq0_scale w (fun p => by rw [mul_one]; exact (hβ p).2) hpr)
  have hid : (fun p x => c₀ p x * ∏ r, g r p x) =
      (fun p x => (fun p x => c₀ p x * g (c e.1) p x) p x *
        ∏ r ∈ Finset.univ \ {c e.1}, g r p x) := by
    funext p x
    rw [← Finset.prod_sdiff (Finset.subset_univ ({c e.1} : Finset ι)), Finset.prod_singleton]
    ring
  rw [hid]
  exact sgq4_merge hβ c h hR hG

/-- The zero-order term with a block `k` joined to the own block `e`. -/
theorem sgq4_T3 (w : SgqWeight U W) (hβ : ∀ p, 0 ≤ β p ∧ β p ≤ 1)
    (hΔ : SgqFactor M U W β Δ) {S : Finset ι} {m : ℕ} (hm : m + 2 ≤ M) {e : ι × κ}
    (he : e.1 ∉ S) {c : ι → ι} {g : ι → P → (ι × κ → ℝ) → ℝ}
    (h : ∀ r, Sgq4Fac U W β Δ S (m + 1) (sgq4Part c r) (g r))
    {k : ι} {c₁ : P → (ι × κ → ℝ) → ℝ} (hk : k ≠ e.1)
    (hc₁ : SgqCl U W (fun _ => 1) m {e.1, k} c₁) :
    SgqSt U W β Δ (insert e.1 S) m (fun p x => c₁ p x * ∏ r, g r p x) := by
  obtain ⟨R, hR⟩ : ∃ R : Finset ι, R = {c e.1, c k} := ⟨_, rfl⟩
  have hR1 : c e.1 ∈ R := by rw [hR]; simp
  have hRk : c k ∈ R := by rw [hR]; simp
  have hE : ∀ t ∈ R, (sgq4Part c t ∩ {e.1, k}).Nonempty := by
    intro t ht
    rw [hR] at ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with h1 | h1
    · exact ⟨e.1, Finset.mem_inter.2 ⟨by simp [sgq4Part, h1], by simp⟩⟩
    · exact ⟨k, Finset.mem_inter.2 ⟨by simp [sgq4Part, h1], by simp⟩⟩
  have hF : ∀ t ∈ R, SgqCl U W (fun _ => 1) m (sgq4Part c t) (g t) := by
    intro t ht
    obtain ⟨x, hx⟩ := hE t ht
    exact sgq0_mono_m (sgq4_fac_cls w hβ hΔ (m := m + 1) (by omega) (h t) ⟨x, (Finset.mem_inter.1 hx).1⟩)
  have key := sgq4_prod_cl w R (B := {e.1, k}) (f₀ := c₁) (b₀ := fun _ => 1)
    (fun _ => zero_le_one) (F := g) (E := sgq4Part c) (b := fun _ _ => 1)
    (fun _ _ => zero_le_one) hc₁ hE hF
  have hsub : R.biUnion (sgq4Part c) ⊆ {e.1, k} ∪ R.sup (sgq4Part c) := by
    intro x hx
    obtain ⟨t, ht, hxt⟩ := Finset.mem_biUnion.1 hx
    exact Finset.mem_union_right _
      ((Finset.le_sup (f := sgq4Part c) ht : sgq4Part c t ≤ R.sup (sgq4Part c)) hxt)
  have hsc := sgq0_scale w (b' := fun _ => 1) (fun p => by simp) key
  have he1 : e.1 ∈ R.biUnion (sgq4Part c) :=
    Finset.mem_biUnion.2 ⟨c e.1, hR1, by simp [sgq4Part]⟩
  have hk1 : k ∈ R.biUnion (sgq4Part c) :=
    Finset.mem_biUnion.2 ⟨c k, hRk, by simp [sgq4Part]⟩
  have hcard := Finset.one_lt_card.2 ⟨e.1, he1, k, hk1, hk.symm⟩
  have hT' : SgqCl U W (fun _ => 1) m (R.biUnion (sgq4Part c))
      (fun p x => c₁ p x * ∏ t ∈ R, g t p x) :=
    sgq0_superset w (fun _ => zero_le_one) ⟨e.1, he1⟩ hsub hsc
  have hG : Sgq4Fac U W β Δ (insert e.1 S) m (R.biUnion (sgq4Part c))
      (fun p x => c₁ p x * ∏ t ∈ R, g t p x) :=
    Or.inr (Or.inr (Or.inr ⟨by omega, hT'⟩))
  have hid : (fun p x => c₁ p x * ∏ r, g r p x) =
      (fun p x => (fun p x => c₁ p x * ∏ t ∈ R, g t p x) p x *
        ∏ r ∈ Finset.univ \ R, g r p x) := by
    funext p x
    rw [← Finset.prod_sdiff (Finset.subset_univ R)]
    ring
  rw [hid]
  exact sgq4_merge hβ c h hR1 hG

end RieszChaos.ProofsB
