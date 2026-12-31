module

public import RieszChaos.ProofsB.SignCore.Sgq4B1

@[expose] public section
namespace RieszChaos.ProofsB
open Set

variable {ι κ P : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {M : ℕ} {U : P → Set (ι × κ → ℝ)} {W : P → Finset ι → (ι × κ → ℝ) → ℝ} {β : P → ℝ}
  {A : P → (ι × κ → ℝ) → Matrix (ι × κ) (ι × κ) ℝ} {l : P → (ι × κ → ℝ) → ℝ}
variable {Δ : ι → P → (ι × κ → ℝ) → ℝ}

/-- A factor of a single block `{e}` that is not processed is `Δ e`. -/
theorem sgq4_fac_of_single {S : Finset ι} {m : ℕ} {E : Finset ι} {g : P → (ι × κ → ℝ) → ℝ}
    (h : Sgq4Fac U W β Δ S m E g) {e : ι} (hE : E = {e}) (he : e ∉ S) : g = Δ e := by
  unfold Sgq4Fac at h
  rcases h with ⟨h1, -⟩ | ⟨e', hE', -, hg⟩ | ⟨e', hE', hS, -⟩ | ⟨hc, -⟩
  · exact absurd (hE.symm.trans h1) (Finset.singleton_ne_empty e)
  · have : e' = e := Finset.singleton_inj.1 (hE'.symm.trans hE)
    subst this
    exact hg
  · have : e' = e := Finset.singleton_inj.1 (hE'.symm.trans hE)
    subst this
    exact absurd hS he
  · rw [hE, Finset.card_singleton] at hc
    omega

/-- A factor of an empty part is the constant `1`. -/
theorem sgq4_fac_of_empty {S : Finset ι} {m : ℕ} {g : P → (ι × κ → ℝ) → ℝ}
    (h : Sgq4Fac U W β Δ S m ∅ g) : g = fun _ _ => 1 := by
  unfold Sgq4Fac at h
  rcases h with ⟨-, hg⟩ | ⟨e', hE', -, -⟩ | ⟨e', hE', -, -⟩ | ⟨hc, -⟩
  · exact hg
  · exact absurd hE'.symm (Finset.singleton_ne_empty e')
  · exact absurd hE'.symm (Finset.singleton_ne_empty e')
  · simp at hc

/-- The derivative of a product: the term of the adjoint for one derivative. -/
theorem sgq4_B1 (w : SgqWeight U W) (d : SgqData M U W β A l) (hβ : ∀ p, 0 ≤ β p ∧ β p ≤ 1)
    (hΔ : SgqFactor M U W β Δ) {S : Finset ι} {m : ℕ} (hm : m + 2 ≤ M) {e : ι × κ}
    (he : e.1 ∉ S) {c : ι → ι} {g : ι → P → (ι × κ → ℝ) → ℝ}
    (h : ∀ r, Sgq4Fac U W β Δ S (m + 1) (sgq4Part c r) (g r)) (c' : ι × κ) (r1 : ι) :
    SgqSt U W β Δ (insert e.1 S) m
      (fun p x => (A p x)⁻¹ c' e * (∏ j ∈ Finset.univ.erase r1, g j p x) * sgqPd c' (g r1 p) x) := by
  obtain ⟨a, b⟩ := c'
  obtain ⟨R, hR⟩ : ∃ R : Finset ι, R = insert r1 (insert (c a) {c e.1}) := ⟨_, rfl⟩
  have hr1R : r1 ∈ R := by rw [hR]; exact Finset.mem_insert_self _ _
  have hs2R : c e.1 ∈ R := by
    rw [hR]; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  obtain ⟨F, hF⟩ : ∃ F : ι → P → (ι × κ → ℝ) → ℝ,
      F = fun j p x => if j = r1 then sgqPd (a, b) (g r1 p) x else g j p x := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E : ι → Finset ι,
      E = fun j => if j = r1 then insert a (sgq4Part c r1) else sgq4Part c j := ⟨_, rfl⟩
  obtain ⟨G, hG⟩ : ∃ G : P → (ι × κ → ℝ) → ℝ,
      G = fun p x => (A p x)⁻¹ (a, b) e * ∏ j ∈ R, F j p x := ⟨_, rfl⟩
  -- splitting of the product
  have hsd : Finset.univ.erase r1 \ R.erase r1 = Finset.univ \ R := by
    ext j
    by_cases hj : j = r1
    · subst hj
      simp [hr1R]
    · simp [Finset.mem_sdiff, Finset.mem_erase, hj]
  have hsplit : (fun p x => (A p x)⁻¹ (a, b) e * (∏ j ∈ Finset.univ.erase r1, g j p x) *
      sgqPd (a, b) (g r1 p) x) = (fun p x => G p x * ∏ j ∈ Finset.univ \ R, g j p x) := by
    funext p x
    have hF1 : ∏ j ∈ R, F j p x = sgqPd (a, b) (g r1 p) x * ∏ j ∈ R.erase r1, g j p x := by
      rw [← Finset.mul_prod_erase R (fun j => F j p x) hr1R]
      congr 1
      · rw [hF]; simp
      · apply Finset.prod_congr rfl
        intro j hj
        have hjr : j ≠ r1 := (Finset.mem_erase.1 hj).1
        rw [hF]; simp [hjr]
    have hsplit2 : ∏ j ∈ Finset.univ.erase r1, g j p x =
        (∏ j ∈ Finset.univ \ R, g j p x) * ∏ j ∈ R.erase r1, g j p x := by
      rw [← hsd, Finset.prod_sdiff (Finset.erase_subset_erase r1 (Finset.subset_univ R))]
    rw [hG]
    dsimp only
    rw [hF1, hsplit2]
    ring
  rw [hsplit]
  refine sgq4_merge hβ c h hs2R ?_
  have hEt : ∀ t, t ≠ r1 → E t = sgq4Part c t := by
    intro t ht
    rw [hE]
    simp [ht]
  have hEr : E r1 = insert a (sgq4Part c r1) := by
    rw [hE]
    simp
  have hpartne : ∀ t ∈ R, t ≠ r1 → (sgq4Part c t).Nonempty := by
    intro t ht htr
    rw [hR] at ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with h1 | h1 | h1
    · exact absurd h1 htr
    · exact ⟨a, by simp [sgq4Part, h1]⟩
    · exact ⟨e.1, by simp [sgq4Part, h1]⟩
  have hEinter : ∀ t ∈ R, (E t ∩ {a, e.1}).Nonempty := by
    intro t ht
    by_cases htr : t = r1
    · refine ⟨a, ?_⟩
      rw [htr, hEr]
      simp
    · obtain ⟨x, hx⟩ := hpartne t ht htr
      rw [hEt t htr]
      rw [hR] at ht
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with h1 | h1 | h1
      · exact absurd h1 htr
      · exact ⟨a, Finset.mem_inter.2 ⟨by simp [sgq4Part, h1], by simp⟩⟩
      · exact ⟨e.1, Finset.mem_inter.2 ⟨by simp [sgq4Part, h1], by simp⟩⟩
  have hA : SgqCl U W (fun _ => 1) m {a, e.1} (fun p x => (A p x)⁻¹ (a, b) e) :=
    sgq_inv w d m (by omega) (a, b) e
  have hFcl : ∀ t ∈ R, SgqCl U W (fun _ => 1) m (E t) (F t) := by
    intro t _
    by_cases htr : t = r1
    · rw [htr, hEr, hF]
      simp only [if_true]
      exact sgq4_deriv_cl w hβ hΔ (by omega) (h r1) (a, b)
    · rw [hEt t htr, hF]
      simp only [htr, if_false]
      exact sgq0_mono_m (sgq4_fac_cls w hβ hΔ (m := m + 1) (by omega) (h t) (hpartne t ‹_› htr))
  have hGX : SgqCl U W (fun _ => 1) m ({a, e.1} ∪ R.sup E) G := by
    have key := sgq4_prod_cl w R (B := {a, e.1}) (f₀ := fun p x => (A p x)⁻¹ (a, b) e)
      (b₀ := fun _ => 1) (fun _ => zero_le_one) (F := F) (E := E) (b := fun _ _ => 1)
      (fun _ _ => zero_le_one) hA hEinter hFcl
    rw [hG]
    exact sgq0_scale w (b' := fun _ => 1) (fun p => by simp) key
  have hT'sub : R.biUnion (sgq4Part c) ⊆ {a, e.1} ∪ R.sup E := by
    intro x hx
    obtain ⟨t, ht, hxt⟩ := Finset.mem_biUnion.1 hx
    apply Finset.mem_union_right
    have hEt' : sgq4Part c t ⊆ E t := by
      by_cases htr : t = r1
      · rw [htr, hEr]
        exact Finset.subset_insert _ _
      · rw [hEt t htr]
    exact (Finset.le_sup (f := E) ht : E t ≤ R.sup E) (hEt' hxt)
  have he1T : e.1 ∈ R.biUnion (sgq4Part c) :=
    Finset.mem_biUnion.2 ⟨c e.1, hs2R, by simp [sgq4Part]⟩
  have hsup : SgqCl U W (fun _ => 1) m (R.biUnion (sgq4Part c)) G :=
    sgq0_superset w (fun _ => zero_le_one) ⟨e.1, he1T⟩ hT'sub hGX
  by_cases hcard : 2 ≤ (R.biUnion (sgq4Part c)).card
  · exact Or.inr (Or.inr (Or.inr ⟨hcard, hsup⟩))
  · have hT1 : R.biUnion (sgq4Part c) = {e.1} := by
      apply Finset.eq_singleton_iff_unique_mem.2 ⟨he1T, ?_⟩
      intro x hx
      exact Finset.card_le_one.1 (by omega) x hx e.1 he1T
    have hae : a = e.1 := by
      have haT : a ∈ R.biUnion (sgq4Part c) :=
        Finset.mem_biUnion.2 ⟨c a, by rw [hR]; simp, by simp [sgq4Part]⟩
      rw [hT1] at haT
      simpa using haT
    subst hae
    rw [hT1]
    refine Or.inr (Or.inr (Or.inl ⟨e.1, rfl, Finset.mem_insert_self _ _, ?_⟩))
    by_cases hr : r1 = c e.1
    · have hpart : sgq4Part c r1 = {e.1} := by
        apply Finset.eq_singleton_iff_unique_mem.2 ⟨by rw [hr]; simp [sgq4Part], ?_⟩
        intro x hx
        have hxT : x ∈ R.biUnion (sgq4Part c) := Finset.mem_biUnion.2 ⟨r1, hr1R, hx⟩
        rw [hT1] at hxT
        simpa using hxT
      have hg1 : g r1 = Δ e.1 := sgq4_fac_of_single (h r1) hpart he
      have hRr : R = {r1} := by
        rw [hR, ← hr]
        simp
      have hGr : G = fun p x => (A p x)⁻¹ (e.1, b) e * sgqPd (e.1, b) (Δ e.1 p) x := by
        rw [hG, hRr]
        funext p x
        rw [Finset.prod_singleton, hF]
        simp only [if_true, hg1]
      have hA' : SgqCl U W (fun _ => 1) m {e.1} (fun p x => (A p x)⁻¹ (e.1, b) e) := by
        have := sgq_inv w d m (by omega) (e.1, b) e
        simpa using this
      have gain : SgqCl U W β m {e.1} (fun p => sgqPd (e.1, b) (Δ e.1 p)) :=
        hΔ.gain m (by omega) e.1 b
      have hpr := sgq_mul w (b₁ := fun _ => 1) (b₂ := β) (fun _ => zero_le_one)
        (fun p => (hβ p).1) ⟨e.1, by simp⟩ hA' gain
      rw [hGr]
      have := sgq0_scale w (b := fun p => 1 * β p) (b' := β) (fun p => by simp) hpr
      rw [Finset.union_self] at this
      exact this
    · have hpart : sgq4Part c r1 = ∅ := by
        apply Finset.eq_empty_of_forall_notMem
        intro x hx
        have hxT : x ∈ R.biUnion (sgq4Part c) := Finset.mem_biUnion.2 ⟨r1, hr1R, hx⟩
        rw [hT1, Finset.mem_singleton] at hxT
        have hcx : c e.1 = r1 := by
          rw [← hxT]
          exact (Finset.mem_filter.1 hx).2
        exact hr hcx.symm
      have hg1 : g r1 = fun _ _ => 1 := sgq4_fac_of_empty (hpart ▸ h r1)
      have hG0 : G = fun _ _ => 0 := by
        funext p x
        have h0 : F r1 p x = 0 := by
          rw [hF]
          simp only [if_true, hg1]
          simp [sgqPd]
        rw [hG]
        simp [Finset.prod_eq_zero (f := fun j => F j p x) hr1R h0]
      rw [hG0]
      exact sgq4_cl_zero β m {e.1}

end RieszChaos.ProofsB
