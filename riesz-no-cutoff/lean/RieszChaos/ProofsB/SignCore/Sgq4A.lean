module

public import RieszChaos.ProofsB.SignCore.Sgq3

@[expose] public section
namespace RieszChaos.ProofsB
open Set

variable {ι κ P : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {M : ℕ} {U : P → Set (ι × κ → ℝ)} {W : P → Finset ι → (ι × κ → ℝ) → ℝ} {β : P → ℝ}
  {A : P → (ι × κ → ℝ) → Matrix (ι × κ) (ι × κ) ℝ} {l : P → (ι × κ → ℝ) → ℝ}

/-- A partition is a labelling `c : ι → ι`; the part with the label `r`. -/
def sgq4Part (c : ι → ι) (r : ι) : Finset ι := Finset.univ.filter fun e => c e = r

/-- The factor of a part: `1` for the empty part; for a single block the untouched
`Δ e` before its integration by parts and a function with the gain `β` after it;
a function attached to the whole part otherwise. `S` is the set of processed blocks. -/
def Sgq4Fac (U : P → Set (ι × κ → ℝ)) (W : P → Finset ι → (ι × κ → ℝ) → ℝ) (β : P → ℝ)
    (Δ : ι → P → (ι × κ → ℝ) → ℝ) (S : Finset ι) (m : ℕ) (E : Finset ι)
    (g : P → (ι × κ → ℝ) → ℝ) : Prop :=
  (E = ∅ ∧ g = fun _ _ => 1) ∨ (∃ e, E = {e} ∧ e ∉ S ∧ g = Δ e) ∨
    (∃ e, E = {e} ∧ e ∈ S ∧ SgqCl U W β m {e} g) ∨
    (2 ≤ E.card ∧ SgqCl U W (fun _ => 1) m E g)

/-- Finite sums of products over the parts of labellings. -/
inductive SgqSt (U : P → Set (ι × κ → ℝ)) (W : P → Finset ι → (ι × κ → ℝ) → ℝ) (β : P → ℝ)
    (Δ : ι → P → (ι × κ → ℝ) → ℝ) (S : Finset ι) (m : ℕ) : (P → (ι × κ → ℝ) → ℝ) → Prop
  | zero : SgqSt U W β Δ S m (fun _ _ => 0)
  | term (c : ι → ι) (g : ι → P → (ι × κ → ℝ) → ℝ)
      (h : ∀ r, Sgq4Fac U W β Δ S m (sgq4Part c r) (g r)) :
      SgqSt U W β Δ S m (fun p x => ∏ r, g r p x)
  | add {φ ψ : P → (ι × κ → ℝ) → ℝ} : SgqSt U W β Δ S m φ → SgqSt U W β Δ S m ψ →
      SgqSt U W β Δ S m (fun p x => φ p x + ψ p x)
  | neg {φ : P → (ι × κ → ℝ) → ℝ} : SgqSt U W β Δ S m φ →
      SgqSt U W β Δ S m (fun p x => -φ p x)
  | congr {φ ψ : P → (ι × κ → ℝ) → ℝ} : SgqSt U W β Δ S m φ →
      (∀ p, ∀ x ∈ U p, ψ p x = φ p x) → SgqSt U W β Δ S m ψ

variable {Δ : ι → P → (ι × κ → ℝ) → ℝ}

/-- Smoothness of a function of the class `SgqCl`. -/
theorem sgq4_cl_smooth {b : P → ℝ} {m : ℕ} {E : Finset ι} {g : P → (ι × κ → ℝ) → ℝ}
    (h : SgqCl U W b m E g) (p : P) : ContDiffOn ℝ (⊤ : ℕ∞) (g p) (U p) := by
  cases m with
  | zero => exact h.1 p
  | succ m => exact h.1.1 p

/-- (a) The factors are smooth on `U`. -/
theorem sgq4_fac_smooth (hΔ : SgqFactor M U W β Δ) {S : Finset ι} {m : ℕ} {E : Finset ι}
    {g : P → (ι × κ → ℝ) → ℝ} (h : Sgq4Fac U W β Δ S m E g) (p : P) :
    ContDiffOn ℝ (⊤ : ℕ∞) (g p) (U p) := by
  unfold Sgq4Fac at h
  rcases h with ⟨-, rfl⟩ | ⟨e, -, -, rfl⟩ | ⟨e, -, -, hc⟩ | ⟨-, hc⟩
  · exact contDiffOn_const
  · exact (hΔ.cls 0 (Nat.zero_le _) e).1 p
  · exact sgq4_cl_smooth hc p
  · exact sgq4_cl_smooth hc p

/-- (b) A factor of a nonempty part is in the class with the scale 1. -/
theorem sgq4_fac_cls (w : SgqWeight U W) (hβ : ∀ p, 0 ≤ β p ∧ β p ≤ 1)
    (hΔ : SgqFactor M U W β Δ) {S : Finset ι} {m : ℕ} (hm : m ≤ M) {E : Finset ι}
    {g : P → (ι × κ → ℝ) → ℝ} (h : Sgq4Fac U W β Δ S m E g) (hE : E.Nonempty) :
    SgqCl U W (fun _ => 1) m E g := by
  unfold Sgq4Fac at h
  rcases h with ⟨rfl, -⟩ | ⟨e, rfl, -, rfl⟩ | ⟨e, rfl, -, hc⟩ | ⟨-, hc⟩
  · exact absurd hE (by simp)
  · exact hΔ.cls m hm e
  · exact sgq0_scale w (fun p => (hβ p).2) hc
  · exact hc

/-- (c) Fewer derivatives; an unchanged factor remains admissible after the block `e₀`
is processed, if it is not the factor of `{e₀}` alone. -/
theorem sgq4_fac_mono (hβ : ∀ p, 0 ≤ β p ∧ β p ≤ 1) {S : Finset ι} {m : ℕ} {E : Finset ι}
    {g : P → (ι × κ → ℝ) → ℝ} {e₀ : ι} (h : Sgq4Fac U W β Δ S (m + 1) E g) (hE : e₀ ∉ E) :
    Sgq4Fac U W β Δ (insert e₀ S) m E g := by
  unfold Sgq4Fac at h ⊢
  rcases h with ⟨rfl, rfl⟩ | ⟨e, rfl, he, rfl⟩ | ⟨e, rfl, he, hc⟩ | ⟨hcard, hc⟩
  · exact Or.inl ⟨rfl, rfl⟩
  · have hne : e ≠ e₀ := fun h => hE (by simp [h])
    refine Or.inr (Or.inl ⟨e, rfl, ?_, rfl⟩)
    exact fun h' => (Finset.mem_insert.1 h').elim (fun h'' => hne h'') he
  · exact Or.inr (Or.inr (Or.inl ⟨e, rfl, Finset.mem_insert_of_mem he, sgq0_mono_m hc⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨hcard, sgq0_mono_m hc⟩))

/-- (d) Relabelling: the labels in `R` are replaced by one of them, `r₀`. -/
theorem sgq4_part_merge (c : ι → ι) (R : Finset ι) {r₀ : ι} (hr : r₀ ∈ R) (r : ι) :
    sgq4Part (fun e => if c e ∈ R then r₀ else c e) r =
      if r = r₀ then R.biUnion (sgq4Part c) else if r ∈ R then ∅ else sgq4Part c r := by
  ext e
  by_cases hA : r = r₀
  · rw [if_pos hA]
    subst hA
    simp only [sgq4Part, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
    by_cases h1 : c e ∈ R
    · rw [if_pos h1]
      exact ⟨fun _ => ⟨c e, h1, rfl⟩, fun _ => rfl⟩
    · rw [if_neg h1]
      constructor
      · intro h
        exact absurd (by rw [h]; exact hr) h1
      · rintro ⟨a, ha, hca⟩
        exact absurd (by rw [hca]; exact ha) h1
  · rw [if_neg hA]
    by_cases hB : r ∈ R
    · rw [if_pos hB]
      simp only [Finset.notMem_empty, iff_false, sgq4Part, Finset.mem_filter, Finset.mem_univ, true_and]
      intro h
      by_cases h1 : c e ∈ R
      · rw [if_pos h1] at h
        exact hA h.symm
      · rw [if_neg h1] at h
        exact h1 (by rw [h]; exact hB)
    · rw [if_neg hB]
      simp only [sgq4Part, Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases h1 : c e ∈ R
      · rw [if_pos h1]
        constructor
        · intro h
          exact absurd h.symm hA
        · intro h2
          exact absurd (by rw [← h2]; exact h1) hB
      · rw [if_neg h1]

/-- (e) Merging. The labels of `R` (one of them `c e₀`) are merged; the new factor `G`
is given with its class. All the other factors are unchanged. -/
theorem sgq4_merge (hβ : ∀ p, 0 ≤ β p ∧ β p ≤ 1) {S : Finset ι} {m : ℕ} (c : ι → ι)
    {g : ι → P → (ι × κ → ℝ) → ℝ}
    (h : ∀ r, Sgq4Fac U W β Δ S (m + 1) (sgq4Part c r) (g r)) {e₀ : ι} {R : Finset ι}
    (hR : c e₀ ∈ R) {G : P → (ι × κ → ℝ) → ℝ}
    (hG : Sgq4Fac U W β Δ (insert e₀ S) m (R.biUnion (sgq4Part c)) G) :
    SgqSt U W β Δ (insert e₀ S) m (fun p x => G p x * ∏ r ∈ Finset.univ \ R, g r p x) := by
  have hfac : ∀ r, Sgq4Fac U W β Δ (insert e₀ S) m
      (sgq4Part (fun e => if c e ∈ R then c e₀ else c e) r)
      ((fun r => if r = c e₀ then G else if r ∈ R then (fun _ _ => (1 : ℝ)) else g r) r) := by
    intro r
    rw [sgq4_part_merge c R hR r]
    by_cases hr1 : r = c e₀
    · subst hr1
      simp only [if_true]
      exact hG
    · by_cases hr2 : r ∈ R
      · simp only [hr1, hr2, if_true, if_false]
        exact Or.inl ⟨rfl, rfl⟩
      · simp only [hr1, hr2, if_false]
        apply sgq4_fac_mono hβ (h r)
        intro hmem
        have hc : c e₀ = r := (Finset.mem_filter.1 hmem).2
        exact hr2 (by rw [← hc]; exact hR)
  have heq : (fun p x => G p x * ∏ r ∈ Finset.univ \ R, g r p x) =
      (fun p x => ∏ r, (fun r => if r = c e₀ then G else if r ∈ R then
        (fun _ _ => (1 : ℝ)) else g r) r p x) := by
    funext p x
    rw [← Finset.prod_sdiff (Finset.subset_univ R)]
    have h1 : ∏ r ∈ Finset.univ \ R, (fun r => if r = c e₀ then G else if r ∈ R then
        (fun _ _ => (1 : ℝ)) else g r) r p x = ∏ r ∈ Finset.univ \ R, g r p x :=
      Finset.prod_congr rfl (fun r hr => by
        have hne : r ≠ c e₀ := fun h => (Finset.mem_sdiff.1 hr).2 (h ▸ hR)
        simp [hne, (Finset.mem_sdiff.1 hr).2])
    have h2 : ∏ r ∈ R, (fun r => if r = c e₀ then G else if r ∈ R then
        (fun _ _ => (1 : ℝ)) else g r) r p x = G p x := by
      rw [Finset.prod_eq_single (c e₀)]
      · simp
      · intro r hr hne
        simp [hne, hr]
      · intro h
        exact absurd hR h
    rw [h1, h2, mul_comm]
  rw [heq]
  exact SgqSt.term _ _ hfac

end RieszChaos.ProofsB
