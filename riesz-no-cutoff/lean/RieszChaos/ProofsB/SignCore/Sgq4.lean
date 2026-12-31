module

public import RieszChaos.ProofsB.SignCore.Sgq4B5
public import RieszChaos.ProofsB.SignCore.Sgq4C

@[expose] public section
namespace RieszChaos.ProofsB
open Set

variable {ι κ P : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {M : ℕ} {U : P → Set (ι × κ → ℝ)} {W : P → Finset ι → (ι × κ → ℝ) → ℝ} {β : P → ℝ}
  {A : P → (ι × κ → ℝ) → Matrix (ι × κ) (ι × κ) ℝ} {l : P → (ι × κ → ℝ) → ℝ}

/-- Q4 step: one adjoint. -/
theorem sgq4_step (w : SgqWeight U W) (d : SgqData M U W β A l)
    {Δ : ι → P → (ι × κ → ℝ) → ℝ} (hΔ : SgqFactor M U W β Δ)
    {S : Finset ι} {m : ℕ} (hm : m + 2 ≤ M) {e : ι × κ} (he : e.1 ∉ S)
    {φ : P → (ι × κ → ℝ) → ℝ} (hφ : SgqSt U W β Δ S (m + 1) φ) :
    SgqSt U W β Δ (insert e.1 S) m (fun p => sgqAdj (A p) (l p) e (φ p)) := by
  obtain ⟨ψ, hs, hψ⟩ := sgq4_adj_st w d d.beta hΔ hm he hφ
  exact SgqSt.congr hs (fun p x hx => (hψ p x hx).symm)

/-- The induction over the list of the adjoints. -/
theorem sgq4_list {Δ : ι → P → (ι × κ → ℝ) → ℝ} (w : SgqWeight U W) (d : SgqData M U W β A l)
    (hΔ : SgqFactor M U W β Δ) : ∀ (es : List (ι × κ)) (S : Finset ι)
    (φ : P → (ι × κ → ℝ) → ℝ) (m : ℕ), (es.map Prod.fst).Nodup →
      (∀ e ∈ es, e.1 ∉ S) → es.length + 1 ≤ m → m + 1 ≤ M →
      SgqSt U W β Δ S m φ →
      ∃ ψ : P → (ι × κ → ℝ) → ℝ,
        SgqSt U W β Δ (S ∪ (es.map Prod.fst).toFinset) (m - es.length) ψ ∧
        ∀ p, ∀ x ∈ U p, ψ p x = sgqAdjs (A p) (l p) es (φ p) x := by
  intro es
  induction es with
  | nil =>
    intro S φ m _ _ _ _ hφ
    refine ⟨φ, ?_, fun p x _ => rfl⟩
    simpa using hφ
  | cons e es ih =>
    intro S φ m hnd hdis hlen hM hφ
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    have hnd' : (es.map Prod.fst).Nodup := by
      simp only [List.map_cons, List.nodup_cons] at hnd
      exact hnd.2
    have he : e.1 ∉ S := hdis e (List.mem_cons_self)
    have hstep := sgq4_step w d hΔ (m := k) (by omega) he hφ
    have hdis' : ∀ e' ∈ es, e'.1 ∉ insert e.1 S := by
      intro e' he' hmem
      rcases Finset.mem_insert.1 hmem with h1 | h1
      · simp only [List.map_cons, List.nodup_cons] at hnd
        exact hnd.1 (List.mem_map.2 ⟨e', he', h1⟩)
      · exact hdis e' (List.mem_cons_of_mem _ he') h1
    obtain ⟨ψ, hs, hψ⟩ := ih (insert e.1 S) (fun p => sgqAdj (A p) (l p) e (φ p)) k hnd'
      hdis' (by simp at hlen; omega) (by omega) hstep
    refine ⟨ψ, ?_, fun p x hx => ?_⟩
    · have hset : insert e.1 S ∪ (es.map Prod.fst).toFinset =
          S ∪ ((e :: es).map Prod.fst).toFinset := by
        ext i
        simp only [Finset.mem_union, Finset.mem_insert, List.toFinset_cons, List.map_cons,
          List.mem_toFinset, List.mem_cons]
        tauto
      rw [hset] at hs
      rw [List.length_cons, show k + 1 - (es.length + 1) = k - es.length by omega]
      exact hs
    · rw [hψ p x hx]
      rfl

/-- Q4. The accounting. -/
theorem sgq_account (w : SgqWeight U W) (d : SgqData M U W β A l)
    {Δ : ι → P → (ι × κ → ℝ) → ℝ} (hΔ : SgqFactor M U W β Δ)
    (es : List (ι × κ)) (hnd : (es.map Prod.fst).Nodup) (hall : ∀ e, e ∈ es.map Prod.fst)
    (hM : es.length + 2 ≤ M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p, ∀ x ∈ U p,
      |sgqAdjs (A p) (l p) es (fun y => ∏ e, Δ e p y) x|
        ≤ C * sgqPrice (fun E => W p E x) (β p) := by
  have hrow : ∀ r : ι, sgq4Part (id : ι → ι) r = {r} := by
    intro r
    ext i
    simp [sgq4Part, eq_comm]
  have h0 : SgqSt U W β Δ ∅ (es.length + 1) (fun p y => ∏ e, Δ e p y) := by
    refine SgqSt.term (id : ι → ι) (fun r => Δ r) (fun r => ?_)
    rw [hrow r]
    exact Or.inr (Or.inl ⟨r, rfl, by simp, rfl⟩)
  obtain ⟨ψ, hs, hψ⟩ := sgq4_list w d hΔ es ∅ _ (es.length + 1) hnd (by simp)
    (by omega) (by omega) h0
  have hset : (∅ : Finset ι) ∪ (es.map Prod.fst).toFinset = Finset.univ := by
    ext i
    simp only [Finset.empty_union, List.mem_toFinset, Finset.mem_univ, iff_true]
    exact hall i
  rw [hset] at hs
  obtain ⟨C, hC, hb⟩ := sgq4_final w d.beta hs
  refine ⟨C, hC, fun p x hx => ?_⟩
  have := hb p x hx
  rw [hψ p x hx] at this
  exact this

end RieszChaos.ProofsB
