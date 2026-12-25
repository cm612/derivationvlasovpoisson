module

public import ChaosF.Section9.Proofs.LngCMulti
public import ChaosF.Section9.Proofs.LngCFlatten

/-! Assemble the local weighted tube estimates into one list. -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory Set Classical
open scoped BigOperators

/-- Local estimates on every slab give a single finite weighted list for all requested intervals. -/
theorem lngC_assemble {I α : Type} {a t M : ℝ} (ha : 0 < a) (t₁ t₂ : I → ℝ)
    (ht : ∀ i, 0 ≤ t₁ i ∧ t₁ i ≤ t₂ i ∧ t₂ i ≤ t) (f : I → ℝ → ℝ)
    (hf : ∀ i, IntegrableOn (f i) (Ioc 0 t)) (hf₀ : ∀ i, ∀ u ∈ Ioc 0 t, 0 ≤ f i u)
    (n : Fin (lngC_slabCount t a) → ℕ) (τ : ∀ j, Fin (n j) → α) (w : ∀ j, Fin (n j) → ℝ)
    (Ok : α → Prop) (Hit : I → α → ℝ → Prop)
    (hok : ∀ j e, 0 ≤ w j e ∧ Ok (τ j e)) (hm : ∑ j, ∑ e, w j e ≤ M)
    (g : ∀ _i : I, ∀ j, Fin (n j) → ℝ → ℝ)
    (hg : ∀ i j e, IntegrableOn (g i j e) (Ioc 0 t))
    (hn : ∀ i j e, ∀ u ∈ Ioc 0 t, 0 ≤ g i j e u)
    (hcap : ∀ i (j : Fin (lngC_slabCount t a)) e,
      (∫ u in (j.val : ℝ) * a..min t ((j.val : ℝ) * a + a), g i j e u) ≤ w j e)
    (hloc : ∀ i (j : Fin (lngC_slabCount t a)),
      ∀ u ∈ Ioc ((j.val : ℝ) * a) (min t ((j.val : ℝ) * a + a)),
        u ∈ Ioc (t₁ i) (t₂ i) → f i u ≤ ∑ e, g i j e u ∧ ∀ e, 0 < g i j e u → Hit i (τ j e) u) :
    ∃ (k : ℕ) (τ' : Fin k → α) (ω' : Fin k → ℝ), (∀ e, 0 ≤ ω' e ∧ Ok (τ' e)) ∧
      (∑ e, ω' e) ≤ M ∧ ∀ i, (∫ u in t₁ i..t₂ i, f i u) ≤
        ∑ e ∈ Finset.univ.filter (fun e => ∃ u ∈ Icc (t₁ i) (t₂ i), Hit i (τ' e) u), ω' e := by
  apply lngC_flatten n τ w Ok (fun i e => ∃ u ∈ Icc (t₁ i) (t₂ i), Hit i e u)
    (fun i => ∫ u in t₁ i..t₂ i, f i u) M hok hm
  intro i
  obtain ⟨h₁, h₁₂, h₂⟩ := ht i
  refine (lngC_multi ha h₁ h₁₂ h₂ (f i) (hf i) (hf₀ i) n (g i)
    (fun j e u => Hit i (τ j e) u) w (hg i) (hn i) (hcap i) (hloc i)).trans ?_
  refine Finset.sum_le_sum fun j _ => ?_
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun e _ _ => (hok j e).1)
  intro e he
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
  obtain ⟨u, hu, _, hhit⟩ := he
  exact ⟨u, hu, hhit⟩

end ChaosF.Proofs
