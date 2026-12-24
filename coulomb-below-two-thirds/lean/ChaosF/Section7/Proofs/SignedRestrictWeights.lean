module
public import ChaosF.Section7.SignedDefs

@[expose] public section
namespace ChaosF.S7
open Set S6

/-- A nonnegative vertex budget on the entire oriented edge list gives
the same upper bound on each enumerated color. -/
theorem signed_restrict_nonneg_sum {X : Type*} [DecidableEq X] {n : ℕ}
    (E : Finset X) (M : Fin n → X) (hM : Function.Injective M)
    (hm : ∀ e, M e∈E) (f : X → ℝ) (hf : ∀ x∈E, 0 ≤ f x) :
    ∑ e, f (M e) ≤ ∑ x∈E, f x := by
  let E₀ := Finset.univ.image M
  have hE : E₀⊆E := by
    intro x hx
    obtain ⟨e,_,rfl⟩ := Finset.mem_image.mp hx
    exact hm e
  have he : (∑ e, f (M e)) = ∑ x∈E₀, f x := by
    exact (Finset.sum_image (fun _ _ _ _ h => hM h)).symm
  rw [he]
  exact Finset.sum_le_sum_of_subset_of_nonneg hE (fun x hx _ => hf x hx)

/-- Off-diagonal nonnegative budgets also restrict to a color: an
injective edge enumeration keeps the excluded diagonal exactly. -/
theorem signed_restrict_nonneg_pair_sum {X : Type*} [DecidableEq X] {n : ℕ}
    (E : Finset X) (M : Fin n → X) (hM : Function.Injective M)
    (hm : ∀ e, M e∈E) (f : X → X → ℝ) (hf : ∀ x∈E, ∀ y∈E.erase x, 0 ≤ f x y) :
    ∑ e, ∑ d∈Finset.univ.erase e, f (M e) (M d) ≤ ∑ x∈E, ∑ y∈E.erase x, f x y := by
  have inner (e : Fin n) : ∑ d∈Finset.univ.erase e, f (M e) (M d) ≤ ∑ y∈E.erase (M e), f (M e) y := by
    let T := (Finset.univ.erase e).image M
    have hT : T⊆E.erase (M e) := by
      intro y hy
      obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp hy
      exact Finset.mem_erase.mpr ⟨fun h => (Finset.mem_erase.mp hd).1 (hM h),hm d⟩
    rw [←Finset.sum_image (fun _ _ _ _ h => hM h)]
    exact Finset.sum_le_sum_of_subset_of_nonneg hT (fun y hy _ => hf (M e) (hm e) y hy)
  exact (Finset.sum_le_sum fun e _ => inner e).trans
    (signed_restrict_nonneg_sum E M hM hm _ (fun x hx => Finset.sum_nonneg (hf x hx)))

end ChaosF.S7
