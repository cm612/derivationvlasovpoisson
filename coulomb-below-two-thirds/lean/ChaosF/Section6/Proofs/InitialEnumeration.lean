module
public import ChaosF.Section6.PredDefs
public import ChaosF.MathlibImports

@[expose] public section
namespace ChaosF.Proofs
open Set Finset ChaosF.S6 Classical
set_option backward.isDefEq.respectTransparency false

/-- Reindex the finite unordered edges of a colour as a matching on Fin. -/
theorem initial_enumerate {N : ℕ} (U : Finset (Fin N × Fin N))
    (hne : ∀ e ∈ U, e.1 ≠ e.2)
    (hdis : ∀ e ∈ U, ∀ f ∈ U, e ≠ f →
      e.1 ≠ f.1 ∧ e.1 ≠ f.2 ∧ e.2 ≠ f.1 ∧ e.2 ≠ f.2) :
    ∃ M : Fin U.card → Fin N × Fin N, IsMatching M ∧
      (∀ e, M e ∈ U) ∧
      ∀ W : Fin N × Fin N → ℝ, ∑ e, W (M e) = ∑ e ∈ U, W e := by
  classical
  let E : Fin U.card ≃ U := (Fintype.equivFinOfCardEq (by simp)).symm
  let M := fun e => (E e).val
  have hmem (e : Fin U.card) : M e ∈ U := (E e).property
  have hinj : Function.Injective M := fun e f h => E.injective (Subtype.ext h)
  refine ⟨M,?_,hmem,?_⟩
  · intro i j hij
    cases i with
    | inl e =>
      cases j with
      | inl f =>
        by_contra! hef
        have hh := hdis (M e) (hmem e) (M f) (hmem f) (fun h => hef (congrArg Sum.inl (hinj h)))
        exact hh.1 hij
      | inr f =>
        by_cases he : e=f
        · subst f; exact (hne (M e) (hmem e) hij).elim
        · exact ((hdis (M e) (hmem e) (M f) (hmem f) (fun h => he (hinj h))).2.1 hij).elim
    | inr e =>
      cases j with
      | inl f =>
        by_cases he : e=f
        · subst f; exact (hne (M e) (hmem e) hij.symm).elim
        · exact ((hdis (M e) (hmem e) (M f) (hmem f) (fun h => he (hinj h))).2.2.1 hij).elim
      | inr f =>
        by_contra! hef
        have hh := hdis (M e) (hmem e) (M f) (hmem f) (fun h => hef (congrArg Sum.inr (hinj h)))
        exact hh.2.2.2 hij
  · intro W
    calc
      _ = ∑ e : U, W e.val := Fintype.sum_equiv E (fun e => W (M e)) (fun e : U => W e.val) (fun _ => rfl)
      _ = _ := sum_attach U W
end ChaosF.Proofs
