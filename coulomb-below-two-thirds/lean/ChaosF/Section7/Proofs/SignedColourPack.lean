module
public import ChaosF.Section7.SignedDefs
public import ChaosF.Level0.Proofs.InducedMatching

@[expose] public section
namespace ChaosF.S7
open Set S6

/-- Enumerating the color classes neither duplicates nor loses an
ordered edge, including when several classes are empty. -/
theorem signed_pack_colours {V : Type*} [DecidableEq V] (E : Finset (V×V))
    (K : ℕ) (col : V×V → Fin K) :
    ∃ (n : Fin K → ℕ) (M : ∀ r, Fin (n r) → V×V),
      (∀ r e, M r e∈E ∧ col (M r e)=r) ∧
      ∀ a∈E, ∃! p : (r : Fin K) × Fin (n r), M p.1 p.2=a := by
  classical
  let B (r : Fin K) := E.filter (fun a => col a=r)
  let n (r : Fin K) := Fintype.card ↑(B r)
  let f (r : Fin K) : Fin (n r) ≃ ↑(B r) := (Fintype.equivFin ↑(B r)).symm
  let M (r : Fin K) (e : Fin (n r)) := (f r e).1
  have hM (r : Fin K) (e : Fin (n r)) : M r e∈E ∧ col (M r e)=r :=
    Finset.mem_filter.mp (f r e).2
  refine ⟨n,M,hM,?_⟩
  intro a ha
  have haB : a∈B (col a) := Finset.mem_filter.mpr ⟨ha,rfl⟩
  let p : Fin (n (col a)) := (f (col a)).symm ⟨a,haB⟩
  have hp : M (col a) p=a := congrArg Subtype.val ((f (col a)).apply_symm_apply _)
  refine ⟨⟨col a,p⟩,hp,?_⟩
  rintro ⟨r,k⟩ hk
  have hr : col a=r := by rw [←hk]; exact (hM r k).2
  subst r
  have he : k=p := (f (col a)).injective (Subtype.ext (hk.trans hp.symm))
  subst k
  rfl

end ChaosF.S7
