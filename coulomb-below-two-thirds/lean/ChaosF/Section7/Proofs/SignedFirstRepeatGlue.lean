module
public import ChaosF.Section7.Proofs.SignedFirstNearRepeatEvent

@[expose] public section
namespace ChaosF.S7

/-- Exactly the four repeated labels tested by the first physical
near event are needed for the two roots of a visit–suffix placement. -/
theorem signed_first_repeat_glue {N : ℕ} (X : Fin N → Fin N → Phase)
    (p : ℝ) (t : Fin 3 → Fin N) (ht : Function.Injective t) :
    open Classical in
    let T := Finset.univ.image t
    let w := fun i j => min p ‖X (t i) (t j)‖
    (∑ i∈T.erase (t 0), min p ‖X (t 0) i‖) = w 0 1+w 0 2 ∧
      (∑ i∈T.erase (t 2), min p ‖X (t 2) i‖) = w 2 1+w 2 0 := by
  classical
  dsimp only
  have h01 : t 0≠t 1 := fun h => (by decide : (0:Fin 3)≠1) (ht h)
  have h02 : t 0≠t 2 := fun h => (by decide : (0:Fin 3)≠2) (ht h)
  have h12 : t 1≠t 2 := fun h => (by decide : (1:Fin 3)≠2) (ht h)
  have h0 : (Finset.univ.image t).erase (t 0) = {t 1,t 2} := by
    ext i
    simp only [Finset.mem_erase,Finset.mem_image,Finset.mem_univ,true_and,
      Finset.mem_insert,Finset.mem_singleton]
    constructor
    · rintro ⟨hne,⟨j,rfl⟩⟩
      fin_cases j <;> simp_all
    · rintro (rfl|rfl)
      · exact ⟨h01.symm,1,rfl⟩
      · exact ⟨h02.symm,2,rfl⟩
  have h2 : (Finset.univ.image t).erase (t 2) = {t 1,t 0} := by
    ext i
    simp only [Finset.mem_erase,Finset.mem_image,Finset.mem_univ,true_and,
      Finset.mem_insert,Finset.mem_singleton]
    constructor
    · rintro ⟨hne,⟨j,rfl⟩⟩
      fin_cases j <;> simp_all
    · rintro (rfl|rfl)
      · exact ⟨h12,1,rfl⟩
      · exact ⟨h02,0,rfl⟩
  exact ⟨by rw [h0,Finset.sum_insert (by simp [h12]),Finset.sum_singleton],
    by rw [h2,Finset.sum_insert (by simp [h01.symm]),Finset.sum_singleton]⟩

/-- Add the four certified repeated-source tests without changing
the placement or applying another independence assumption. -/
theorem signed_first_repeat_combined {N : ℕ} (X : Fin N → Fin N → Phase)
    (p : ℝ) (a : (Fin 3 → Fin N) → ℝ) (B : Fin 4 → ℝ) :
    open Classical in
    let T := fun t : Fin 3 → Fin N => Finset.univ.image t
    let E := Finset.univ.filter (fun t : Fin 3 → Fin N => Function.Injective t)
    let w := fun (t : Fin 3 → Fin N) (i j : Fin 3) => min p ‖X (t i) (t j)‖
    let r := (![0,0,2,2] : Fin 4 → Fin 3)
    let s := (![1,2,1,0] : Fin 4 → Fin 3)
    (∀ i, ∑ t∈E, a t*w t (r i) (s i) ≤ B i) →
      (∑ t∈E, a t*((∑ j∈(T t).erase (t 0), min p ‖X (t 0) j‖)+
         ∑ j∈(T t).erase (t 2), min p ‖X (t 2) j‖)) ≤ ∑ i, B i := by
  classical
  dsimp only
  intro hb
  refine le_trans ?_ (Finset.sum_le_sum (fun i _ => hb i))
  apply le_of_eq
  rw [Fin.sum_univ_four,←Finset.sum_add_distrib,←Finset.sum_add_distrib,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro t ht
  have hinj := (Finset.mem_filter.mp ht).2
  obtain ⟨h₀,h₂⟩ := signed_first_repeat_glue X p t hinj
  rw [h₀,h₂]
  simp only [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three]
  change a t*((min p ‖X (t 0) (t 1)‖+min p ‖X (t 0) (t 2)‖)+
    (min p ‖X (t 2) (t 1)‖+min p ‖X (t 2) (t 0)‖)) =
    a t*min p ‖X (t 0) (t 1)‖+a t*min p ‖X (t 0) (t 2)‖+
      a t*min p ‖X (t 2) (t 1)‖+a t*min p ‖X (t 2) (t 0)‖
  ring

end ChaosF.S7
