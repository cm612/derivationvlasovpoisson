module
public import ChaosF.Section4.Proofs.ContactJumpSum

@[expose] public section
namespace ChaosF.Proofs
open Set Classical
open scoped ContDiff
set_option backward.isDefEq.respectTransparency false

theorem contact_sum_difference_asym {ι E : Type*} [DecidableEq ι] [NormedAddCommGroup E]
    (R L : Finset ι) (H : ι→E) (F : ι→ℝ) (Cp Cm : ℝ)
    (hp : ∀ j∈R \ L,‖H j‖≤Cp*F j) (hm : ∀ j∈L \ R,‖H j‖≤Cm*F j) :
    ‖(∑ j∈R,H j)-∑ j∈L,H j‖ ≤ (Cp*(∑ j∈R \ L,F j)) + Cm*(∑ j∈L \ R,F j) := by
  rw [contact_sum_difference R L H]
  calc
    _ ≤ ‖∑ j∈R \ L,H j‖+‖∑ j∈L \ R,H j‖ := norm_sub_le _ _
    _ ≤ (∑ j∈R \ L,‖H j‖)+∑ j∈L \ R,‖H j‖ :=
      add_le_add (norm_sum_le _ _) (norm_sum_le _ _)
    _ ≤ (∑ j∈R \ L,Cp*F j)+∑ j∈L \ R,Cm*F j :=
      add_le_add (Finset.sum_le_sum hp) (Finset.sum_le_sum hm)
    _ = _ := by rw [Finset.mul_sum,Finset.mul_sum]

/-- Separate constants for the initial activation and final removal. -/
theorem contact_jump_bound_asym {ι : Type*} [Fintype ι] (s t : ι→ℝ)
    (F : ι→ℝ×Phase→ℝ) (hF : ∀ j,ContDiff ℝ (⊤ : ℕ∞) (F j))
    (u : ℝ) (x v : Pos) (Cp Cm : ℝ)
    (hp : ∀ j∈contactRight s t u \ contactLeft s t u,
      ‖iteratedFDeriv ℝ 2 (fun v=>F j (u,(x,v))) v‖≤Cp*F j (u,(x,v)))
    (hm : ∀ j∈contactLeft s t u \ contactRight s t u,
      ‖iteratedFDeriv ℝ 2 (fun v=>F j (u,(x,v))) v‖≤Cm*F j (u,(x,v))) :
    ‖Work.jump (contact_test s t F) u x v‖≤
      Cp*(∑ j∈contactRight s t u \ contactLeft s t u,F j (u,(x,v)))+
      Cm*(∑ j∈contactLeft s t u \ contactRight s t u,F j (u,(x,v))) := by
  classical
  rw [contact_jump_eq s t F hF]
  refine contact_sum_difference_asym (contactRight s t u) (contactLeft s t u)
    (fun j=>Work.Hg (fun a z=>F j (a,z)) u x v) (fun j=>F j (u,(x,v))) Cp Cm ?_ ?_
  · intro j hj
    exact (contact_Hg_norm (fun a z=>F j (a,z)) u x v).trans_le (hp j hj)
  · intro j hj
    exact (contact_Hg_norm (fun a z=>F j (a,z)) u x v).trans_le (hm j hj)

theorem contact_total_jump_asym {ι κ : Type*} [Fintype ι] (s t : ι→ℝ)
    (F : ι→ℝ×Phase→ℝ) (hF : ∀ j,ContDiff ℝ (⊤ : ℕ∞) (F j))
    (U : Finset κ) (Z : ℝ→κ→Phase) (J : Finset ℝ) (Cp Cm : ℝ) (hp : 0≤Cp) (hm : 0≤Cm)
    (hn : ∀ j u z,0≤F j (u,z))
    (hDp : ∀ u∈J,∀ i∈U,∀ j∈contactRight s t u \ contactLeft s t u,
      ‖iteratedFDeriv ℝ 2 (fun v=>F j (u,((Z u i).1,v))) (Z u i).2‖≤Cp*F j (u,Z u i))
    (hDm : ∀ u∈J,∀ i∈U,∀ j∈contactLeft s t u \ contactRight s t u,
      ‖iteratedFDeriv ℝ 2 (fun v=>F j (u,((Z u i).1,v))) (Z u i).2‖≤Cm*F j (u,Z u i)) :
    ∑ u∈J,∑ i∈U,‖Work.jump (contact_test s t F) u (Z u i).1 (Z u i).2‖≤
      Cp*(∑ j : ι,∑ i∈U,F j (s j,Z (s j) i))+
      Cm*(∑ j : ι,∑ i∈U,F j (t j,Z (t j) i)) := by
  classical
  calc
    _ ≤ ∑ u∈J,∑ i∈U,
      (Cp*(∑ j∈contactRight s t u \ contactLeft s t u,F j (u,Z u i))+
        Cm*(∑ j∈contactLeft s t u \ contactRight s t u,F j (u,Z u i))) := by
      apply Finset.sum_le_sum
      intro u hu
      apply Finset.sum_le_sum
      intro i hi
      exact contact_jump_bound_asym s t F hF u (Z u i).1 (Z u i).2 Cp Cm (hDp u hu i hi) (hDm u hu i hi)
    _ = Cp*(∑ i∈U,∑ u∈J,∑ j∈contactRight s t u \ contactLeft s t u,F j (u,Z u i))+
      Cm*(∑ i∈U,∑ u∈J,∑ j∈contactLeft s t u \ contactRight s t u,F j (u,Z u i)) := by
      rw [Finset.sum_comm (s:=J) (t:=U)]
      simp_rw [Finset.sum_add_distrib,Finset.mul_sum]
    _ ≤ _ := by
      apply add_le_add
      · apply mul_le_mul_of_nonneg_left _ hp
        calc
          _ ≤ ∑ i∈U,∑ j : ι,F j (s j,Z (s j) i) :=
            Finset.sum_le_sum fun i _=>contact_insert_sum s t J (fun j u=>F j (u,Z u i)) (fun j=>hn j _ _)
          _ = _ := Finset.sum_comm
      · apply mul_le_mul_of_nonneg_left _ hm
        calc
          _ ≤ ∑ i∈U,∑ j : ι,F j (t j,Z (t j) i) :=
            Finset.sum_le_sum fun i _=>contact_remove_sum s t J (fun j u=>F j (u,Z u i)) (fun j=>hn j _ _)
          _ = _ := Finset.sum_comm

theorem contact_absorb_asym (Qplus Qminus E lp lm : ℝ) (hminus : 0≤Qminus) (hlm : lm≤1/2)
    (h : Qminus≤Qplus+E+lp*Qplus+lm*Qminus) :
    Qminus≤2*((1+lp)*Qplus+E) := by
  have h' := mul_le_mul_of_nonneg_right hlm hminus
  linarith

end ChaosF.Proofs
