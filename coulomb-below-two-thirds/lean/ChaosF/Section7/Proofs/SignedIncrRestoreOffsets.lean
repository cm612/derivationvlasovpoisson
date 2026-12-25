module

public import ChaosF.Section7.Proofs.SignedDisjointCover

@[expose] public section
namespace ChaosF.S7
open S6

/-- The only offsets changed in a nested restoration step lie at the
endpoints of edges in the difference of the two classes. -/
def signedRestoreChanged {N n : ℕ} (M : Fin n → Fin N × Fin N)
    (C₁ C₂ : Finset (Fin n)) (e : Fin n) : Finset (Fin N) :=
  ((C₂ \ C₁).erase e).biUnion (fun d => {(M d).1,(M d).2})

theorem signed_restore_freeze_eq_off_changed {N n : ℕ} (M : Fin n → Fin N × Fin N)
    (C₁ C₂ : Finset (Fin n)) (hC : C₁ ⊆ C₂) (e : Fin n)
    (ξ : Fin N → Pos) (i : Fin N) (hi : i ∉ signedRestoreChanged M C₁ C₂ e) :
    freeze M C₁ e ξ i = freeze M C₂ e ξ i := by
  classical
  let flag (C : Finset (Fin n)) := ∃ d ∈ C.erase e, i=(M d).1 ∨ i=(M d).2
  have hforw : flag C₁ → flag C₂ := by
    rintro ⟨d,hd,ha⟩
    rcases Finset.mem_erase.mp hd with ⟨hne,hd⟩
    exact ⟨d,Finset.mem_erase.mpr ⟨hne,hC hd⟩,ha⟩
  have hback : flag C₂ → flag C₁ := by
    rintro ⟨d,hd,ha⟩
    rcases Finset.mem_erase.mp hd with ⟨hne,hd⟩
    by_cases hd₁ : d ∈ C₁
    · exact ⟨d,Finset.mem_erase.mpr ⟨hne,hd₁⟩,ha⟩
    · exact (hi (Finset.mem_biUnion.mpr
        ⟨d,Finset.mem_erase.mpr ⟨hne,Finset.mem_sdiff.mpr ⟨hd,hd₁⟩⟩,by simpa using ha⟩)).elim
  change (if flag C₁ then 0 else ξ i)=(if flag C₂ then 0 else ξ i)
  by_cases hf : flag C₁
  · rw [if_pos hf,if_pos (hforw hf)]
  · rw [if_neg hf,if_neg (fun h => hf (hback h))]

theorem signed_restore_freeze_ends {N n : ℕ} (M : Fin n → Fin N × Fin N)
    (hM : IsMatching M) (C : Finset (Fin n)) (e : Fin n) (ξ : Fin N → Pos) :
    freeze M C e ξ (M e).1=ξ (M e).1 ∧ freeze M C e ξ (M e).2=ξ (M e).2 := by
  classical
  have ha : ¬ ∃ d ∈ C.erase e, (M e).1=(M d).1 ∨ (M e).1=(M d).2 := by
    rintro ⟨d,hd,h⟩
    have hp := signed_matching_disjoint M hM (Finset.ne_of_mem_erase hd).symm
    exact h.elim hp.1 hp.2.1
  have hb : ¬ ∃ d ∈ C.erase e, (M e).2=(M d).1 ∨ (M e).2=(M d).2 := by
    rintro ⟨d,hd,h⟩
    have hp := signed_matching_disjoint M hM (Finset.ne_of_mem_erase hd).symm
    exact h.elim hp.2.2.1 hp.2.2.2
  exact ⟨by unfold freeze; rw [if_neg ha],by unfold freeze; rw [if_neg hb]⟩

/-- The work coefficient for the tested pair is exactly fixed during
restoration: the free paths of its own endpoints are unchanged. -/
theorem signed_restore_coef_freeze {F : Pred} {N n : ℕ} (s : ℝ) (Zh : Config N)
    (M : Fin n → Fin N × Fin N) (hM : IsMatching M) (C₁ C₂ : Finset (Fin n)) (e : Fin n)
    (ξ : Fin N → Pos) (t : ℝ) :
    F.coef s (shift Zh (freeze M C₁ e ξ)) (M e).1 (M e).2 t =
      F.coef s (shift Zh (freeze M C₂ e ξ)) (M e).1 (M e).2 t := by
  obtain ⟨h₁,h₂⟩ := signed_restore_freeze_ends M hM C₁ e ξ
  obtain ⟨h₃,h₄⟩ := signed_restore_freeze_ends M hM C₂ e ξ
  simp [Pred.coef,Pred.rel,Pred.path,shift,h₁,h₂,h₃,h₄]

end ChaosF.S7
