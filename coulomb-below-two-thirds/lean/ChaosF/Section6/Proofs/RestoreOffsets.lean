module

public import ChaosF.Section6.Proofs.FrozenProbe
public import ChaosF.Section6.Proofs.GuardKernel

@[expose] public section
namespace ChaosF.S6

open Set MeasureTheory ChaosF.Proofs

/-- Only endpoints belonging to the newly frozen pairs can change. -/
theorem restore_offset_eq_of_not_mem {N n : ℕ} (M : Fin n → Fin N × Fin N)
    (C₁ C₂ : Finset (Fin n)) (hC : C₁ ⊆ C₂) (e : Fin n) (ξ : Fin N → Pos) (l : Fin N)
    (hl : ¬ ∃ d ∈ C₂.erase e, l = (M d).1 ∨ l = (M d).2) :
    freeze M C₁ e ξ l = freeze M C₂ e ξ l := by
  have hl₁ : ¬ ∃ d ∈ C₁.erase e, l = (M d).1 ∨ l = (M d).2 := by
    rintro ⟨d,hd,hd'⟩
    exact hl ⟨d,Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hd).1,hC (Finset.mem_of_mem_erase hd)⟩,hd'⟩
  unfold freeze
  rw [if_neg hl,if_neg hl₁]

theorem restore_receiver_not_mem {N n : ℕ} (M : Fin n → Fin N × Fin N)
    (hM : IsMatching M) (C : Finset (Fin n)) (e : Fin n) :
    (¬ ∃ d ∈ C.erase e, (M e).1 = (M d).1 ∨ (M e).1 = (M d).2) ∧
    (¬ ∃ d ∈ C.erase e, (M e).2 = (M d).1 ∨ (M e).2 = (M d).2) := by
  constructor
  · rintro ⟨d,hd,he|he⟩
    · have hh : (Sum.inl e : Fin n ⊕ Fin n) = Sum.inl d := hM he
      exact (Finset.mem_erase.mp hd).1 (Sum.inl.inj hh).symm
    · have hh : (Sum.inl e : Fin n ⊕ Fin n) = Sum.inr d := hM he
      cases hh
  · rintro ⟨d,hd,he|he⟩
    · have hh : (Sum.inr e : Fin n ⊕ Fin n) = Sum.inl d := hM he
      cases hh
    · have hh : (Sum.inr e : Fin n ⊕ Fin n) = Sum.inr d := hM he
      exact (Finset.mem_erase.mp hd).1 (Sum.inr.inj hh).symm

/-- A change of class leaves both initial states of the receiving pair invariant. -/
theorem restore_receiver_fixed {N n : ℕ} (Zh : Config N) (M : Fin n → Fin N × Fin N)
    (hM : IsMatching M) (C₁ C₂ : Finset (Fin n)) (hC : C₁ ⊆ C₂)
    (e : Fin n) (ξ : Fin N → Pos) :
    shift Zh (freeze M C₁ e ξ) (M e).1 = shift Zh (freeze M C₂ e ξ) (M e).1 ∧
    shift Zh (freeze M C₁ e ξ) (M e).2 = shift Zh (freeze M C₂ e ξ) (M e).2 := by
  have h := restore_receiver_not_mem M hM C₂ e
  exact ⟨by simp only [shift,restore_offset_eq_of_not_mem M C₁ C₂ hC e ξ _ h.1],
    by simp only [shift,restore_offset_eq_of_not_mem M C₁ C₂ hC e ξ _ h.2]⟩

/-- In particular the velocity gate and both path scores agree exactly. -/
theorem restore_coef_eq {N : ℕ} (F : Pred) (s : ℝ) (Z Z' : Config N) (i j : Fin N)
    (hi : Z i = Z' i) (hj : Z j = Z' j) :
    F.coef s Z i j = F.coef s Z' i j := by
  funext t
  simp only [Pred.coef,Pred.rel,Pred.path,hi,hj]

end ChaosF.S6
