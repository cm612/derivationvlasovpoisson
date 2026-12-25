module

public import ChaosF.Section7.Proofs.SignedLift

@[expose] public section
namespace ChaosF.S7
open Set S6 ChaosF.Proofs

theorem signed_receiver_pair_evaluation {F : Pred} {N n : ℕ} (L : Restart N) (χ : ℝ → ℝ)
    (Zh : Config N) (M : Fin n → Fin N × Fin N) (ξ : Fin N → Pos) (hξ : ∀ k, ‖ξ k‖ ≤ 1)
    (e : Fin n) :
    Xinc F L χ Zh M ξ {e} (fun d => (ξ (M d).1,ξ (M d).2)) e =
      incr F L χ Zh (shift Zh ξ) (M e).1 (M e).2 := by
  classical
  have he : glue M ξ (fun d => (ξ (M d).1,ξ (M d).2))=ξ := by
    funext k
    unfold glue
    split_ifs with h₁ h₂
    · change clip (ξ (M h₁.choose).1) = ξ k
      rw [←h₁.choose_spec]
      simp only [clip,if_pos (hξ k)]
    · change clip (ξ (M h₂.choose).2) = ξ k
      rw [←h₂.choose_spec]
      simp only [clip,if_pos (hξ k)]
    · simp only [clip,if_pos (hξ k)]
  simp only [Xinc,frozen_singleton_eq,he]

end ChaosF.S7
