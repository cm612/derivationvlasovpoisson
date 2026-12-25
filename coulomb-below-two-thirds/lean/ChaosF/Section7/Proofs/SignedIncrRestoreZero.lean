module

public import ChaosF.Section7.Proofs.SignedIncrRestorePairBounds

@[expose] public section
namespace ChaosF.S7
open S6 ChaosF.Proofs Set

theorem signed_restore_zero_of_no_gate {F : Pred} {N n : ℕ} (L : Restart N) (χ : ℝ → ℝ)
    (Zh : Config N) (M : Fin n → Fin N × Fin N) (hP : F.P.Ok) (e : Fin n)
    (hzero : ¬ ∃ η : Fin N → Pos, (∀ k, ‖η k‖ ≤ 1) ∧
      0 < F.mult L.I.a (shift Zh η) (M e).1 (M e).2)
    (ξ : Fin N → Pos) (C : Finset (Fin n)) (ω : Fin n → Pos × Pos) :
    Xinc F L χ Zh M ξ C ω e = 0 := by
  let η := freeze M C e (glue M ξ ω)
  have hz : F.mult L.I.a (shift Zh η) (M e).1 (M e).2 = 0 := by
    have hn := (cap_mult_unit L.I.a (shift Zh η) hP (M e).1 (M e).2).1
    exact le_antisymm (le_of_not_gt (fun hp =>
      hzero ⟨η,signed_incr_frozen_unit M ξ C ω e,hp⟩)) hn
  unfold Xinc incr
  change (F.mult L.I.a (shift Zh η) (M e).1 (M e).2 * _) * _ = 0
  rw [hz,zero_mul,zero_mul]

theorem signed_restore_price_nonneg {F : Pred} {N n : ℕ} (L : Restart N) (χ : ℝ → ℝ)
    (Zh : Config N) (M : Fin n → Fin N × Fin N) (hM : IsMatching M)
    (e d : Fin n) (hed : e ≠ d) :
    0 ≤ gz 2 N*cpair F L χ Zh M e d +
      scRf N/(F.E.ε N)*((dpair F L χ Zh M e-cpair F L χ Zh M e d) * bpair F L.I.a Zh M e d) := by
  obtain ⟨h₁,h₂⟩ := signed_cpair_bounds F L χ Zh M hM hed
  have h₃ := signed_bpair_nonneg F L.I.a Zh M e d
  exact add_nonneg (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) h₁)
    (mul_nonneg (div_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      (Real.rpow_nonneg (Nat.cast_nonneg _) _)) (mul_nonneg (sub_nonneg.mpr h₂) h₃))

end ChaosF.S7
