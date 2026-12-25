module

public import ChaosF.Section7.SignedDefs
public import ChaosF.Section6.Proofs.FrozenMeanRaw
public import ChaosF.Section6.Proofs.ProbeEvent

@[expose] public section
namespace ChaosF.S7
open S6 ChaosF.Proofs

/-- The frozen offsets are in the unit ball even if the arguments supplied
to `Xinc` are not: `glue` clips them before freezing. -/
theorem signed_incr_frozen_unit {N n : ℕ} (M : Fin n → Fin N × Fin N)
    (ξ : Fin N → Pos) (C : Finset (Fin n)) (ω : Fin n → Pos × Pos) (e : Fin n) (i : Fin N) :
    ‖freeze M C e (glue M ξ ω) i‖ ≤ 1 := by
  unfold freeze
  split_ifs
  · simp
  · exact probe_glue_unit M ξ ω i

/-- Keep the right endpoint at its prescribed clipped offset and vary
the left endpoint without clipping, to allow spatial differentiation. -/
noncomputable def signedIncrRawLeft {N n : ℕ} (Zh : Config N) (M : Fin n → Fin N × Fin N)
    (ξ : Fin N → Pos) (C : Finset (Fin n)) (ω : Fin n → Pos × Pos)
    (e : Fin n) (x y : Pos) : Config N :=
  Function.update (shift Zh (freeze M C e (glue M ξ (Function.update ω e (0,y)))))
    (M e).1 ((Zh (M e).1).1 - scRf N • x,(Zh (M e).1).2)

theorem signed_incr_raw_left_eq {N n : ℕ} (Zh : Config N) (M : Fin n → Fin N × Fin N)
    (hM : IsMatching M) (ξ : Fin N → Pos) (C : Finset (Fin n)) (ω : Fin n → Pos × Pos)
    (e : Fin n) (x y : Pos) (hx : ‖x‖ ≤ 1) :
    signedIncrRawLeft Zh M ξ C ω e x y =
      shift Zh (freeze M C e (glue M ξ (Function.update ω e (x,y)))) := by
  classical
  funext k
  unfold signedIncrRawLeft
  by_cases hk : k = (M e).1
  · subst k
    have hkeep := (restore_receiver_not_mem M hM C e).1
    simp only [Function.update_self,shift,freeze,if_neg hkeep,probe_glue_first M hM,
      Prod.fst,clip,if_pos hx]
  · rw [Function.update_of_ne hk]
    exact frozen_shift_update_congr_component Zh M ξ C ω e (0,y) (x,y) k
      (Or.inr hk) (Or.inl rfl)

/-- The exact conditional integrand is the raw left-position integrand
on the unit ball; this identity keeps the true marker and multiplier. -/
theorem signed_incr_apply_raw_left {F : Pred} {N n : ℕ} (L : Restart N) (χ : ℝ → ℝ)
    (Zh : Config N) (M : Fin n → Fin N × Fin N) (hM : IsMatching M)
    (ξ : Fin N → Pos) (C : Finset (Fin n)) (ω : Fin n → Pos × Pos)
    (e : Fin n) (x y : Pos) (hx : ‖x‖ ≤ 1) :
    Xinc F L χ Zh M ξ C (Function.update ω e (x,y)) e =
      incr F L χ Zh (signedIncrRawLeft Zh M ξ C ω e x y) (M e).1 (M e).2 := by
  rw [signed_incr_raw_left_eq Zh M hM ξ C ω e x y hx]
  rfl

/-- Changes to the other offsets of a frozen class leave this increment
exactly unchanged, including both force arguments. -/
theorem signed_incr_frozen_congr {F : Pred} {N n : ℕ} (L : Restart N) (χ : ℝ → ℝ)
    (Zh : Config N) (M : Fin n → Fin N × Fin N) (ξ : Fin N → Pos)
    (C : Finset (Fin n)) (ω ω' : Fin n → Pos × Pos) (e : Fin n)
    (h : ∀ d, d = e ∨ d ∉ C → ω d = ω' d) :
    Xinc F L χ Zh M ξ C ω e = Xinc F L χ Zh M ξ C ω' e := by
  unfold Xinc
  rw [S6.freeze_glue_congr M ξ C e ω ω' h]

end ChaosF.S7
