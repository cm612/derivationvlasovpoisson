module
public import ChaosF.Section6.Proofs.FrozenOffsets
public import ChaosF.Section6.Proofs.ProbeEvent

@[expose] public section
namespace ChaosF.S6
open Set MeasureTheory ChaosF.Proofs

/-- Relative position for the product of work estimates, with the
whole offset array retained as a random argument. -/
noncomputable def restoreArrayPosition {F : Pred} {N n : ℕ} (s : ℝ) (Zh : Config N)
    (M : Fin n → Fin N × Fin N) (ξ : Fin N → Pos) (Q : Finset (Fin n))
    (e : Fin n) (x : (Fin n → Pos × Pos) × ℝ) : Pos :=
  let Z := shift Zh (freeze M Q e (glue M ξ x.1))
  (xvPred (F:=F) s (M e).1 (M e).2 (Z,x.2) -
    xvPred (F:=F) s (M e).2 (M e).1 (Z,x.2)).1

theorem restore_array_position_meas {F : Pred} {N n : ℕ} (s : ℝ) (Zh : Config N)
    (M : Fin n → Fin N × Fin N) (ξ : Fin N → Pos) (Q : Finset (Fin n)) (e : Fin n)
    (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf : ℝ) (h : F.Setup s P Bs T pad Cf cf N) :
    Measurable (restoreArrayPosition (F:=F) s Zh M ξ Q e) :=
  (probe_dz_meas s P Bs T pad Cf cf h (M e).1 (M e).2).comp
    (((measurable_frozen_shift M Zh ξ Q e).comp measurable_fst).prodMk measurable_snd)

theorem restore_array_position_eq {F : Pred} {N n : ℕ} (s : ℝ) (Zh : Config N)
    (M : Fin n → Fin N × Fin N) (ξ : Fin N → Pos) (Q : Finset (Fin n))
    (e : Fin n) (ω : Fin n → Pos × Pos) (t : ℝ)
    (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf : ℝ) (h : F.Setup s P Bs T pad Cf cf N)
    (ht : t ∈ Icc s F.θ) :
    restoreArrayPosition (F:=F) s Zh M ξ Q e (ω,t) =
      (F.dz s (shift Zh (freeze M Q e (glue M ξ ω))) (M e).1 (M e).2 t).1 := by
  unfold restoreArrayPosition Pred.dz
  dsimp only
  rw [xv_pred_eq s _ _ (shift Zh (freeze M Q e (glue M ξ ω)),t) P Bs T pad Cf cf h ht,
    xv_pred_eq s _ _ (shift Zh (freeze M Q e (glue M ξ ω)),t) P Bs T pad Cf cf h ht]

end ChaosF.S6
