module
public import ChaosF.Section6.Proofs.FrozenProbe
public import ChaosF.Section6.Proofs.ProbeEvent

@[expose] public section
namespace ChaosF.S6
open Set MeasureTheory ChaosF.Proofs
open scoped ENNReal

/-- Globally measurable extension of the relative predicted position,
equal to the actual relative position throughout the working time window. -/
noncomputable def restorePositionExt {F : Pred} {N n : ℕ} (s : ℝ) (Zh : Config N)
    (M : Fin n → Fin N × Fin N) (ξ : Fin N → Pos) (Q : Finset (Fin n))
    (ω : Fin n → Pos × Pos) (e : Fin n) (x : (Pos × Pos) × ℝ) : Pos :=
  let Z := frozenArray Zh M ξ Q ω e x.1
  (xvPred (F:=F) s (M e).1 (M e).2 (Z,x.2) -
    xvPred (F:=F) s (M e).2 (M e).1 (Z,x.2)).1

theorem restore_position_ext_meas {F : Pred} {N n : ℕ} (s : ℝ) (Zh : Config N)
    (M : Fin n → Fin N × Fin N) (ξ : Fin N → Pos) (Q : Finset (Fin n))
    (ω : Fin n → Pos × Pos) (e : Fin n)
    (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf : ℝ) (h : F.Setup s P Bs T pad Cf cf N) :
    Measurable (restorePositionExt (F:=F) s Zh M ξ Q ω e) :=
  (probe_dz_meas s P Bs T pad Cf cf h (M e).1 (M e).2).comp
    (((frozen_array_measurable Zh M ξ Q ω e).comp measurable_fst).prodMk measurable_snd)

theorem restore_position_ext_eq {F : Pred} {N n : ℕ} (s : ℝ) (Zh : Config N)
    (M : Fin n → Fin N × Fin N) (ξ : Fin N → Pos) (Q : Finset (Fin n))
    (ω : Fin n → Pos × Pos) (e : Fin n) (x : Pos × Pos) (t : ℝ)
    (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf : ℝ) (h : F.Setup s P Bs T pad Cf cf N)
    (ht : t ∈ Icc s F.θ) :
    restorePositionExt (F:=F) s Zh M ξ Q ω e (x,t) =
      (F.dz s (frozenArray Zh M ξ Q ω e x) (M e).1 (M e).2 t).1 := by
  unfold restorePositionExt Pred.dz
  dsimp only
  rw [xv_pred_eq s _ _ (frozenArray Zh M ξ Q ω e x,t) P Bs T pad Cf cf h ht,
    xv_pred_eq s _ _ (frozenArray Zh M ξ Q ω e x,t) P Bs T pad Cf cf h ht]

end ChaosF.S6
