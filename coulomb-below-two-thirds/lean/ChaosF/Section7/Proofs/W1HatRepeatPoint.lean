module

public import ChaosF.Section7.Proofs.ArrRepeatDefs
public import ChaosF.Section7.Proofs.W1HatTubeData
public import ChaosF.Section7.Proofs.ArrRepeatPoint

/-! # Realization of the positive weight on the retained triple -/

@[expose] public section
namespace ChaosF.Proofs
open Set S6 S7 Classical

theorem w1_hat_rep_box {N : ℕ} {F : Pred} {L : Restart N} {b : Bool} {pad Cf cf : ℝ}
    {Z : Config N} {PredY : Fin N→Fin N→ℝ→Pos} {κ A : ℝ} {S : Finset (Fin N)}
    (h : arr_WindowSetup F (L.I.from' b) N pad Cf cf) (hd : W1HatTubeData F L b Z PredY κ A S)
    (i k : Fin N) (hi : i ∈ S) (hk : k ∈ S) (t : ℝ) (ht : t ∈ Icc F.α F.θ) :
    ‖(F.rel (L.I.from' b) Z i k t).1‖ ≤ (N:ℝ)^6 := by
  obtain ⟨S',hs,hc⟩ := hd.coarse
  have hb (v : Fin N) (hv : v ∈ S) : ‖Z v‖ ≤ N := by
    rw [Prod.norm_def]
    exact (max_le (hd.box v hv) (hc.speed v (hs hv))).trans h.speed
  have hn : (16:ℝ) ≤ N := by exact_mod_cast h.pop
  have hn' : (4:ℝ) ≤ (N:ℝ)^5 :=
    (by norm_num : (4:ℝ) ≤ 16^5).trans (by gcongr)
  have hflow := arr_tube_flow h.env (h.in_time h.time) (h.in_time ht) h.small
    (h.gap ht h.time) (Z i) (Z k)
  refine (norm_fst_le _).trans (hflow.trans ?_)
  linarith only [norm_sub_le (Z i) (Z k),hb i hi,hb k hk,
    mul_le_mul_of_nonneg_right hn' (Nat.cast_nonneg (α:=ℝ) N)]

theorem w1_hat_rep_value {N : ℕ} {F : Pred} {L : Restart N} {b : Bool} {pad Cf cf : ℝ}
    {Z : Config N} {PredY : Fin N→Fin N→ℝ→Pos} {κ A : ℝ} {S : Finset (Fin N)}
    (h : arr_WindowSetup F (L.I.from' b) N pad Cf cf) (hd : W1HatTubeData F L b Z PredY κ A S)
    (ht : L.I.InTime F.E.T) (hh : 0 < L.I.h) (hh' : L.I.h ≤ 1)
    (j : Fin 3) (e : Fin 3 → Fin N) (he : ∀ i, e i ∈ S)
    (hne : L.I.near F.E b (Z (e 0)) (Z (e 2))) :
    arr_rep_weight F L b j (fun i => Z (e i)) =
      L.I.pb F.E b (Z (e 0)) (Z (e 2)) * Tw F L b Z (Icc F.α F.θ) (e j) (e 2) ∧
    arr_rep_weight F L b j (fun i => Z (e i)) ≤ (N:ℝ)^6 := by
  have hs : arr_rep_speed F L b (n:=1) (4*logScale N^2) (fun i => Z (e i)) :=
    hd.spd _ (he 0) _ (he 1)
  have hbox := w1_hat_rep_box h hd _ _ (he j) (he 2)
  unfold arr_rep_weight
  rw [ite_eq_left ⟨hs,hne,hbox⟩]
  obtain ⟨hp,hp'⟩ := arr_rep_pb (by have := h.pop; omega) h.env ht hh hh' b (Z (e 0)) (Z (e 2))
  exact ⟨rfl,(mul_le_of_le_one_right hp (min_le_left _ _)).trans hp'⟩

end ChaosF.Proofs
