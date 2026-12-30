module

public import ChaosF.Section7.Proofs.W1HatRepeatDegree
public import ChaosF.Section7.Proofs.ArrRepeatPrice
public import ChaosF.Section7.Proofs.W1HatRepeatIndex
public import ChaosF.Section7.Proofs.W1HatRepeatPoint
public import ChaosF.Section7.Proofs.ArrRepeatScale
public import ChaosF.Section7.Proofs.W1HatRepeatEvent

/-! # Each orientation of the repeated-source contribution -/

@[expose] public section
namespace ChaosF.Proofs
open Set S6 S7 Classical

theorem w1_hat_rep_bound {N : ℕ} {F : Pred} {L : Restart N} {b : Bool} {pad Cf cf : ℝ}
    {Z : Config N} {PredY : Fin N→Fin N→ℝ→Pos} {κ A B C K z : ℝ} {S₀ S : Finset (Fin N)}
    (h : arr_WindowSetup F (L.I.from' b) N pad Cf cf) (hok : ∃ M, L.Ok F M)
    (hz : z ∈ Icc (F.E.ε N) (scRho N))
    (hB : B ∈ Ioc 0 A) (hC : C ∈ Ioc 0 A) (hK : K ≤ A)
    (hd : W1HatTubeData F L b Z PredY κ B S)
    (hp : ∀ i ∈ S₀, (((S₀.erase i).filter fun k => L.I.near F.E b (Z i) (Z k)).card:ℝ) ≤ C)
    (j : Fin 3) (htest : w1_hat_RepTest F L b Z PredY κ K S j) :
    charge N/z^2 * ∑ e ∈ w1_hat_rep_set F L b Z PredY S₀ S κ z,
      L.I.pb F.E b (Z (e 0)) (Z (e 2)) * Tw F L b Z (Icc F.α F.θ) (e j) (e 2) ≤
    13*(1+A)^4*(scTau N*(scTau N+scTau N*L.I.h/scRf N)) := by
  let U := w1_hat_rep_set F L b Z PredY S₀ S κ z
  let D := 3*(⌈B⌉₊+⌈C⌉₊)^2
  have hn : 2 ≤ N := by have := h.pop; omega
  obtain ⟨_,ho⟩ := hok
  have ht : L.I.InTime F.E.T :=
    ⟨h.start.trans ho.start,ho.order,(ho.suffix.trans ho.stop).trans h.stop,ho.len⟩
  obtain ⟨hh,hh'⟩ := arr_rep_time hn ho
  obtain ⟨O,hO,R,hR,M,hM,hp'⟩ := htest
  have hu (e) (he : e ∈ U) := (Finset.mem_filter.mp he).2
  have heq (e) (he : e ∈ U) := w1_hat_rep_value h hd ht hh (hh'.trans h.short)
    j e (hu e he).2.1 (hu e he).2.2.2.2.2.2
  have hsum := hp' z hz U (fun e he i => hO _ ((hu e he).2.1 i))
    (fun e he => ⟨(hu e he).1,(hu e he).2.2.1,(heq e he).2⟩) D
    (w1_hat_rep_degree F L b Z PredY S₀ S κ B C z hz hd hp U (fun e he => (hu e he).2))
  have hcard : (U.card : ℝ) ≤ (N:ℝ)^3 := by
    have hcard' := Finset.card_le_univ U
    rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_fin] at hcard'
    exact_mod_cast hcard'
  have hD : (D:ℝ) ≤ 12*(1+A)^2 := by
    have hle : (⌈B⌉₊:ℝ)+(⌈C⌉₊:ℝ) ≤ 2*(1+A) := by
      linarith only [Nat.ceil_lt_add_one hB.1.le,Nat.ceil_lt_add_one hC.1.le,hB.2,hC.2]
    unfold D
    push_cast
    nlinarith only [pow_le_pow_left₀ (by positivity) hle 2]
  rw [Finset.sum_congr (s₂:=U) rfl (fun e he => (heq e he).1.symm)]
  refine (mul_le_mul_of_nonneg_left hsum (by unfold charge; positivity)).trans ?_
  exact arr_rep_scale hn F L hh.le h.env.beta hz.1 hcard (hB.1.le.trans hB.2)
    ⟨hM.1,hM.2.trans hK⟩ ⟨hR.1,hR.2.trans hK⟩ (Nat.cast_nonneg _) hD

end ChaosF.Proofs
