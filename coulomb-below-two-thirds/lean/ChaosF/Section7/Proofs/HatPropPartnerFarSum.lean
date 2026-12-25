module

public import ChaosF.Section7.Proofs.HatPropPartnerFarClass
public import ChaosF.Section7.Proofs.HatPropPartnerBound
public import ChaosF.Section7.Proofs.ArrDirectSpeeds

/-! # Sum far partner classes with the exact direct-pair weights -/

@[expose] public section
namespace ChaosF.Proofs
open Set S6 S7 Classical

/-- The far-radius class cost cancels the factors of radius and the third
weight. This is the ordinary dyadic summation, with the translated fine
predicate in the input class bounds. -/
theorem w2_hat_part_far_sum {N n : ℕ} {F : Pred} {L : Restart N} {b : Bool}
    {Z : Config N} (Y : Fin N → Fin N → ℝ → Pos)
    {κ C Kc M : ℝ} {S : Finset (Fin N)} {K : Finset arr_Scales}
    {X : (Fin (n+2) → Phase) → ℝ} (hn : 2 ≤ N) (hκ : 0 ≤ κ)
    (hC : 0 ≤ C) (hKc : 0 ≤ Kc) (hM : 0 ≤ M)
    (hg : arr_DGrid N F.E K) (hcard : (K.card:ℝ) ≤ Kc*logScale N^4)
    (hd : dPlus L.I.h N ≤ (N:ℝ)^6)
    (hv : ∀ i ∈ S, ∀ j ∈ S, ∀ z,
      Fine F L b Z Y κ z (Icc L.I.b L.T') i j →
      spd F L b Z i j ∈ Icc (scBf N/2) (4*logScale N^2) ∧
      spd F L b Z i j ≤ 2*L.I.pu F.E b (Z i) (Z j))
    (hc : ∀ p ∈ K, ∀ R : Finset (Fin (n+2) → Fin N),
      (∀ e ∈ R, Function.Injective e ∧ (∀ i, e i ∈ S) ∧ Fine F L b Z Y κ p.1.1 (Icc L.I.b L.T') (e 0) (e 1) ∧
        spd F L b Z (e 0) (e 1) ∈ Icc p.1.2 (2*p.1.2) ∧
        L.I.pr F.E b (Z (e 0)) (Z (e 1)) ∈ Icc (scRf N) p.2.1 ∧
        p.2.2 ≤ X (fun i => Z (e i))) →
      ∀ D : ℕ, (∀ v, (R.filter fun e => ∃ i, e i=v).card ≤ D) →
        (R.card:ℝ) ≤ C*arr_DMass N p M*D) :
    ∀ z ∈ Icc (F.E.ε N) (scRho N), ∀ U : Finset (Fin (n+2) → Fin N),
      (∀ e ∈ U, Function.Injective e ∧ (∀ i, e i ∈ S) ∧
        Fine F L b Z Y κ z (Icc L.I.b L.T') (e 0) (e 1) ∧
        L.I.pr F.E b (Z (e 0)) (Z (e 1)) ∈ Icc (scRdir N) (dPlus L.I.h N) ∧
        scRf N ≤ L.I.pr F.E b (Z (e 0)) (Z (e 1)) ∧
        X (fun i => Z (e i)) ∈ Icc (scTau N^2) 1) →
      ∀ D : ℕ, (∀ w, (U.filter fun e => ∃ i, e i = w).card ≤ D) →
        charge N/z^2 * ∑ e ∈ U, L.I.pb F.E b (Z (e 0)) (Z (e 1)) * X (fun i => Z (e i)) ≤
          (512*C*Kc*logScale N^8)*M*D := by
  intro z hz U hu D hdeg
  let u (e : Fin (n+2) → Fin N) := spd F L b Z (e 0) (e 1)
  let r (e : Fin (n+2) → Fin N) := L.I.pr F.E b (Z (e 0)) (Z (e 1))
  let a (e : Fin (n+2) → Fin N) := L.I.pu F.E b (Z (e 0)) (Z (e 1))
  let v (e : Fin (n+2) → Fin N) := X fun i => Z (e i)
  have hspeed (e) (he : e ∈ U) := hv _ ((hu e he).2.1 0) _ ((hu e he).2.1 1)
    z (hu e he).2.2.1
  refine (arr_direct_sum hn hg hz (mul_nonneg hC (Nat.cast_nonneg D)) hM U u r v a
    (fun e he => (hspeed e he).1) (fun e he => ⟨(hu e he).2.2.2.1.1,
      (hu e he).2.2.2.1.2.trans hd⟩) (fun e he => (hu e he).2.2.2.2.2)
    (fun e he => (hspeed e he).2) ?_).trans ?_
  · intro p hp
    let R := U.filter fun e => arr_DBin p z (u e) (r e) (v e)
    have hsub : R ⊆ U := Finset.filter_subset _ _
    rw [mul_right_comm C]
    refine hc p hp R ?_ D (fun j => (Finset.card_le_card (Finset.filter_subset_filter _ hsub)).trans (hdeg j))
    intro e he
    obtain ⟨hi,hmem,⟨hne,hsp,t,ht,hh⟩,_,hr,_⟩ := hu e (hsub he)
    obtain ⟨hz',hu',hr',hv'⟩ := (Finset.mem_filter.mp he).2
    exact ⟨hi,hmem,⟨hne,hsp,t,ht,hh.trans (mul_le_mul_of_nonneg_left hz'.1 hκ)⟩,
      hu',⟨hr,hr'.1⟩,hv'.1⟩
  calc
    _ ≤ Kc*logScale N^4 * (512*(C*D)*logScale N^4*M) := by gcongr
    _ = _ := by ring

end ChaosF.Proofs
