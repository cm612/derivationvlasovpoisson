module

public import ChaosF.Section7.Proofs.HatPropPartnerBound

/-! # Merge the two weighted partner tests at the coarse radius -/

@[expose] public section
namespace ChaosF.Proofs
open Set S6 S7 Classical

def w2_hat_PartnerRestricted {n N : ℕ} (F : Pred) (L : Restart N) (b : Bool)
    (Z : Config N) (y : Fin N → Fin N → ℝ → Pos) (κ C : ℝ)
    (S : Finset (Fin N)) (X : (Fin (n+2) → Phase) → ℝ) (M : ℝ) (P : ℝ → Prop) : Prop :=
  ∀ z ∈ Icc (F.E.ε N) (scRho N), ∀ U : Finset (Fin (n+2) → Fin N),
    (∀ e ∈ U, Function.Injective e ∧ (∀ i, e i ∈ S) ∧
      Fine F L b Z y κ z (Icc L.I.b L.T') (e 0) (e 1) ∧
      L.I.pr F.E b (Z (e 0)) (Z (e 1)) ∈ Icc (scRdir N) (dPlus L.I.h N) ∧
      P (L.I.pr F.E b (Z (e 0)) (Z (e 1))) ∧
      X (fun i => Z (e i)) ∈ Icc (scTau N^2) 1) →
    ∀ D : ℕ, (∀ v, (U.filter fun e => ∃ i, e i = v).card ≤ D) →
    charge N/z^2 * ∑ e∈U, L.I.pb F.E b (Z (e 0)) (Z (e 1)) * X (fun i => Z (e i)) ≤ C*M*D

/-- Each of the two subfamilies inherits the same incidence bound. No
category multiplicity or loss in powers of N is introduced. -/
theorem w2_hat_partner_bound_join {n N : ℕ} {F : Pred} {L : Restart N} {b : Bool}
    {Z : Config N} {y : Fin N → Fin N → ℝ → Pos} {κ C D : ℝ}
    {S : Finset (Fin N)} {X : (Fin (n+2) → Phase) → ℝ} {M : ℝ}
    (hN : w2_hat_PartnerRestricted F L b Z y κ C S X M (fun r => r ≤ scRf N))
    (hF : w2_hat_PartnerRestricted F L b Z y κ D S X M (fun r => scRf N ≤ r)) :
    w2_hat_PartnerBound F L b Z y κ (C+D) S X M := by
  intro z hz U hU d hd
  let p (e : Fin (n+2) → Fin N) := L.I.pr F.E b (Z (e 0)) (Z (e 1)) ≤ scRf N
  let f (e : Fin (n+2) → Fin N) := L.I.pb F.E b (Z (e 0)) (Z (e 1)) * X (fun i => Z (e i))
  let A := U.filter p
  let B := U.filter fun e => ¬ p e
  have hA := hN z hz A (fun e he => by
    obtain ⟨hi,hs,hfine,hpr,hX⟩ := hU e (Finset.mem_filter.mp he).1
    exact ⟨hi,hs,hfine,hpr,(Finset.mem_filter.mp he).2,hX⟩) d
    (fun v => (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.filter_subset _ _))).trans (hd v))
  have hB := hF z hz B (fun e he => by
    obtain ⟨hi,hs,hfine,hpr,hX⟩ := hU e (Finset.mem_filter.mp he).1
    exact ⟨hi,hs,hfine,hpr,(lt_of_not_ge (Finset.mem_filter.mp he).2).le,hX⟩) d
    (fun v => (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.filter_subset _ _))).trans (hd v))
  have heq : ∑ e∈A, f e + ∑ e∈B, f e = ∑ e∈U, f e :=
    Finset.sum_filter_add_sum_filter_not _ _ _
  change charge N/z^2 * ∑ e∈U, f e ≤ _
  rw [← heq,mul_add,add_mul,add_mul]
  exact add_le_add hA hB

end ChaosF.Proofs
