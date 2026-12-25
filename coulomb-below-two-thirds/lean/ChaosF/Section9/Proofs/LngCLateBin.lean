module

public import ChaosF.Section9.Proofs.LngCLatePairs
public import ChaosF.Section9.Proofs.LngCLateClass
public import ChaosF.Section9.Proofs.LngALateSample

/-! # Targets with a late visit outside the three launch witnesses -/

@[expose] public section
namespace ChaosF.Proofs
open S3 (Block Entries VisitTest sc live)
open S9 Set Classical

def lngC_LateFew {N : ℕ} (P : Pm) (D : Block N) (H : Entries N) (t b : ℝ)
    (A : Finset VisitTest) (i : Fin N) : Prop :=
  ((live D.O fun l => l ≠ i ∧ lngC_LateReached D H t l ∧ ¬lngC_LateWitness P D l ∧
    lngC_LateVisit P D b A i l).card : ℝ) ≤ sc (1/20000) N

theorem lngC_late_bin (P : Pm) (hκ : 0<P.κ ∧ P.κ≤1/1000000000) (hm : 2≤P.m)
    (hc : 0<P.C) (θ : ℝ) (hθ : 0<θ) :
    ∃ ξ : ℝ, 0<ξ ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀, 2≤N →
      ∀ {T pad Cf cf : ℝ} {f : ℝ → Phase → ℝ} (D : Block N), Ready P D T pad Cf cf f →
        ∀ R ∈ Icc 1 (sc (12/1000) N), ∀ b ∈ Icc xe xD, ∀ A : Finset VisitTest,
        (∀ τ ∈ A, LOk P D τ ∧ τ.B/τ.U ≤ sc (-P.κ) N*sc (xT+b-xD) N) →
        (A.card : ℝ) ≤ sc (-(2*P.κ)) N * (D.k * R) →
        N * sc xT N * sc (xT+xD) N ^ 2 * (∑ τ ∈ A, cost τ) / sc (xT+b-xD) N ^ 3 ≤
          sc (-85/1000) N * R →
        ∀ H t W J Q, lngC_LateClass P D H t ξ W J Q →
          ((live D.O fun i => ¬lngC_LateFew P D H t b A i).card:ℝ) ≤ θ*(D.k*R) := by
  obtain ⟨ξ,hξ,N₁,h₁⟩ := lngC_late_match P hκ hm hc θ hθ
  obtain ⟨N₂,h₂⟩ := lngC_late_pairs P hκ hm hc ξ hξ
  obtain ⟨N₃,h₃⟩ := lngA_late_sample P hκ hm hc
  refine ⟨ξ,hξ,N₁+N₂+N₃,?_⟩
  intro N hn hN T pad Cf cf f D hr R hR b hb A ha hc' hm' H t W J Q hs
  obtain ⟨Q',hsub,hcard,hhit⟩ := h₃ N (by omega) hN D hr Q hs.centres hs.box b A
  let q := fun l => lngC_LateHit P D J l ∨ lngA_LateMarked P D Q' l
  have hk : 0 ≤ D.k := (Real.rpow_nonneg (Nat.cast_nonneg _) _).trans hr.k_low
  have hW := hs.card.trans (mul_le_mul_of_nonneg_left (le_mul_of_one_le_right hk hR.1) hξ.le)
  have hM := h₂ N (by omega) hN D hr R hR b hb A ha hc' hm' J Q' hs.count hs.mean hcard
    (fun c h => hs.box c (hsub h))
  refine le_trans ?_ (h₁ N (by omega) hN D hr R hR b hb A ha hc' hm' W q hW hM)
  apply Nat.cast_le.mpr
  apply Finset.card_le_card
  intro i hi
  obtain ⟨ho,hbad⟩ := lngC_part_live.mp hi
  refine lngC_part_live.mpr ⟨ho,?_⟩
  by_contra hnone
  apply hbad
  let L := live D.O fun l => l≠i ∧ lngA_LateMarked P D Q l ∧ lngC_LateVisit P D b A i l
  have hL : (L.card:ℝ) < sc (1/20000) N := by
    refine lt_of_not_ge fun h => ?_
    obtain ⟨l,hl,hne,hmark,hv⟩ := hhit i h
    exact hnone ⟨l,hl,hne,Or.inr (Or.inr hmark),hv⟩
  refine le_trans ?_ hL.le
  apply Nat.cast_le.mpr
  apply Finset.card_le_card
  intro l hl
  obtain ⟨hlo,hne,hreach,hw,hv⟩ := lngC_part_live.mp hl
  rcases (hs.cases l hreach).resolve_left hw with h | h | h
  · exact (hnone ⟨l,hlo,hne,Or.inl h,hv⟩).elim
  · exact (hnone ⟨l,hlo,hne,Or.inr (Or.inl h),hv⟩).elim
  exact lngC_part_live.mpr ⟨hlo,hne,h,hv⟩

end ChaosF.Proofs
