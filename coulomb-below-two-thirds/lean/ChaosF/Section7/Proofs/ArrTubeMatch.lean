module

public import ChaosF.Section7.Proofs.ArrTubeCatalogue
public import ChaosF.Section7.Proofs.ArrTubeBatch

/-! # Simultaneous matching bounds on arbitrary windows -/

@[expose] public section
namespace ChaosF.Proofs
open Set S6 S7 MeasureTheory Classical
open scoped ENNReal

def arr_MatchAt {N : ℕ} (F : Pred) (L : Restart N) (b : Bool) (Z : Config N)
    (D : Finset (Fin N)) (κ Λ V z y u : ℝ) : Prop :=
  ∀ W : arr_Window, W.Valid F N → ∀ v, (v ≤ u ∨ 1 ≤ u) →
    ∀ k : ℕ, ∀ M : Fin k → Fin 2 → Fin N,
      Function.Injective (Function.uncurry M) → (∀ e j, M e j ∉ D) →
      (∀ e, arr_Window.Bounded N (Z (M e 0)) ∧
        W.Hit F.E (L.I.from' b) y v (Z (M e 0)) ∧ spd F L b Z (M e 0) (M e 1) ≤ 4*logScale N^2) →
      ((∀ e, Fine F L b Z (ypos F L b Z) κ z (Icc L.I.b L.T') (M e 0) (M e 1)) →
        (k:ℝ) ≤ Λ*(1+(N:ℝ)^2*scTau N*z^2*V)) ∧
      ((∀ e, M e 0 ≠ M e 1 ∧ ∃ t ∈ Icc F.α F.θ,
        ‖(F.rel (L.I.from' b) Z (M e 0) (M e 1) t).1‖ ≤ 20*scRf N) →
        (k:ℝ) ≤ Λ*(1+(N:ℝ)^2*scTau N*(scRf N)^2*V))

theorem arr_match_mono {N : ℕ} {F : Pred} {L : Restart N} {b : Bool} {Z : Config N}
    {D D' : Finset (Fin N)} {κ Λ Λ' V V' z z' y y' u u' : ℝ}
    (h : arr_MatchAt F L b Z D' κ Λ' V' z' y' u')
    (hd : D' ⊆ D) (hκ : 0 ≤ κ) (hle : Λ' ≤ Λ)
    (hv' : Λ'*V' ≤ Λ*V) (hzz : z ≤ z')
    (hzv : Λ'*z'^2*V' ≤ Λ*z^2*V) (hy : y ≤ y') (hu : u ≤ u' ∨ 1 ≤ u') :
    arr_MatchAt F L b Z D κ Λ V z y u := by
  intro W hw v hvu k M hi hn hm
  have hsub : v ≤ u' ∨ 1 ≤ u' := by
    rcases hu with hl|hl
    · exact hvu.imp (fun hh => hh.trans hl) (fun hh => hh.trans hl)
    · exact Or.inr hl
  obtain ⟨hf,hc⟩ := h W hw v hsub k M hi (fun e j hh => hn e j (hd hh)) (by
    intro e
    obtain ⟨hb,⟨t,ht,hx,hs⟩,hs'⟩ := hm e
    exact ⟨hb,⟨t,ht,hx.trans hy,hs⟩,hs'⟩)
  have ht : 0 ≤ (N:ℝ)^2*scTau N :=
    mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  constructor
  · intro hfine
    refine (hf ?_).trans ?_
    · intro e
      obtain ⟨hne,hs,t,ht,hx⟩ := hfine e
      exact ⟨hne,hs,t,ht,hx.trans (mul_le_mul_of_nonneg_left hzz hκ)⟩
    linarith only [hle,mul_le_mul_of_nonneg_left hzv ht]
  · intro hco
    refine (hc hco).trans ?_
    linarith only [hle,mul_le_mul_of_nonneg_left hv' (mul_nonneg ht (sq_nonneg (scRf N)))]

end ChaosF.Proofs
