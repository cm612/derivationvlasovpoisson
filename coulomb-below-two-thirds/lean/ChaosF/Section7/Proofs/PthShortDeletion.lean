module

public import ChaosF.Section7.Proofs.PthShortFine
public import ChaosF.Section7.Proofs.PthShortVisits
public import ChaosF.Section7.Proofs.PthShortDrop
public import ChaosF.Section7.Proofs.PthShortCost

/-! # Combining the deletion bounds for short visits -/

@[expose] public section

namespace ChaosF.Proofs

open S6 S7 Set Classical

theorem pth_short_deletion {N : ℕ} (F : Pred) (L : Restart N) (Z : ℝ → Config N)
    (U : Fin N → ℝ → Pos) (χ : ℝ → ℝ) (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf : ℝ)
    (hP : P.Ok) (hN : 2 ≤ N) (hF : ∀ b, F.Setup (L.I.from' b) P Bs T pad Cf cf N)
    {κ c₀ c Λ₀ Λ Λ₁ : ℝ} {m₁ : ℕ} {S₀ S : Finset (Fin N)}
    (h : PathData F L Z U χ κ c₀ c Λ₀ Λ Λ₁ m₁ S₀ S)
    (ht : L.I.InTime F.E.T) (hh : 0 < L.I.h) (hh₁ : L.I.h ≤ 1)
    (hδ : (N : ℝ) ^ (-c₀) * L.I.d ≤ L.I.h)
    (hlog : 2 + logScale N ^ 2 + Cf ≤ logScale N ^ 3 / 8)
    (hκ : 2 ≤ κ) (hκρ : κ * scRho N ≤ scRf N) (hΛ : 0 ≤ Λ₁)
    (A : ℝ) (hA : 0 ≤ A) (C : Finset Pos) (b : Bool)
    (hw : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → |pairWork F L Z U b i j| ≤
      A * ∑ z ∈ shells F.E N, Uw F L b (Z (L.I.from' b)) (yv F L Z U b) κ z (Icc L.I.b L.T') i j)
    (hQ : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → 0 < mu F L Z false i j →
      ∀ t ∈ Icc L.I.b L.T', ‖dzQ F L U (Z L.I.a) i j t‖ ≤ scRho N) :
    pth_total S (pth_short_drop L Z C) (pth_pair_cost F L Z U b) ≤
      A * (8 * logScale N) * (2 * (C.card : ℝ) * Λ₁ ^ 2 *
        (sStar2 F.E N + N * L.I.h ^ 3 * scTau N * scRho N)) := by
  have hE := (hF b).env
  have hFP : F.P.Ok := by rw [(hF b).prof]; exact hP
  have hn : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hρ₀ : 0 ≤ scRho N := Real.rpow_nonneg hn.le _
  have hρ : scRho N ≤ scRf N := (le_mul_of_one_le_left hρ₀ (by linarith)).trans hκρ
  have hm (i : Fin N) (hi : i ∈ S) (a : Bool) :
      ‖(Z (L.I.from' a) i).1 - (Z (L.I.from' b) i).1‖ ≤ logScale N ^ 3 * L.I.h / 2 := by
    have hm' := (pth_short_move F L Z hE ht hh hh₁ h hδ hlog b i hi
      (L.I.from' a) (miss_from_mem ht a)).1
    exact hm'.trans (by linarith [norm_nonneg ((Z (L.I.from' a) i).1 - (Z (L.I.from' b) i).1)])
  refine pth_short_cost F L Z U S b κ Λ₁ A C hFP h.ok hN hE.beta hA hΛ hw fun z hz => ?_
  have hz₀ := (Real.rpow_pos_of_pos hn (-F.E.β)).trans_le hz.1
  refine pth_short_drop_sum F L Z U S κ z b C _ hz₀ hm fun u => ?_
  refine pth_short_visits F L b (Z (L.I.from' b)) (yv F L Z U b) κ Λ₁ S
    (h.tests b).visits hΛ z hz hz₀ ?_ u
  intro i hi j hj hij hvisit
  exact pth_short_fine F L Z U P Bs T pad Cf cf Λ₀ κ hP hF h.ok hρ
    (by linarith) hκρ b i j (hQ i hi j hj hij) z hz.2 hvisit

end ChaosF.Proofs
