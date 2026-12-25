module

public import ChaosF.Section7.Proofs.PthThirdDrop
public import ChaosF.Section7.Proofs.PthShortVisits
public import ChaosF.Section7.Proofs.PthThirdCost
public import ChaosF.Section7.Proofs.PthShortCost

/-! # Combining the deletion bounds for short visits -/

@[expose] public section

namespace ChaosF.Proofs

open S6 S7 Set Classical

theorem pth_third_deletion {N : ℕ} (F : Pred) (L : Restart N) (Z : ℝ → Config N)
    (U : Fin N → ℝ → Pos) (χ : ℝ → ℝ) (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf : ℝ)
    (hP : P.Ok) (hN : 2 ≤ N) (hF : ∀ b, F.Setup (L.I.from' b) P Bs T pad Cf cf N)
    {κ c₀ c Λ₀ Λ Λ₁ : ℝ} {m₁ : ℕ} {S₀ S : Finset (Fin N)}
    (h : PathData F L Z U χ κ c₀ c Λ₀ Λ Λ₁ m₁ S₀ S)
    (ht : L.I.InTime F.E.T) (hh : 0 < L.I.h) (hh₁ : L.I.h ≤ 1)
    (hδ : (N : ℝ) ^ (-c₀) * L.I.d ≤ L.I.h)
    (hlog : 2 + logScale N ^ 2 + Cf ≤ logScale N ^ 3 / 8)
    (hΛ : 0 ≤ Λ₁)
    (A : ℝ) (hA : 0 ≤ A) (C : Finset Pos) (b : Bool)
    (hw : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → |pairWork F L Z U b i j| ≤
      A * ∑ z ∈ shells F.E N, Uw F L b (Z (L.I.from' b)) (yv F L Z U b) κ z (Icc L.I.b L.T') i j)
    (R : Finset (ℝ × ℝ)) (hr : (R.card : ℝ) ≤ 8 * logScale N)
    (hs : ∀ p ∈ R, pth_third_shell N p) :
    pth_total S (pth_third_drop F L Z S C R) (pth_pair_cost F L Z U b) ≤
      A * (8 * logScale N) * (2 * (C.card : ℝ) * (8 * logScale N) * Λ₁ *
        (sStar2 F.E N + N * L.I.h ^ 3 * scTau N * scRho N * powScale 20000 N)) := by
  have hE := (hF b).env
  have hFP : F.P.Ok := by rw [(hF b).prof]; exact hP
  have hn : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hm (i : Fin N) (hi : i ∈ S) (a : Bool) :
      ‖(Z (L.I.from' a) i).1 - (Z (L.I.from' b) i).1‖ ≤ logScale N ^ 3 * L.I.h / 2 := by
    have hm' := (pth_short_move F L Z hE ht hh hh₁ h hδ hlog b i hi
      (L.I.from' a) (miss_from_mem ht a)).1
    exact hm'.trans (by linarith [norm_nonneg ((Z (L.I.from' a) i).1 - (Z (L.I.from' b) i).1)])
  have hl := zero_le_one.trans (st_logScale_one hN)
  refine pth_third_cost F L Z U S b κ A _ (by positivity) _ hFP h.ok hN hE.beta hA hw fun z hz => ?_
  have hz₀ := (Real.rpow_pos_of_pos hn (-F.E.β)).trans_le hz.1
  exact pth_third_drop_sum F L Z U S κ z b C hz₀ hm R Λ₁
    (pth_third_count F L Z U S κ b z hz Λ₁ hΛ hh.le (h.tests b).tubes R hr hs)

end ChaosF.Proofs
