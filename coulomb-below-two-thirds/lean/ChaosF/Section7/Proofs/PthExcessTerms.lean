module

public import ChaosF.Section7.Proofs.PthPropTerms
public import ChaosF.Section7.Proofs.PthPropNear

/-! # Prices of a single marker factor at the charging launch -/

@[expose] public section

namespace ChaosF.Proofs

open S6 S7 Set MeasureTheory Classical

variable {N : ℕ} (F : Pred) (L : Restart N) (Z : ℝ → Config N) (χ : ℝ → ℝ)

variable (b : Bool) (X : Config N) (S₀ : Finset (Fin N))

noncomputable def pth_excess_v (i k : Fin N) :=
  max (scRf N / L.h') ‖(X i).2 - (X k).2‖

noncomputable def pth_excess_pair (i k : Fin N) :=
  charge N / (scRf N * pth_excess_v L X i k ^ 2)

noncomputable def pth_excess_floor :=
  if L.Outer then
    L.I.h * scD N + charge N / (L.I.d * scum N) + L.I.h * (pPlus L.I.h N * charge N / L.I.h ^ 2)
  else L.I.h * (L.I.h + a0 L.I.d N)

noncomputable def pth_excess_J := L.h' / scRf N

noncomputable def pth_excess_factor := if L.Outer then (1:ℝ) else pth_excess_J L

noncomputable def pth_excess_rowCost (i k : Fin N) :=
  ∑ j ∈ (S₀.erase i).erase k, bn F L b X S₀ i j

noncomputable def pth_excess_priceAt (i k : Fin N) :=
  L.h' ^ 3 / scTau N + pth_excess_factor L * pth_excess_pair L X i k +
    pth_excess_J L * (pth_excess_floor L + pth_excess_rowCost F L b X S₀ i k +
      pth_excess_rowCost F L b X S₀ k i)

noncomputable def pth_excess_delta (i k : Fin N) :=
  |F.mw L.I.a (Z L.I.a) L.Em i k - F.mw L.I.b (Z L.I.b) L.Em i k|

theorem pth_excess_rows (i j k : Fin N)
    (hi : i ∈ S₀) (hj : j ∈ S₀) (hk : k ∈ S₀)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    let B := bn F L b X S₀
    pth_excess_rowCost F L b X S₀ i k + pth_excess_rowCost F L b X S₀ k i =
      (∑ l ∈ ((S₀.erase i).erase j).erase k, (B i l + B k l)) + B i j + B j k := by
  intro B
  have h₁ := Finset.sum_erase_add (S₀.erase i) (B i) (Finset.mem_erase.mpr ⟨hik.symm,hk⟩)
  have h₂ := Finset.sum_erase_add (S₀.erase k) (B k) (Finset.mem_erase.mpr ⟨hik,hi⟩)
  have h := pth_prop_near F L b X S₀ i j k hi hj hk hij hik hjk
  change (∑ l ∈ (S₀.erase i).erase k, B i l) + (∑ l ∈ (S₀.erase k).erase i, B k l) = _
  have h' : B k i = B i k := pth_prop_bn_symm F L b X S₀ k i
  dsimp only at h
  unfold B at *
  linarith

theorem pth_excess_rowCost_nonneg (ht : L.I.InTime F.E.T) (hh : 0 < L.I.h) (hn : 2 ≤ N)
    (i k : Fin N) : 0 ≤ pth_excess_rowCost F L b X S₀ i k :=
  Finset.sum_nonneg fun j _ => pth_prop_bn_nonneg F L b X S₀ ht hh hn i j

theorem pth_excess_floor_nonneg (hh : 0 < L.I.h) (hd : 0 < L.I.d) :
    0 ≤ pth_excess_floor L := by
  unfold pth_excess_floor scum scu0 a0 pPlus muPlus hc scD likelihoodScale scW charge powScale
  split <;> positivity

theorem pth_excess_price_nonneg (ht : L.I.InTime F.E.T) (hh : 0 < L.I.h) (hh' : 0 < L.h')
    (hd : 0 < L.I.d) (hn : 2 ≤ N) (i k : Fin N) : 0 ≤ pth_excess_priceAt F L b X S₀ i k := by
  have hJ : 0 ≤ pth_excess_J L := div_nonneg hh'.le (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have hm : 0 ≤ pth_excess_factor L := by unfold pth_excess_factor; split <;> positivity
  have hp : 0 ≤ pth_excess_pair L X i k := by unfold pth_excess_pair charge scRf powScale; positivity
  have hx := pth_excess_floor_nonneg L hh hd
  have hi := pth_excess_rowCost_nonneg F L b X S₀ ht hh hn i k
  have hk := pth_excess_rowCost_nonneg F L b X S₀ ht hh hn k i
  have hτ : 0 ≤ scTau N := Real.rpow_nonneg (Nat.cast_nonneg _) _
  unfold pth_excess_priceAt
  positivity

end ChaosF.Proofs
