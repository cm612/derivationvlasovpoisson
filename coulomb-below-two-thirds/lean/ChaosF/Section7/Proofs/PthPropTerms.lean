module

public import ChaosF.Section7.Proofs.PthPropGraph
public import ChaosF.Section7.Proofs.PthPropOriented
public import ChaosF.Section7.Proofs.PthPropNear
public import ChaosF.Section7.Proofs.PthRefinedPointwise
public import ChaosF.Section6.Proofs.PriceSelected

/-! # Terms in the one-sided propagation sum -/

@[expose] public section

namespace ChaosF.Proofs

open Classical S6 S7 Set

variable {N : ℕ} {F : Pred} {L : Restart N} {Z : ℝ → Config N} {U : Fin N → ℝ → Pos}
  {κ K c' Λ c : ℝ} {S₀ S : Finset (Fin N)} {χ : ℝ → ℝ}

noncomputable def pth_prop_miss (F : Pred) (L : Restart N) (Z : ℝ → Config N) (χ : ℝ → ℝ)
    (S₀ : Finset (Fin N)) (i : Fin N) :=
  ∑ b : Bool, L.I.miss F.E Z (outForce χ F.E.ζ (F.E.ε N) L.I.d) b S₀ i

noncomputable def pth_prop_T (F : Pred) (L : Restart N) (Z : ℝ → Config N) (b : Bool) :=
  Tw F L b (Z (L.I.from' b)) (Icc F.α F.θ)

noncomputable def pth_prop_sl (F : Pred) (L : Restart N) (Z : ℝ → Config N)
    (S₀ : Finset (Fin N)) (i : Fin N) := if i ∈ S₀ then dvv F L Z i else 0

theorem pth_prop_mat_eq (F : Pred) (L : Restart N) (Z : ℝ → Config N)
    (X : Config N) (S₀ : Finset (Fin N)) (b : Bool) (i : Fin N) (hi : i ∈ S₀) :
    matT F L b X L.I.d S₀ (pth_prop_sl F L Z S₀) i =
    matT F L b X L.I.d S₀ (dvv F L Z) i := by
  unfold matT
  congr 2
  · exact ite_eq_left hi
  · exact Finset.sum_congr rfl fun j hj => by
      simp only [pth_prop_sl,hi,Finset.mem_of_mem_erase hj,ite_true]

theorem pth_prop_T_nonneg (F : Pred) (L : Restart N) (Z : ℝ → Config N) (b : Bool)
    (i j : Fin N) : 0 ≤ pth_prop_T F L Z b i j :=
  le_min zero_le_one (matching_Bw_nonneg _ _ _ _ _ _)

theorem pth_prop_miss_nonneg (F : Pred) (L : Restart N) (Z : ℝ → Config N) (χ : ℝ → ℝ)
    (S₀ : Finset (Fin N)) (hab : L.I.a ≤ L.I.b) (i : Fin N) :
    0 ≤ pth_prop_miss F L Z χ S₀ i :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    intervalIntegral.integral_nonneg hab (fun _ _ =>
      mul_nonneg (by unfold charge; positivity) (norm_nonneg _))

theorem pth_prop_bn_nonneg (F : Pred) (L : Restart N) (b : Bool) (X : Config N)
    (S₀ : Finset (Fin N)) (ht : L.I.InTime F.E.T) (hh : 0 < L.I.h) (hn : 2 ≤ N) (i j : Fin N) :
    0 ≤ bn F L b X S₀ i j := by
  have hε : 0 < F.E.ε N := Real.rpow_pos_of_pos (by exact_mod_cast (show 0 < N by omega)) _
  unfold bn
  split
  · exact (pointwise_price_positive L.I F.E ht hh hε hn b _ _).2.2
  · exact le_rfl

end ChaosF.Proofs
